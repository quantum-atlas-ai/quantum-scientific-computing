module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedPhysicalLoads
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real nodal targets of the raw-word solver


The same compressed word, fitted source columns, and normalization are
used before taking real nodal coordinates. These coordinates serve as
the discrete targets in the continuous residual and readout theorems.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The real nodal load is the real part of the same integrated column
used in the reference-normalized computation. -/
@[expose] noncomputable def galRealLoad {M : ℕ} (g : Fin M → ℝ)
    (i : FittedInterior M) : ℝ := (galFittedLoadColumn g i ()).re

/-- Four fields on the actual zero-trace nodes of the enriched mesh. -/
structure GalRealNodes (M : ℕ) where
  primal : FittedInterior M → ℝ
  adjoint : FittedInterior M → ℝ
  tangent : FittedInterior M → ℝ
  adjointTangent : FittedInterior M → ℝ

/-- The nodal fields are obtained from the two raw material words and
the physical source and observation columns. -/
@[expose] noncomputable def galRealNodes (N r B : ℕ) (hr : 0 < r) (seed : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (g p : Fin (N*r) → ℝ) : GalRealNodes (N*r) :=
  let S := fittedComplexWhitening (N*r)
  let P := fittedOracleDefect N r B hr seed false table
  let D := fittedOracleDefect N r B hr seed true table
  let G := galFittedLoadColumn g
  let F := galFittedLoadColumn p
  let J := galFittedLoadColumn (galObservationField (N*r))
  let u := galPhysicalFittedPair P D (Sᴴ*G) (Sᴴ*F)
  let z := galPhysicalFittedPair P D (Sᴴ*J) 0
  ⟨fun i => ((S*u.1) i ()).re, fun i => ((S*z.1) i ()).re,
    fun i => ((S*u.2) i ()).re, fun i => ((S*z.2) i ()).re⟩

private theorem real_column_action {I : Type} [Fintype I]
    (A : Matrix I I ℝ) (u : Matrix I Unit ℂ) (i : I) :
    (((A.map Complex.ofReal) * u) i ()).re = (A *ᵥ fun j => (u j ()).re) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]

set_option maxHeartbeats 1500000 in
/-- The real fields of the executed-defect solver satisfy all four
finite weak equations with the integrated loads. -/
theorem gal_real_nodes_equations (N r B : ℕ) (hr : 0 < r) (seed : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (g p : Fin (N*r) → ℝ) :
    let a := fittedTableCoefficient N r B hr false table
    let b := fittedTableDirection N r B hr table
    let nodes := galRealNodes N r B hr seed table g p
    fittedStiffness a nodes.primal = galRealLoad g ∧
      fittedStiffness a nodes.adjoint = galRealLoad (galObservationField (N*r)) ∧
      fittedStiffness a nodes.tangent = galRealLoad p - fittedDirection b nodes.primal ∧
      fittedStiffness a nodes.adjointTangent = -fittedDirection b nodes.adjoint := by
  dsimp only
  obtain ⟨pr,ta,ad,da⟩ := gal_fitted_loaded_neumann_equations N r B hr seed table promise g p
  have direction (u : Matrix (FittedInterior (N*r)) Unit ℂ) (i : FittedInterior (N*r)) :
      (((fittedReferenceMatrix (N*r) -
          fittedNodalMatrix (fittedTableCoefficient N r B hr true table)).map Complex.ofReal * u) i ()).re =
        -(fittedDirection (fittedTableDirection N r B hr table) (fun j => (u j ()).re) i) := by
    rw [real_column_action, fitted_table_direction_mulVec]
    rfl
  refine ⟨?_,?_,?_,?_⟩ <;> funext i
  · have eq := congrArg (fun A : Matrix (FittedInterior (N*r)) Unit ℂ => (A i ()).re) pr
    simpa only [real_column_action, fitted_nodal_mulVec, galRealNodes, galRealLoad] using eq
  · have eq := congrArg (fun A : Matrix (FittedInterior (N*r)) Unit ℂ => (A i ()).re) ad
    simpa only [real_column_action, fitted_nodal_mulVec, galRealNodes, galRealLoad] using eq
  · have eq := congrArg (fun A : Matrix (FittedInterior (N*r)) Unit ℂ => (A i ()).re) ta
    simp only [Matrix.add_apply, Complex.add_re, direction, real_column_action,
      fitted_nodal_mulVec] at eq
    simpa only [galRealNodes, galRealLoad, Pi.sub_apply, sub_eq_add_neg] using eq
  · have eq := congrArg (fun A : Matrix (FittedInterior (N*r)) Unit ℂ => (A i ()).re) da
    simpa only [real_column_action,direction,fitted_nodal_mulVec,galRealNodes,Pi.neg_apply] using eq

/-- The base coefficient is nonnegative on each fitted cell, directly
from the four fields of the same original raw table. -/
theorem gal_raw_base_nonnegative (N r B : ℕ) (hr : 0 < r)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (c : Fin (N*r) × Fin (N*r)) :
    0 ≤ fittedTableCoefficient N r B hr false table c := by
  obtain ⟨ha,hb,_,_⟩ := promise (materialAddress N r hr c.1)
  have ha' := ha.1
  have hb' := (abs_le.mp hb).1
  apply div_nonneg _ (sq_nonneg _)
  simp only [Bool.false_eq_true, ite_false]
  split_ifs <;> norm_num at * <;> linarith

/-- Unit weight dominates both physical gradient terms on every cell. -/
theorem gal_raw_base_le_one (N r B : ℕ) (hr : 0 < r)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (c : Fin (N*r) × Fin (N*r)) :
    fittedTableCoefficient N r B hr false table c ≤ 1 := by
  obtain ⟨ha,hb,_,_⟩ := promise (materialAddress N r hr c.1)
  have ha' := ha.2
  have hb' := (abs_le.mp hb).2
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  have hp : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  simp only [Bool.false_eq_true, ite_false, one_mul]
  split_ifs <;> norm_num at * <;> linarith

/-- Both algebraic readout targets pair the same fitted observation load
with the actual real primal and tangent nodal solutions. -/
@[expose] noncomputable def galFittedTargets (N r B : ℕ) (hr : 0 < r) (seed : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (g p : Fin (N*r) → ℝ) : ℝ × ℝ :=
  let nodes := galRealNodes N r B hr seed table g p
  let j := galRealLoad (galObservationField (N*r))
  (∑ i, nodes.primal i * j i, ∑ i, nodes.tangent i * j i)

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
