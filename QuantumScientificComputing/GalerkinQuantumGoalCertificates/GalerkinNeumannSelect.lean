module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinMaterialChain
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedTargetLevels

/-!
# Fixed-depth SELECT for the two fitted Neumann fields


A directional level of degree `k` has exactly `k+1` branches with the
same query skeleton. Slots before `k` insert one directional defect,
while slot `k` selects the directional load and only baseline defects.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The material flags in matrix product order. The last selector
uses no directional material insertion. -/
@[expose] def galNeumannPath (k : ℕ) (field : Bool) (slot : Fin (k+1)) : List Bool :=
  List.ofFn (fun i : Fin k => field && decide (i.val = slot.val))

/-- The last directional slot selects the directional load. -/
@[expose] def galNeumannLoadField (k : ℕ) (field : Bool) (slot : Fin (k+1)) : Bool :=
  field && decide (slot.val = k)

/-- Every slot has exactly the requested number of material words. -/
theorem gal_neumann_path_length (k : ℕ) (field : Bool) (slot : Fin (k+1)) :
    (galNeumannPath k field slot).length = k := by
  simp [galNeumannPath]

private theorem gal_neumann_path_first (k : ℕ) :
    galNeumannPath (k+1) true 0 = true :: List.replicate k false := by
  rw [galNeumannPath, List.ofFn_succ]
  simp only [Fin.val_zero, decide_true, Bool.and_self]
  have eq : (fun i : Fin k => true && decide (i.succ.val = 0)) =
      fun _ => false := by
    funext i
    simp
  rw [eq, List.ofFn_const]

private theorem gal_neumann_path_succ (k : ℕ) (field : Bool) (i : Fin (k+1)) :
    galNeumannPath (k+1) field i.succ = false :: galNeumannPath k field i := by
  rw [galNeumannPath, galNeumannPath, List.ofFn_succ]
  simp

/-- A selector slot evaluates an ordered product on its own load. -/
@[expose] noncomputable def galNeumannBranch {I J : Type} [Fintype I] [DecidableEq I]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) (k : ℕ) (field : Bool) (slot : Fin (k+1)) :
    Matrix I J ℂ :=
  ((galNeumannPath k field slot).map (fun b => if b then D else P)).prod *
    (if galNeumannLoadField k field slot then p else g)

/-- Each ordinary selector slot yields the same degree-`k` baseline
product applied to the ordinary load. -/
theorem gal_neumann_primal_branch {I J : Type} [Fintype I] [DecidableEq I]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) (k : ℕ) (slot : Fin (k+1)) :
    galNeumannBranch P D g p k false slot = (galFittedJetLevel P D g p k).1 := by
  have eq : (galFittedJetLevel P D g p k).1 = P^k*g := by
    clear slot
    induction k with
    | zero => simp [galFittedJetLevel]
    | succ k ih => rw [galFittedJetLevel, ih, pow_succ', Matrix.mul_assoc]
  rw [eq]
  simp [galNeumannBranch, galNeumannPath, galNeumannLoadField, List.ofFn_const, List.prod_replicate]

/-- Summing the directional selector slots gives exactly the physical
tangent recurrence. No commutativity of the two defects is used. -/
theorem gal_neumann_tangent_sum {I J : Type} [Fintype I] [DecidableEq I]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) (k : ℕ) :
    (∑ slot : Fin (k+1), galNeumannBranch P D g p k true slot) =
      (galFittedJetLevel P D g p k).2 := by
  induction k with
  | zero => simp [galNeumannBranch, galNeumannPath, galNeumannLoadField, galFittedJetLevel]
  | succ k ih =>
    rw [Fin.sum_univ_succ, galFittedJetLevel, ← ih]
    change galNeumannBranch P D g p (k+1) true 0 +
      ∑ slot : Fin (k+1), galNeumannBranch P D g p (k+1) true slot.succ =
        P * (∑ slot : Fin (k+1), galNeumannBranch P D g p k true slot) +
        D * (galFittedJetLevel P D g p k).1
    rw [Matrix.mul_sum, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro slot _
      rw [galNeumannBranch, gal_neumann_path_succ, galNeumannBranch]
      simp [galNeumannLoadField, Matrix.mul_assoc]
    · rw [← gal_neumann_primal_branch P D g p k (0 : Fin (k+1))]
      rw [galNeumannBranch, gal_neumann_path_first]
      simp [galNeumannBranch, galNeumannPath, galNeumannLoadField,
        List.ofFn_const, List.prod_replicate, Matrix.mul_assoc]

/-- The directional selector uses the actual tagged material word
for each insertion slot, with an exact shared query budget. -/
theorem gal_neumann_material_select {mode : GalLoadMode} (L r B : ℕ)
    (hr : 0 < r) (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L)
    (k : ℕ) (field : Bool) (slot : Fin (k+1))
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let path := galNeumannPath k field slot
    let code := galTaggedMaterialChain mode L r B hr seed empty path
    let frame := galSavedFrame (galTaggedMaterialInput mode L r B empty) path.length
    let oracle := galSavedOracle (galWordOracle table) path.length
    let q := (17/32 : ℂ)
    let P := fittedOracleDefect (L*mode.materials) r B hr seed false (galProblemMaterial table)
    let D := fittedOracleDefect (L*mode.materials) r B hr seed true (galProblemMaterial table)
    WellFormedAdjointCircuit code ∧ adjointQueryCount code = 2*k ∧ adjointGateCount code = 6*k ∧
    q^k • (evaluate oracle code).submatrix frame frame = (path.map (fun b => if b then D else P)).prod := by
  dsimp only
  obtain ⟨legal,queries,gates,corner,_⟩ :=
    gal_tagged_material_chain mode L r B hr seed empty (galNeumannPath k field slot) table promise
  have length := gal_neumann_path_length k field slot
  refine ⟨legal,queries.trans (by rw [length]),gates.trans (by rw [length]),?_⟩
  rw [show (17/32 : ℂ)^k = (17/32 : ℂ)^(galNeumannPath k field slot).length by rw [length], corner]
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
