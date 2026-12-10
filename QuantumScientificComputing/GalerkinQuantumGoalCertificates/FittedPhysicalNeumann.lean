module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedMaterialWord
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.NeumannJet
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# The physical fitted Neumann iteration


The two perturbations are obtained by executing the paid material words.
The equations identify the resulting iteration with the preconditioned
fitted weak equations for every promised material input.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The normalized material ranges, expressed on the exact raw words. -/
@[expose] def GalRawMaterialPromise {N B : ℕ} (table : Fin N → GalMaterialBit B → Bool) : Prop :=
  ∀ j, galMaterialField B (table j) 0 ∈ Set.Icc 1 2 ∧
    |galMaterialField B (table j) 1| ≤ 1 ∧ |galMaterialField B (table j) 2| ≤ 1 ∧
    |galMaterialField B (table j) 3| ≤ 1

set_option maxHeartbeats 1200000 in
/-- The physical nodal defect is computed from the actual material word
and its clean-input compression. -/
@[expose] noncomputable def fittedOracleDefect (N r B : ℕ) (hr : 0 < r)
    (empty : Fin N) (direction : Bool) (table : Fin N → GalMaterialBit B → Bool) :
    Matrix (FittedInterior (N*r)) (FittedInterior (N*r)) ℂ :=
  let E := adaptiveCoordinateMatrix (fittedMaterialInput (M := N*r) (B := B) empty)
  (17/32 : ℂ) • (Eᴴ * evaluate (galWordOracle table) (fittedMaterialWord N r B hr empty direction) * E)

set_option maxHeartbeats 1200000 in
/-- Both actual material words induce contractions on the same nodal space.
The estimate uses the norm of a compression of the executed unitary. -/
theorem fitted_oracle_defect_norm (N r B : ℕ) (hr : 0 < r) (empty : Fin N) (direction : Bool)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table) :
    ‖fittedOracleDefect N r B hr empty direction table‖ ≤ (17/32 : ℝ) := by
  let E := adaptiveCoordinateMatrix (fittedMaterialInput (M := N*r) (B := B) empty)
  have hE : IsIsometry E := adaptiveCoordinateMatrix_gram _
  have hu := permMatrix_unitary (galWordToggle_involutive (I := FittedMaterialLabel (N*r)) table)
  have hw := (fitted_material_word_eval N r B hr empty direction table promise).1
  have H := l2_norm_compress_le_one hE (hw.evaluate_unitary hu) hE
  unfold fittedOracleDefect
  rw [norm_smul]
  have c : ‖(17/32 : ℂ)‖ = 17/32 := by
    norm_num [norm_div]
  rw [c]
  exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (mul_one _)

private theorem real_matrix_mul {I J K : Type} [Fintype J]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (A*B).map (Complex.ofReal : ℝ → ℂ) = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem real_matrix_sub {I J : Type} (A B : Matrix I J ℝ) :
    (A-B).map (Complex.ofReal : ℝ → ℂ) = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j
  exact Complex.ofReal_sub _ _

private theorem real_matrix_adjoint {I J : Type} (A : Matrix I J ℝ) :
    Aᵀ.map (Complex.ofReal : ℝ → ℂ) = (A.map Complex.ofReal)ᴴ := by
  ext i j
  simp [Matrix.map_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply]

private theorem real_matrix_one {I : Type} [DecidableEq I] :
    (1 : Matrix I I ℝ).map (Complex.ofReal : ℝ → ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

/-- The public reference normalization used with complex amplitudes. -/
@[expose] noncomputable def fittedComplexWhitening (M : ℕ) :
    Matrix (FittedInterior M) (FittedInterior M) ℂ :=
  (fittedWhitening M).map Complex.ofReal

/-- The assembled fitted stiffness in the normalized nodal coordinates. -/
@[expose] noncomputable def fittedNormalizedMatrix {M : ℕ} (a : Fin M × Fin M → ℝ) :
    Matrix (FittedInterior M) (FittedInterior M) ℂ :=
  (fittedComplexWhitening M)ᴴ * (fittedNodalMatrix a).map Complex.ofReal * fittedComplexWhitening M

/-- The reference stiffness becomes identity in the normalized coordinates. -/
theorem fitted_normalized_reference (M : ℕ) :
    fittedNormalizedMatrix (fun _ : Fin M × Fin M => 2/Real.pi^2) = 1 := by
  have h := congrArg (fun A : Matrix (FittedInterior M) (FittedInterior M) ℝ => A.map Complex.ofReal)
    (fitted_whitening_reference_identity M)
  simpa only [real_matrix_mul,real_matrix_one,real_matrix_adjoint,fittedReferenceMatrix,
    fittedNormalizedMatrix,fittedComplexWhitening] using h

set_option maxHeartbeats 1200000 in
/-- The actual paid compression is the identity minus the normalized
physical stiffness. The direction flag replaces that stiffness by the
reference plus the signed directional part. -/
theorem fitted_oracle_defect_identity (N r B : ℕ) (hr : 0 < r) (empty : Fin N) (direction : Bool)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table) :
    fittedOracleDefect N r B hr empty direction table =
      1 - fittedNormalizedMatrix (fittedTableCoefficient N r B hr direction table) := by
  unfold fittedOracleDefect
  rw [fitted_material_word_physical N r B hr empty direction table promise]
  simp only [real_matrix_mul,real_matrix_sub,real_matrix_adjoint,Matrix.mul_sub,Matrix.sub_mul]
  change fittedNormalizedMatrix (fun _ : Fin (N*r) × Fin (N*r) => 2/Real.pi^2) -
    fittedNormalizedMatrix (fittedTableCoefficient N r B hr direction table) = _
  rw [fitted_normalized_reference]

/-- The two columns at a given degree of the same Neumann iteration.
The directional column receives one insertion in each possible position. -/
@[expose] noncomputable def galFittedJetLevel {I J : Type} [Fintype I]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) : ℕ → Matrix I J ℂ × Matrix I J ℂ
  | 0 => (g,p)
  | k+1 =>
    let v := galFittedJetLevel P D g p k
    (P * v.1, P * v.2 + D * v.1)

/-- The norm envelopes follow from the executed defect contractions.
They apply to the combined Neumann step for arbitrary right-hand sides. -/
theorem gal_fitted_jet_level_norm {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) (q B : ℝ) (hq : 0 ≤ q)
    (Pbound : ‖P‖ ≤ q) (Dbound : ‖D‖ ≤ q) (gBound : ‖g‖ ≤ B) (pBound : ‖p‖ ≤ B) (k : ℕ) :
    ‖(galFittedJetLevel P D g p k).1‖ ≤ B*q^k ∧
      ‖(galFittedJetLevel P D g p k).2‖ ≤ ((k : ℝ)+1)*(B*q^k) := by
  apply jet_level_envelope q B
    (fun k => ‖(galFittedJetLevel P D g p k).1‖) (fun k => ‖(galFittedJetLevel P D g p k).2‖)
    hq gBound pBound _ _ k
  · intro n
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right Pbound (norm_nonneg _))
  · intro n
    exact (norm_add_le _ _).trans (add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right Pbound (norm_nonneg _)))
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right Dbound (norm_nonneg _))))

/-- The same two finite Neumann sums have exact primal and directional
residuals in the normalized fitted system. -/
theorem gal_fitted_jet_residual {I J : Type} [Fintype I] [DecidableEq I]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) (k : ℕ) :
    let level := galFittedJetLevel P D g p
    let u := ∑ j ∈ Finset.range k, (level j).1
    let t := ∑ j ∈ Finset.range k, (level j).2
    (1-P)*u = g-(level k).1 ∧ (1-P)*t - D*u = p-(level k).2 := by
  dsimp only
  induction k with
  | zero => simp [galFittedJetLevel]
  | succ k ih =>
    simp only [Matrix.sub_mul,Matrix.one_mul] at ih
    simp only [Finset.sum_range_succ,Matrix.mul_add,galFittedJetLevel,Matrix.sub_mul,Matrix.one_mul]
    constructor
    · calc
        _ = (g-(galFittedJetLevel P D g p k).1) +
          ((galFittedJetLevel P D g p k).1 - P*(galFittedJetLevel P D g p k).1) := by rw [ih.1]
        _ = _ := by abel
    · calc
        _ = (((∑ j ∈ Finset.range k, (galFittedJetLevel P D g p j).2) -
            P * ∑ j ∈ Finset.range k, (galFittedJetLevel P D g p j).2) -
            D * ∑ j ∈ Finset.range k, (galFittedJetLevel P D g p j).1) +
          (((galFittedJetLevel P D g p k).2 - P*(galFittedJetLevel P D g p k).2) -
            D*(galFittedJetLevel P D g p k).1) := by abel
        _ = _ := by rw [ih.2]; abel

private theorem gal_fitted_geometric_inverse {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hP : ‖P‖ ≤ (17/32 : ℝ)) :
    let R := ∑' j : ℕ, P^j
    (1-P)*R = 1 ∧ R*(1-P) = 1 ∧ ‖R‖ ≤ (32/15 : ℝ) := by
  have h : ‖P‖ < 1 := hP.trans_lt (by norm_num)
  refine ⟨mul_neg_geom_series P h,geom_series_mul_neg P h,?_⟩
  have normOne : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
  have invBound : (1-‖P‖)⁻¹ ≤ (32/15 : ℝ) := by
    have b := inv_anti₀ (by norm_num : 0 < (1 : ℝ)-17/32)
      (sub_le_sub_left hP 1)
    norm_num at b
    exact b
  exact (tsum_geometric_le_of_norm_lt_one P h).trans (by linarith)

/-- The untruncated primal and directional columns reconstructed from
the two material-word defects and fixed normalized loads. -/
@[expose] noncomputable def galPhysicalFittedPair {I J : Type} [Fintype I] [DecidableEq I]
    (P D : Matrix I I ℂ) (g p : Matrix I J ℂ) : Matrix I J ℂ × Matrix I J ℂ :=
  let R := ∑' j : ℕ, P^j
  let u := R*g
  (u,R*(p+D*u))

set_option maxHeartbeats 1000000 in
/-- Both physical right-hand sides and their directional equations are
solved by the same normalized inverse for every material table. -/
theorem gal_fitted_four_neumann_equations (N r B : ℕ) (hr : 0 < r) (empty : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (g p j : Matrix (FittedInterior (N*r)) Unit ℂ) :
    let P := fittedOracleDefect N r B hr empty false table
    let D := fittedOracleDefect N r B hr empty true table
    let A := fittedNormalizedMatrix (fittedTableCoefficient N r B hr false table)
    let primal := galPhysicalFittedPair P D g p
    let adjoint := galPhysicalFittedPair P D j 0
    A * primal.1 = g ∧ A * primal.2 = p + D * primal.1 ∧
      A * adjoint.1 = j ∧ A * adjoint.2 = D * adjoint.1 := by
  dsimp only
  let P := fittedOracleDefect N r B hr empty false table
  let D := fittedOracleDefect N r B hr empty true table
  let R := ∑' j : ℕ, P^j
  have hb := fitted_oracle_defect_norm N r B hr empty false table promise
  have step : (1-P)*R = 1 := (gal_fitted_geometric_inverse P hb).1
  have hA : fittedNormalizedMatrix (fittedTableCoefficient N r B hr false table) = 1-P := by
    change _ = 1-fittedOracleDefect N r B hr empty false table
    rw [fitted_oracle_defect_identity N r B hr empty false table promise]
    abel
  rw [hA]
  have hcol (X : Matrix (FittedInterior (N*r)) Unit ℂ) : (1-P)*(R*X) = X := by
    rw [← Matrix.mul_assoc,step,Matrix.one_mul]
  change (1-P)*(R*g) = g ∧ (1-P)*(R*(p+D*(R*g))) = p+D*(R*g) ∧
    (1-P)*(R*j) = j ∧ (1-P)*(R*(0+D*(R*j))) = D*(R*j)
  exact ⟨hcol g,hcol _,hcol j,(hcol _).trans (zero_add _)⟩

/-- The finite joint approximation obeys two explicit norm bounds
obtained from the residuals of the same material-word iteration. -/
theorem gal_fitted_error_from_residual {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (P D : Matrix I I ℂ) (g p : Matrix I J ℂ)
    (hP : ‖P‖ ≤ (17/32 : ℝ)) (hD : ‖D‖ ≤ (17/32 : ℝ))
    (B : ℝ) (gBound : ‖g‖ ≤ B) (pBound : ‖p‖ ≤ B) (k : ℕ) :
    let level := galFittedJetLevel P D g p
    let sol := galPhysicalFittedPair P D g p
    let u := ∑ j ∈ Finset.range k, (level j).1
    let t := ∑ j ∈ Finset.range k, (level j).2
    ‖sol.1-u‖ ≤ (32/15 : ℝ)*(B*(17/32 : ℝ)^k) ∧
      ‖sol.2-t‖ ≤ (32/15 : ℝ)*((k : ℝ)+1+17/15)*(B*(17/32 : ℝ)^k) := by
  dsimp only
  let level := galFittedJetLevel P D g p
  let sol := galPhysicalFittedPair P D g p
  let u := ∑ j ∈ Finset.range k, (level j).1
  let t := ∑ j ∈ Finset.range k, (level j).2
  let R := ∑' j : ℕ, P^j
  let E := B*(17/32 : ℝ)^k
  obtain ⟨forward,backward,rnorm⟩ := gal_fitted_geometric_inverse P hP
  obtain ⟨ru,rt⟩ := gal_fitted_jet_residual P D g p k
  obtain ⟨nu,nt⟩ := gal_fitted_jet_level_norm P D g p (17/32) B (by norm_num) hP hD gBound pBound k
  have physical : (1-P)*sol.2 = p+D*sol.1 := by
    change (1-P)*(R*(p+D*(R*g))) = p+D*(R*g)
    rw [← Matrix.mul_assoc,forward,Matrix.one_mul]
  have state_u : sol.1-u = R*(level k).1 := by
    have h : R*((1-P)*u) = u := by rw [← Matrix.mul_assoc,backward,Matrix.one_mul]
    change (1-P)*u = g-(level k).1 at ru
    rw [ru,Matrix.mul_sub] at h
    change R*g-u = _
    rw [← h]
    abel
  have state_t : sol.2-t = R*((level k).2+D*(sol.1-u)) := by
    have h : (1-P)*(sol.2-t) = (level k).2+D*(sol.1-u) := by
      change _ - D*u = p-(level k).2 at rt
      have tt := (sub_eq_iff_eq_add).mp rt
      rw [Matrix.mul_sub,physical,tt,Matrix.mul_sub]
      abel
    rw [← h,← Matrix.mul_assoc,backward,Matrix.one_mul]
  have limit_u : ‖sol.1-u‖ ≤ (32/15 : ℝ)*E := by
    rw [state_u]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul rnorm nu (norm_nonneg _) (by norm_num))
  have limit_d : ‖D*(sol.1-u)‖ ≤ (17/15 : ℝ)*E := calc
    _ ≤ ‖D‖*‖sol.1-u‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (17/32 : ℝ)*((32/15 : ℝ)*E) := mul_le_mul hD limit_u (norm_nonneg _) (by norm_num)
    _ = _ := by ring
  refine ⟨limit_u,?_⟩
  change ‖sol.2-t‖ ≤ (32/15 : ℝ)*((k : ℝ)+1+17/15)*E
  rw [state_t]
  calc
    _ ≤ ‖R‖*‖(level k).2+D*(sol.1-u)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (32/15 : ℝ)*(((k : ℝ)+1)*E+(17/15 : ℝ)*E) :=
      mul_le_mul rnorm ((norm_add_le _ _).trans (add_le_add nt limit_d)) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
