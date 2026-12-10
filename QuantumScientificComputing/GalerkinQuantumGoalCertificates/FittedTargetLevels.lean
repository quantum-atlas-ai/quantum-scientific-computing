module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedRealNodes

/-!
# Scalar Neumann levels for the physical observation


The signed scalar of each level pairs the executed-defect jet with the
normalized column of the physical observation. The tail bound uses the
two exact finite residuals, including the directional insertion.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/- A singleton output row and input column are both indexed by Unit. -/
private theorem unit_matrix_entry_norm (X : Matrix Unit Unit ℂ) : ‖X () ()‖ ≤ ‖X‖ := by
  let u : EuclideanSpace ℂ Unit := EuclideanSpace.single () 1
  have hu : ‖u‖ = 1 := by simp [u]
  have h := Matrix.l2_opNorm_mulVec X u
  rw [hu, mul_one] at h
  have eq : X *ᵥ (WithLp.ofLp u) = fun _ => X () () := by
    funext i
    cases i
    simp [Matrix.mulVec, dotProduct, u]
  change ‖WithLp.toLp 2 (X *ᵥ (WithLp.ofLp u))‖ ≤ ‖X‖ at h
  simpa only [eq, EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)] using h

@[expose] noncomputable def galColumnPair {I : Type} [Fintype I]
    (J V : Matrix I Unit ℂ) : ℝ := (Jᴴ*V) () () |>.re

theorem gal_column_pair_sub_le {I : Type} [Fintype I] [DecidableEq I]
    (J X Y : Matrix I Unit ℂ) : |galColumnPair J X - galColumnPair J Y| ≤ ‖J‖ * ‖X-Y‖ := by
  rw [show galColumnPair J X - galColumnPair J Y = galColumnPair J (X-Y) by
    simp only [galColumnPair, Matrix.mul_sub, Matrix.sub_apply, Complex.sub_re]]
  exact (Complex.abs_re_le_norm _).trans ((unit_matrix_entry_norm _).trans
    (by simpa only [Matrix.l2_opNorm_conjTranspose] using Matrix.l2_opNorm_mul Jᴴ (X-Y)))

theorem gal_column_pair_sum {I K : Type} [Fintype I] [Fintype K]
    (J : Matrix I Unit ℂ) (V : K → Matrix I Unit ℂ) :
    galColumnPair J (∑ k, V k) = ∑ k, galColumnPair J (V k) := by
  simp only [galColumnPair, Matrix.mul_sum, Matrix.sum_apply, Complex.re_sum]

@[expose] noncomputable def galFittedLevelScore (N r B : ℕ) (hr : 0 < r)
    (seed : Fin N) (table : Fin N → GalMaterialBit B → Bool) (g p : Fin (N*r) → ℝ)
    (k : ℕ) (field : Bool) : ℝ :=
  let S := fittedComplexWhitening (N*r)
  let P := fittedOracleDefect N r B hr seed false table
  let D := fittedOracleDefect N r B hr seed true table
  let J := galFittedLoadColumn (galObservationField (N*r))
  let v := galFittedJetLevel P D (Sᴴ*galFittedLoadColumn g) (Sᴴ*galFittedLoadColumn p) k
  galColumnPair (Sᴴ*J) (if field then v.2 else v.1)

private theorem gal_physical_column_output {M : ℕ} (f : Fin M → ℝ)
    (V : Matrix (FittedInterior M) Unit ℂ) :
    galColumnPair ((fittedComplexWhitening M)ᴴ * galFittedLoadColumn f) V =
      ∑ i, ((fittedComplexWhitening M * V) i ()).re * galRealLoad f i := by
  unfold galColumnPair
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply, galRealLoad]
  apply Finset.sum_congr rfl
  intro i _
  simp only [galFittedLoadColumn, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rw [mul_comm]

/-- The scalar tail is controlled by the norm budgets for the actual
normalized source and observation columns. -/
theorem gal_fitted_scalar_tail (N r B : ℕ) (hr : 0 < r) (seed : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (g p : Fin (N*r) → ℝ) (ρ : ℝ) (degree : ℕ)
    (gBound : ‖(fittedComplexWhitening (N*r))ᴴ*galFittedLoadColumn g‖ ≤ ρ)
    (pBound : ‖(fittedComplexWhitening (N*r))ᴴ*galFittedLoadColumn p‖ ≤ ρ)
    (jBound : ‖(fittedComplexWhitening (N*r))ᴴ*galFittedLoadColumn (galObservationField (N*r))‖ ≤ 1) :
    let targets := galFittedTargets N r B hr seed table g p
    ∀ field : Bool,
      |(if field then targets.2 else targets.1) -
        ∑ k : Fin degree, galFittedLevelScore N r B hr seed table g p k.val field| ≤
        (32/15 : ℝ)*((degree : ℝ)+1+17/15)*(ρ*(17/32 : ℝ)^degree) := by
  dsimp only
  let S := fittedComplexWhitening (N*r)
  let P := fittedOracleDefect N r B hr seed false table
  let D := fittedOracleDefect N r B hr seed true table
  let J := Sᴴ*galFittedLoadColumn (galObservationField (N*r))
  let G := Sᴴ*galFittedLoadColumn g
  let F := Sᴴ*galFittedLoadColumn p
  have hP := fitted_oracle_defect_norm N r B hr seed false table promise
  have hD := fitted_oracle_defect_norm N r B hr seed true table promise
  obtain ⟨e₀,e₁⟩ := gal_fitted_error_from_residual P D G F hP hD ρ gBound pBound degree
  let sol := galPhysicalFittedPair P D G F
  let level := galFittedJetLevel P D G F
  have error (field : Bool) :
      ‖(if field then sol.2 else sol.1) -
        ∑ k : Fin degree, (if field then (level k.val).2 else (level k.val).1)‖ ≤
      (32/15 : ℝ)*((degree : ℝ)+1+17/15)*(ρ*(17/32 : ℝ)^degree) := by
    cases field
    · change ‖sol.1 - ∑ j : Fin degree, (level j.val).1‖ ≤ _
      rw [Fin.sum_univ_eq_sum_range (fun j => (level j).1)]
      refine e₀.trans ?_
      have hρ := (norm_nonneg _).trans gBound
      have hn : 0 ≤ ρ*(17/32 : ℝ)^degree := by positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) degree]) hn
    · change ‖sol.2 - ∑ j : Fin degree, (level j.val).2‖ ≤ _
      rw [Fin.sum_univ_eq_sum_range (fun j => (level j).2)]
      exact e₁
  have hi (field : Bool) :
      (if field then (galFittedTargets N r B hr seed table g p).2 else
        (galFittedTargets N r B hr seed table g p).1) = galColumnPair J (if field then sol.2 else sol.1) := by
    unfold J S
    rw [gal_physical_column_output]
    cases field <;> rfl
  intro field
  rw [hi]
  change |galColumnPair J (if field then sol.2 else sol.1) -
    ∑ k : Fin degree, galColumnPair J (if field then (level k.val).2 else (level k.val).1)| ≤ _
  rw [← gal_column_pair_sum]
  refine (gal_column_pair_sub_le _ _ _).trans ?_
  have add := mul_le_mul jBound (error field) (norm_nonneg _) zero_le_one
  simpa only [one_mul] using add

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
