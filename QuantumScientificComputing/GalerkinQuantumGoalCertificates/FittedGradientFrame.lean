module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedWeakOperator
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.RawGalerkinOracle
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A public reference-gradient frame for the fitted anisotropic operator


The frame contains both directions and both Gauss points of each actual
cell. Normalization depends only on the public reference discretization.
The base defect and the directional operator occupy the transverse slots.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators MatrixOrder

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The two components of a gradient, and the two Gauss points for its
affine derivative on each fitted square. -/
abbrev FittedGaussSlot (M : ℕ) := Bool × ((Fin M × Fin M) × Bool)

/-- The reference derivative at one public slot, including quadrature
and reference-form weights. -/
@[expose] noncomputable def fittedGaussGradient {M : ℕ} (v : FittedInterior M → ℝ)
    (q : FittedGaussSlot M) : ℝ :=
  let u := cellNodes (fittedDirichletExtend M v) q.2.1
  let η := if q.2.2 then -Real.sqrt (1/12) else Real.sqrt (1/12)
  if q.1 then (Real.pi)⁻¹ * affineGauss (transverseSlope u) η
  else (Real.sqrt 2)⁻¹ * affineGauss (horizontalSlope u) η

/-- The public reference-gradient matrix has one column per nodal
degree of freedom. -/
@[expose] noncomputable def fittedGaussMatrix (M : ℕ) :
    Matrix (FittedGaussSlot M) (FittedInterior M) ℝ :=
  fun q j => fittedGaussGradient (Pi.single j 1) q

/-- The actual fitted stiffness in nodal coordinates. -/
@[expose] noncomputable def fittedNodalMatrix {M : ℕ} (a : Fin M × Fin M → ℝ) :
    Matrix (FittedInterior M) (FittedInterior M) ℝ :=
  fun i j => fittedStiffness a (Pi.single j 1) i

/-- The coefficient in the vertical Gauss slot relative to the public
reference. Horizontal derivatives retain unit weight. -/
@[expose] noncomputable def fittedGaussWeight {M : ℕ} (a : Fin M × Fin M → ℝ)
    (q : FittedGaussSlot M) : ℝ :=
  if q.1 then Real.pi^2 * a q.2.1 / 2 else 1

/-- The same public gradient matrix assembles every fitted coefficient
array through the diagonal weights on the actual slots. -/
theorem fitted_gauss_gram {M : ℕ} (a : Fin M × Fin M → ℝ) :
    fittedNodalMatrix a = (fittedGaussMatrix M)ᵀ * diagonal (fittedGaussWeight a) * fittedGaussMatrix M := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have root : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hroot : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have gauss : Real.sqrt (1/12)^2 = (1/12 : ℝ) := Real.sq_sqrt (by norm_num)
  ext i j
  change fittedTestAction a (Pi.single i 1) (Pi.single j 1) = _
  rw [fittedTestAction_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, fittedGaussMatrix, Fintype.sum_prod_type,
    Fintype.sum_bool, fittedGaussWeight, fittedGaussGradient, Bool.false_eq_true, ite_false, ite_true,
    one_mul]
  rw [fittedForm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro xi _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro yi _
  rw [fittedCell_eq_gauss _ _ gauss]
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    field_simp [hroot]
    nlinarith [root]
  have xnorm (x y : ℝ) : (Real.sqrt 2)⁻¹*x*((Real.sqrt 2)⁻¹*y) = x*y/2 := by
    calc
      _ = ((Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹)*(x*y) := by ring
      _ = _ := by rw [hs]; ring
  have ynorm (c x y : ℝ) : Real.pi⁻¹*x*(Real.pi^2*c/2*(Real.pi⁻¹*y)) = c*x*y/2 := by
    field_simp [hpi]
  simp only [xnorm,ynorm]
  ring

/-- The nodal matrix multiplies exactly as the assembled linear action. -/
theorem fitted_nodal_mulVec {M : ℕ} (a : Fin M × Fin M → ℝ) (v : FittedInterior M → ℝ) :
    fittedNodalMatrix a *ᵥ v = fittedStiffness a v := by
  have h : (∑ j, v j • Pi.single j 1) = v := by
    ext j
    simp [Pi.single_apply,mul_ite]
  have mapped := congrArg (fun w => fittedStiffness a w) h
  rw [map_sum] at mapped
  funext i
  have hi := congrFun mapped i
  simpa only [Matrix.mulVec, dotProduct, fittedNodalMatrix, Finset.sum_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm] using hi

/-- The reference stiffness depends only on the public mesh. -/
@[expose] noncomputable def fittedReferenceMatrix (M : ℕ) :
    Matrix (FittedInterior M) (FittedInterior M) ℝ :=
  fittedNodalMatrix (fun _ => 2 / Real.pi^2)

/-- The unweighted Gauss-gradient Gram is the physical reference stiffness. -/
theorem fitted_reference_gradient_gram (M : ℕ) :
    (fittedGaussMatrix M)ᵀ * fittedGaussMatrix M = fittedReferenceMatrix M := by
  have allOne : fittedGaussWeight (fun _ : Fin M × Fin M => 2/Real.pi^2) = fun _ => 1 := by
    funext q
    unfold fittedGaussWeight
    split_ifs <;> field_simp [Real.pi_ne_zero]
  have H := fitted_gauss_gram (fun _ : Fin M × Fin M => 2/Real.pi^2)
  rw [allOne, Matrix.diagonal_one, Matrix.mul_one, ← fittedReferenceMatrix] at H
  exact H.symm

/-- The public reference is positive definite by the zero-trace
coercivity of the actual nodal assembly. -/
theorem fitted_reference_posDef (M : ℕ) : (fittedReferenceMatrix M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  let a : Fin M × Fin M → ℝ := fun _ => 2 / Real.pi^2
  have positive (c : Fin M × Fin M) : 0 ≤ a c := by dsimp [a]; positivity
  refine ⟨?_,?_⟩
  · change (fittedNodalMatrix a).conjTranspose = fittedNodalMatrix a
    ext i j
    change star (fittedTestAction a (Pi.single j 1) (Pi.single i 1)) =
      fittedTestAction a (Pi.single i 1) (Pi.single j 1)
    simp only [star_trivial, fittedTestAction_apply, fittedForm_symmetric]
  · intro x hx
    change 0 < star x ⬝ᵥ (fittedNodalMatrix a *ᵥ x)
    rw [fitted_nodal_mulVec]
    simp only [star_trivial, dotProduct, fitted_stiffness_pair]
    have hnon : 0 ≤ fittedForm a (fittedDirichletExtend M x) (fittedDirichletExtend M x) :=
      Finset.sum_nonneg fun c _ => add_nonneg (affineMass_nonneg _)
        (mul_nonneg (positive c) (affineMass_nonneg _))
    exact lt_of_le_of_ne hnon (fun z => hx (fitted_dirichlet_energy_zero a positive x z.symm))

/-- The reference coordinate normalization is the inverse square root of
the assembled public stiffness. -/
@[expose] noncomputable def fittedWhitening (M : ℕ) :
    Matrix (FittedInterior M) (FittedInterior M) ℝ :=
  (CFC.sqrt (fittedReferenceMatrix M))⁻¹

/-- Normalized gradient columns of the actual public reference form. -/
@[expose] noncomputable def fittedGradientFrame (M : ℕ) :
    Matrix (FittedGaussSlot M) (FittedInterior M) ℝ :=
  fittedGaussMatrix M * fittedWhitening M

/-- The full gradient frame is isometric, retaining the horizontal
reference energy in addition to the transverse data slots. -/
theorem fitted_gradient_frame_gram (M : ℕ) :
    (fittedGradientFrame M)ᵀ * fittedGradientFrame M = 1 := by
  let A := fittedReferenceMatrix M
  let R := CFC.sqrt A
  have hA := fitted_reference_posDef M
  have a0 : 0 ≤ A := hA.posSemidef.nonneg
  have RR : R*R = A := by
    rw [← pow_two]
    exact CFC.sq_sqrt A a0
  have symR : R.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have unitR : IsUnit R.det := by
    have hd : IsUnit A.det := by
      exact (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
    rw [← RR, Matrix.det_mul] at hd
    exact isUnit_of_mul_isUnit_left hd
  have gram : (fittedGaussMatrix M)ᵀ * fittedGaussMatrix M = A := fitted_reference_gradient_gram M
  have tr : Rᵀ = R := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using symR.eq
  change (fittedGaussMatrix M * R⁻¹)ᵀ * (fittedGaussMatrix M * R⁻¹) = 1
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, tr]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (fittedGaussMatrix M)ᵀ, gram, ← RR,
    Matrix.mul_assoc R, Matrix.mul_nonsing_inv R unitR, Matrix.mul_one, Matrix.nonsing_inv_mul R unitR]

/-- Whitening transforms the physical reference stiffness into identity. -/
theorem fitted_whitening_reference_identity (M : ℕ) :
    (fittedWhitening M)ᵀ * fittedReferenceMatrix M * fittedWhitening M = 1 := by
  rw [← fitted_reference_gradient_gram]
  calc
    _ = (fittedGradientFrame M)ᵀ * fittedGradientFrame M := by
      rw [fittedGradientFrame,Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := fitted_gradient_frame_gram M

/-- A coefficient change between two actual discretizations gives the
same preconditioned operator as its Gauss-slot defect sandwich. -/
theorem fitted_gradient_defect {M : ℕ} (a b : Fin M × Fin M → ℝ) :
    (fittedGradientFrame M)ᵀ * diagonal (fittedGaussWeight a - fittedGaussWeight b) *
      fittedGradientFrame M =
    (fittedWhitening M)ᵀ * (fittedNodalMatrix a - fittedNodalMatrix b) * fittedWhitening M := by
  have hd : diagonal (fittedGaussWeight a - fittedGaussWeight b) =
      diagonal (fittedGaussWeight a) - diagonal (fittedGaussWeight b) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, fitted_gauss_gram a, fitted_gauss_gram b, fittedGradientFrame,
    Matrix.transpose_mul, Matrix.mul_sub]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
