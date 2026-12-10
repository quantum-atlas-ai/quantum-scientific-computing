module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedPhysicalNeumann
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.TensorCellEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical loads on the fitted mesh


Ordinary and paired load words are interpreted before nodal assembly.
The paired primitive is linear on each half and vanishes at both ends.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix MeasureTheory Set
open scoped BigOperators Interval

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- One word contains both signed load amplitudes at their common raw address. -/
abbrev GalLoadBit (B : ℕ) := Bool × Fin (B+3)

/-- The two loads use the same selected address and differ only by the field index. -/
@[expose] noncomputable def galLoadAmplitude (B : ℕ) (field : Bool) (w : GalLoadBit B → Bool) : ℝ :=
  galSignedDyadic B (fun j => w (field,j))

/-- The ordinary load is constant across all subcells of the original block. -/
@[expose] noncomputable def galOrdinaryLoad (N r B : ℕ) (hr : 0 < r)
    (table : Fin N → GalLoadBit B → Bool) (field : Bool) (i : Fin (N*r)) : ℝ :=
  galLoadAmplitude B field (table (materialAddress N r hr i))

/-- The paired address is shared by the two adjacent equal-width blocks.
A single raw word is sufficient for both signs. -/
@[expose] def galPairLoadAddress (N r : ℕ) (hr : 0 < r) (i : Fin ((N*2)*r)) : Fin N :=
  let j := materialAddress (N*2) r hr i
  ⟨j.val/2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr j.isLt⟩

/-- One read determines the positive value on the first half and its
negative on the second half, on every refined cell. -/
@[expose] noncomputable def galPairedLoad (N r B : ℕ) (hr : 0 < r)
    (table : Fin N → GalLoadBit B → Bool) (field : Bool) (i : Fin ((N*2)*r)) : ℝ :=
  let j := materialAddress (N*2) r hr i
  let a := galLoadAmplitude B field (table (galPairLoadAddress N r hr i))
  if j.val % 2 = 0 then a else -a

/-- The public sine profile of the actual primal, directional and
observation loads. -/
@[expose] noncomputable def galLoadProfile (y : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (Real.pi*y)

/-- Assemble the physical load by integrating against every actual
zero-trace nodal basis function on the fitted cells. -/
@[expose] noncomputable def galFittedLoadColumn {M : ℕ} (f : Fin M → ℝ) :
    Matrix (FittedInterior M) Unit ℂ :=
  fun i _ =>
    let Δ := (1 : ℝ)/M
    let v := fittedDirichletExtend M (Pi.single i 1)
    (∑ c : Fin M × Fin M,
      let a := c.1.val * Δ
      let b := c.2.val * Δ
      f c.1 * tensorCellIntegral a (a+Δ) b (b+Δ)
        (fun x y => galLoadProfile y * enrichedCellInterpolant v c x y) : ℝ)

/-- The triangular primitive used to compensate a signed pair. -/
@[expose] noncomputable def galPairPrimitive (a h q x : ℝ) : ℝ :=
  if x ≤ a+h then q*(x-a) else q*(a+2*h-x)

/-- The physical primitive vanishes at the pair endpoints and its scale
is at most the half width for every allowed amplitude. -/
theorem gal_pair_primitive_bound (a h q x : ℝ) (hp : 0 < h) (hq : |q| ≤ 1)
    (hx : x ∈ Icc a (a+2*h)) :
    galPairPrimitive a h q a = 0 ∧ galPairPrimitive a h q (a+2*h) = 0 ∧
      |galPairPrimitive a h q x| ≤ h := by
  unfold galPairPrimitive
  rw [ite_eq_left (by linarith : a ≤ a+h), sub_self, mul_zero,
    ite_eq_right (by linarith : ¬ a+2*h ≤ a+h),sub_self,mul_zero]
  refine ⟨rfl,rfl,?_⟩
  have L (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ h) : |q*t| ≤ h := by
    rw [abs_mul,abs_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_right hq h₀).trans (by rw [one_mul]; exact h₁)
  split_ifs with split
  · exact L _ (sub_nonneg.mpr hx.1) (by linarith)
  · exact L _ (sub_nonneg.mpr hx.2) (by linarith)

/-- The signed pair against a continuous test can be integrated by
parts independently on its two halves, with cancellation at the midpoint. -/
theorem gal_pair_load_by_parts (a h q : ℝ) (hp : 0 < h) (v dL dR : ℝ → ℝ)
    (cl : ContinuousOn v (Icc a (a+h))) (cr : ContinuousOn v (Icc (a+h) (a+2*h)))
    (dl : ∀ x ∈ Ioo a (a+h), HasDerivAt v (dL x) x)
    (dr : ∀ x ∈ Ioo (a+h) (a+2*h), HasDerivAt v (dR x) x)
    (il : IntervalIntegrable dL volume a (a+h))
    (ir : IntervalIntegrable dR volume (a+h) (a+2*h)) :
    (∫ x in a..a+h, q*v x) + (∫ x in a+h..a+2*h, (-q)*v x) =
      -(∫ x in a..a+h, q*(x-a)*dL x) - (∫ x in a+h..a+2*h, q*(a+2*h-x)*dR x) := by
  have hl : a ≤ a+h := by linarith
  have hr : a+h ≤ a+2*h := by linarith
  have left := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ => q*(x-a)) (u' := fun _ : ℝ => q) (v := v) (v' := dL)
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    (by simpa only [uIcc_of_le hl] using cl)
    (fun x _ => by simpa using ((hasDerivAt_id x).sub_const a).const_mul q)
    (by simpa only [min_eq_left hl,max_eq_right hl] using dl)
    intervalIntegrable_const il
  have right := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ => q*(a+2*h-x)) (u' := fun _ : ℝ => -q) (v := v) (v' := dR)
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    (by simpa only [uIcc_of_le hr] using cr)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_sub (a+2*h)).const_mul q)
    (by simpa only [min_eq_left hr,max_eq_right hr] using dr)
    intervalIntegrable_const ir
  simp only [sub_self,mul_zero,zero_mul] at left right
  have midpoint : a+2*h-(a+h) = a+h-a := by ring
  rw [midpoint] at right
  linarith

/-- The public observation selects the grid cells in the physical strip
from one half to three quarters. The mesh in the contract aligns its endpoints. -/
@[expose] noncomputable def galObservationField (M : ℕ) (i : Fin M) : ℝ :=
  if M ≤ 2*i.val ∧ 4*i.val < 3*M then 1 else 0

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Solving with the actual paid defects and the integrated loads gives
the four assembled equations after pulling the normalized columns
back to the physical nodal variables. -/
theorem gal_fitted_loaded_neumann_equations (N r B : ℕ) (hr : 0 < r) (empty : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (g p : Fin (N*r) → ℝ) :
    let S := fittedComplexWhitening (N*r)
    let P := fittedOracleDefect N r B hr empty false table
    let D := fittedOracleDefect N r B hr empty true table
    let A := (fittedNodalMatrix (fittedTableCoefficient N r B hr false table)).map Complex.ofReal
    let T := ((fittedReferenceMatrix (N*r)) -
      fittedNodalMatrix (fittedTableCoefficient N r B hr true table)).map Complex.ofReal
    let G := galFittedLoadColumn g
    let F := galFittedLoadColumn p
    let J := galFittedLoadColumn (galObservationField (N*r))
    let primal := galPhysicalFittedPair P D (Sᴴ*G) (Sᴴ*F)
    let dual := galPhysicalFittedPair P D (Sᴴ*J) 0
    A * (S*primal.1) = G ∧ A * (S*primal.2) = F + T * (S*primal.1) ∧
      A * (S*dual.1) = J ∧ A * (S*dual.2) = T * (S*dual.1) := by
  dsimp only
  let I := FittedInterior (N*r)
  let S := fittedComplexWhitening (N*r)
  let A : Matrix I I ℂ :=
    (fittedNodalMatrix (fittedTableCoefficient N r B hr false table)).map Complex.ofReal
  let T : Matrix I I ℂ :=
    (fittedReferenceMatrix (N*r) -
      fittedNodalMatrix (fittedTableCoefficient N r B hr true table)).map Complex.ofReal
  let P := fittedOracleDefect N r B hr empty false table
  let D := fittedOracleDefect N r B hr empty true table
  let G := galFittedLoadColumn g
  let F := galFittedLoadColumn p
  let J := galFittedLoadColumn (galObservationField (N*r))
  let u := galPhysicalFittedPair P D (Sᴴ*G) (Sᴴ*F)
  let z := galPhysicalFittedPair P D (Sᴴ*J) 0
  have reference : Sᴴ * ((fittedReferenceMatrix (N*r)).map Complex.ofReal) * S = 1 :=
    fitted_normalized_reference (N*r)
  have hd : IsUnit Sᴴ.det := by
    have e := congrArg Matrix.det reference
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at e
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (e.symm ▸ isUnit_one))
  have cancel (x y : Matrix I Unit ℂ) (h : Sᴴ*x = Sᴴ*y) : x = y := by
    have e := congrArg (fun X : Matrix I Unit ℂ => (Sᴴ)⁻¹*X) h
    simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.one_mul] using e
  obtain ⟨ug,ut,zj,zw⟩ := gal_fitted_four_neumann_equations N r B hr empty table promise (Sᴴ*G) (Sᴴ*F) (Sᴴ*J)
  have hdirection : D = Sᴴ*T*S := by
    change fittedOracleDefect N r B hr empty true table = _
    unfold fittedOracleDefect
    rw [fitted_material_word_physical N r B hr empty true table promise]
    have multiply (X Y : Matrix I I ℝ) :
        (X*Y).map (Complex.ofReal : ℝ → ℂ) = X.map Complex.ofReal * Y.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    have transpose : ((fittedWhitening (N*r))ᵀ).map (Complex.ofReal : ℝ → ℂ) = Sᴴ := by
      ext i j
      simp [S,fittedComplexWhitening,Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [multiply,multiply,transpose,← fittedComplexWhitening]
  change A*(S*u.1) = G ∧ A*(S*u.2) = F+T*(S*u.1) ∧
    A*(S*z.1) = J ∧ A*(S*z.2) = T*(S*z.1)
  refine ⟨cancel _ _ ?_,cancel _ _ ?_,cancel _ _ ?_,cancel _ _ ?_⟩
  · simpa only [Matrix.mul_assoc,fittedNormalizedMatrix] using ug
  · change (Sᴴ*A*S)*u.2 = Sᴴ*F+D*u.1 at ut
    rw [hdirection] at ut
    simpa only [Matrix.mul_assoc,Matrix.mul_add] using ut
  · simpa only [Matrix.mul_assoc,fittedNormalizedMatrix] using zj
  · change (Sᴴ*A*S)*z.2 = D*z.1 at zw
    rw [hdirection] at zw
    simpa only [Matrix.mul_assoc] using zw

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
