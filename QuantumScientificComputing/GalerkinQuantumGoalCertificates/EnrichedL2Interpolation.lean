module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedInterpolation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# L² estimates for exact nodal interpolation


The estimates use the measured square of a derivative over each physical
cell. Derivatives at the two cell endpoints are unnecessary.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped Interval

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Cauchy–Schwarz against the constant function on an unoriented cell. -/
theorem cell_integral_square_le (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (cg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, g x)^2 ≤ (b-a) * (∫ x in a..b, (g x)^2) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  let d := b-a
  let μ := (∫ x in a..b, g x)/d
  have hd : 0 < d := sub_pos.mpr hab'
  have ig : IntervalIntegrable g volume a b :=
    (by simpa only [uIcc_of_le hab] using cg : ContinuousOn g [[a,b]]).intervalIntegrable
  have isq : IntervalIntegrable (fun x => (g x)^2) volume a b :=
    (by simpa only [uIcc_of_le hab, Pi.pow_def] using cg.pow 2 :
      ContinuousOn (fun x => (g x)^2) [[a,b]]).intervalIntegrable
  have nonneg : 0 ≤ ∫ x in a..b, (g x-μ)^2 :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
  have expand (x : ℝ) : (g x-μ)^2 = (g x)^2-2*μ*g x+μ^2 := by ring
  simp_rw [expand] at nonneg
  rw [intervalIntegral.integral_add (isq.sub (ig.const_mul (2*μ))) intervalIntegrable_const,
    intervalIntegral.integral_sub isq (ig.const_mul (2*μ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at nonneg
  have hmul : μ*d = (∫ x in a..b, g x) := div_mul_cancel₀ _ hd.ne'
  have hle := mul_le_mul_of_nonneg_right nonneg hd.le
  change (∫ x in a..b, g x)^2 ≤ d * (∫ x in a..b, (g x)^2)
  nlinarith only [hle, congrArg (fun z : ℝ => z*(∫ x in a..b, g x)) hmul,
    congrArg (fun z : ℝ => z*(μ*d)) hmul]

/-- Differences of two values in one cell are controlled by the cell's
derivative energy. Continuity and differentiability are cell-local. -/
theorem cell_difference_square_le (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (dg : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (x y : ℝ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x-f y)^2 ≤ (b-a)*(∫ z in a..b, (g z)^2) := by
  have ordered (r s : ℝ) (hr : a ≤ r) (hs : s ≤ b) (hrs : r ≤ s) :
      (f s-f r)^2 ≤ (b-a)*(∫ z in a..b, (g z)^2) := by
    have subset : Icc r s ⊆ Icc a b := fun _ ht => ⟨hr.trans ht.1, ht.2.trans hs⟩
    have gInt : IntervalIntegrable g volume r s :=
      (by simpa only [uIcc_of_le hrs] using cg.mono subset : ContinuousOn g [[r,s]]).intervalIntegrable
    have fullInt : IntervalIntegrable (fun z => (g z)^2) volume a b :=
      (by simpa only [uIcc_of_le hab, Pi.pow_def] using cg.pow 2 :
        ContinuousOn (fun z => (g z)^2) [[a,b]]).intervalIntegrable
    have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs (cf.mono subset)
      (fun t ht => dg t ⟨hr.trans_lt ht.1, ht.2.trans_le hs⟩) gInt
    have hsub := intervalIntegral.integral_mono_interval hr hrs hs
      (Filter.Eventually.of_forall (fun z => sq_nonneg (g z))) fullInt
    rw [← FTC]
    refine (cell_integral_square_le g r s hrs (cg.mono subset)).trans ?_
    exact mul_le_mul (by linarith) hsub
      (intervalIntegral.integral_nonneg_of_forall hrs (fun z => sq_nonneg (g z))) (sub_nonneg.mpr hab)
  rcases le_total y x with order | order
  · exact ordered y x hy.1 hx.2 order
  · rw [← neg_sub, neg_sq]
    exact ordered x y hx.1 hy.2 order

/-- The squared L² error of replacing the derivative by the exact nodal
secant is bounded by cell width squared times second derivative energy. -/
theorem q1_cell_deriv_L2 (f g gg : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (cgg : ContinuousOn gg (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Ioo a b, HasDerivAt g (gg x) x) :
    (∫ x in a..b, (g x-(f b-f a)/(b-a))^2) ≤ (b-a)^2*(∫ x in a..b, (gg x)^2) := by
  obtain ⟨c,hc,secant⟩ := exists_hasDerivAt_eq_slope f g hab cf df
  let B := (b-a)*(∫ x in a..b, (gg x)^2)
  have continuousError : ContinuousOn (fun x => (g x-(f b-f a)/(b-a))^2) (Icc a b) :=
    (cg.sub continuousOn_const).pow 2
  have integrableError : IntervalIntegrable (fun x => (g x-(f b-f a)/(b-a))^2) volume a b :=
    (by simpa only [uIcc_of_le hab.le] using continuousError :
      ContinuousOn (fun x => (g x-(f b-f a)/(b-a))^2) [[a,b]]).intervalIntegrable
  have localBound (x : ℝ) (hx : x ∈ Icc a b) : (g x-(f b-f a)/(b-a))^2 ≤ B := by
    rw [← secant]
    exact cell_difference_square_le g gg a b hab.le cg cgg dg x c hx ⟨hc.1.le,hc.2.le⟩
  calc
    _ ≤ ∫ _ in a..b, B :=
      intervalIntegral.integral_mono_on hab.le integrableError intervalIntegrable_const localBound
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [B]; ring

/-- The gradient of the affine interpolant is a cell-mean projection. Its
squared L² norm is no larger than the original derivative energy. -/
theorem q1_cell_slope_contraction (f g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    (b-a)*((f b-f a)/(b-a))^2 ≤ ∫ x in a..b, (g x)^2 := by
  have ig : IntervalIntegrable g volume a b :=
    (by simpa only [uIcc_of_le hab.le] using cg : ContinuousOn g [[a,b]]).intervalIntegrable
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le cf df ig
  have CS := cell_integral_square_le g a b hab.le cg
  rw [FTC] at CS
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  field_simp [(sub_pos.mpr hab).ne']
  nlinarith only [CS]

/-- The squared L² interpolation error of a function itself needs only its
first derivative. The endpoint interpolant uses unsmoothed nodal data. -/
theorem q1_cell_value_L2 (f g : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    (∫ x in a..b, (f x-q1Blend a (b-a) (f a) (f b) x)^2) ≤
      (b-a)^2*(∫ x in a..b, (g x)^2) := by
  let d := b-a
  let B := d*(∫ x in a..b, (g x)^2)
  have hda : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
  have hdb : b ∈ Icc a b := ⟨hab.le,le_rfl⟩
  have localBound (x : ℝ) (hx : x ∈ Icc a b) :
      (f x-q1Blend a d (f a) (f b) x)^2 ≤ B := by
    let θ := (x-a)/d
    let s := f x-f a
    let t := f x-f b
    have θ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
    have θ₁ : θ ≤ 1 := (div_le_one₀ (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a)
    have hs : s^2 ≤ B := cell_difference_square_le f g a b hab.le cf cg df x a hx hda
    have ht : t^2 ≤ B := cell_difference_square_le f g a b hab.le cf cg df x b hx hdb
    have convex : ((1-θ)*s+θ*t)^2 ≤ (1-θ)*s^2+θ*t^2 := by
      nlinarith only [mul_nonneg (mul_nonneg θ₀ (sub_nonneg.mpr θ₁)) (sq_nonneg (s-t))]
    rw [show f x-q1Blend a d (f a) (f b) x = (1-θ)*s+θ*t by dsimp [q1Blend, θ, s, t]; ring]
    exact convex.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr θ₁),
        mul_le_mul_of_nonneg_left ht θ₀])
  have continuousBlend : Continuous (q1Blend a d (f a) (f b)) :=
    continuous_const.add (((continuous_id.sub continuous_const).div_const d).mul continuous_const)
  have continuousError : ContinuousOn (fun x => (f x-q1Blend a d (f a) (f b) x)^2) (Icc a b) :=
    (cf.sub continuousBlend.continuousOn).pow 2
  have integrableError : IntervalIntegrable (fun x => (f x-q1Blend a d (f a) (f b) x)^2) volume a b :=
    (by simpa only [uIcc_of_le hab.le] using continuousError :
      ContinuousOn (fun x => (f x-q1Blend a d (f a) (f b) x)^2) [[a,b]]).intervalIntegrable
  calc
    _ ≤ ∫ _ in a..b, B :=
      intervalIntegral.integral_mono_on hab.le integrableError intervalIntegrable_const localBound
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [B,d]; ring

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
