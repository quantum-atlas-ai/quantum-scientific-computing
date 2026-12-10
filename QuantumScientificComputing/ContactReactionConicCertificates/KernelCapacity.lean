module

public import QuantumScientificComputing.ContactReactionConicCertificates.Round3
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform capacity from a common region of the Coulomb feature measure

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace QuantumScientificComputing.ContactReactionConicCertificates

/-- A ball-overlap representation pairs integrated unit-mass features with
the same center and radius, using a positive scale factor. -/
noncomputable def featureMatrix {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (γ : ℝ) (F : Fin n → Ω → ℝ) (i j : Fin n) : ℝ :=
  γ * ∫ ω, F i ω * F j ω ∂μ

/-- The signed finite Galerkin energy is an integral of a square. -/
theorem featureMatrix_energy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (γ : ℝ) (F : Fin n → Ω → ℝ)
    (hF : ∀ i j, Integrable (fun ω ↦ F i ω * F j ω) μ) (z : Fin n → ℝ) :
    matrixPairing (featureMatrix μ γ F) z z = γ * ∫ ω, (∑ i, z i * F i ω)^2 ∂μ := by
  classical
  have hi (i j : Fin n) : Integrable (fun ω ↦ z i * z j * (F i ω * F j ω)) μ :=
    (hF i j).const_mul _
  have hz (ω : Ω) : (∑ i, z i * F i ω)^2 =
      ∑ i, ∑ j, z i * z j * (F i ω * F j ω) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [hz]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hi i j))]
  simp only [integral_finsetSum Finset.univ (fun j _ ↦ hi _ j), integral_const_mul]
  unfold matrixPairing featureMatrix
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A positive feature slab on which every unit-mass panel has unit value
gives a uniform force capacity, including for signed displacements. -/
theorem featureMatrix_capacity {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (γ : ℝ) (hγ : 0 < γ) (F : Fin n → Ω → ℝ)
    (hF : ∀ i j, Integrable (fun ω ↦ F i ω * F j ω) μ)
    (slab : Set Ω) (hs : MeasurableSet slab) (hm : 0 < μ.real slab) (hfin : μ slab ≠ ∞)
    (hunit : ∀ i ω, ω ∈ slab → F i ω = 1) (z : Fin n → ℝ) :
    (∑ i, z i)^2 ≤ (1/(γ*μ.real slab)) * matrixPairing (featureMatrix μ γ F) z z := by
  classical
  let a := (∑ i, z i)^2
  let full (ω : Ω) := (∑ i, z i * F i ω)^2
  have hFull : Integrable full μ := by
    have hEq : full = fun ω ↦ ∑ i, ∑ j, z i * z j * (F i ω * F j ω) := by
      funext ω
      unfold full
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hF i j).const_mul _
  have hComp : slab.indicator (fun _ ↦ a) ≤ full := by
    intro ω
    by_cases hw : ω ∈ slab
    · simp [hw, full, a, hunit _ _ hw]
    · simpa [Set.indicator_of_notMem hw, full] using sq_nonneg (∑ i, z i * F i ω)
  have hInt : Integrable (slab.indicator fun _ ↦ a) μ :=
    (integrableOn_const hfin).integrable_indicator hs
  have hL : μ.real slab * a ≤ ∫ ω, full ω ∂μ := by
    simpa [integral_indicator_const, hs, smul_eq_mul] using integral_mono hInt hFull hComp
  rw [featureMatrix_energy μ γ F hF z]
  have hp : 0 < γ*μ.real slab := mul_pos hγ hm
  change a ≤ 1/(γ*μ.real slab) * (γ * ∫ ω, full ω ∂μ)
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hp).mpr
  calc
    _ = γ * (μ.real slab * a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL hγ.le

/-- The feature of a normalized panel is its mass inside the given ball. -/
noncomputable def panelBallMass {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (ν : Measure X) (φ : X → ℝ) (c : X) (r : ℝ) : ℝ :=
  ∫ x in Metric.closedBall c r, φ x ∂ν

/-- Large balls centered in the enclosing ball capture the entire panel,
independently of the panel size, shape or activity. -/
theorem panelBallMass_one {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) (φ : X → ℝ) (p c : X) (L r : ℝ)
    (hφ : ∀ x ∉ Metric.closedBall p L, φ x = 0) (hm : ∫ x, φ x ∂ν = 1)
    (hc : c ∈ Metric.closedBall p L) (hr : 2*L ≤ r) :
    panelBallMass ν φ c r = 1 := by
  unfold panelBallMass
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, ← hm]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.closedBall c r
  · exact Set.indicator_of_mem hx _
  · have hOut : x ∉ Metric.closedBall p L := by
      intro h
      apply hx
      rw [Metric.mem_closedBall] at hc h ⊢
      exact (dist_triangle_right x c p).trans (by linarith)
    simp [Set.indicator_of_notMem hx, hφ x hOut]

/-- For the three-dimensional overlap polynomial, the radial integrand
after multiplication by the density r⁻⁵. -/
noncomputable def overlapRadial (d r : ℝ) : ℝ :=
  (4*Real.pi/3) * r^(-2:ℝ) - (Real.pi*d) * r^(-3:ℝ) +
    (Real.pi*d^3/12) * r^(-5:ℝ)

/-- Integrating the ball-overlap polynomial above the touching radius
recovers exactly the Coulomb factor π/d. -/
theorem overlap_radial_integral (d : ℝ) (hd : 0 < d) :
    (∫ r in Ioi (d/2), overlapRadial d r) = Real.pi/d := by
  have hh : 0 < d/2 := by positivity
  have h₂ := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hh
  have h₃ := integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hh
  have h₅ := integrableOn_Ioi_rpow_of_lt (a := -5) (by norm_num) hh
  let f : ℝ → ℝ := fun r ↦ (4*Real.pi/3)*r^(-2:ℝ)
  let g : ℝ → ℝ := fun r ↦ (Real.pi*d)*r^(-3:ℝ)
  let h : ℝ → ℝ := fun r ↦ (Real.pi*d^3/12)*r^(-5:ℝ)
  change (∫ r in Ioi (d/2), (f - g) r + h r) = _
  rw [integral_add (f := f - g) ((h₂.const_mul _).sub (h₃.const_mul _)) (h₅.const_mul _)]
  change (∫ r in Ioi (d/2), f r - g r) + _ = _
  rw [integral_sub (f := f) (g := g) (h₂.const_mul _) (h₃.const_mul _)]
  dsimp [f, g, h]
  simp only [integral_const_mul]
  rw [integral_Ioi_rpow_of_lt (by norm_num) hh,
    integral_Ioi_rpow_of_lt (by norm_num) hh,
    integral_Ioi_rpow_of_lt (by norm_num) hh]
  norm_num
  simp only [← inv_pow, inv_div]
  field_simp [hd.ne']
  ring_nf
  have hInv : (d*(1/2))⁻¹ = 2/d := by
    rw [show d*(1/2) = d/2 by ring, inv_div]
  rw [Real.rpow_neg_one, hInv]
  field_simp [hd.ne']
  norm_num

/-- One pair of panel masses expands as an integral against the
pointwise overlap kernel by Fubini. The integrability hypothesis is
on the actual product integrand, prior to taking either iterated integral. -/
theorem panel_feature_assembly {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure X) [SFinite ν] (μ : Measure Ω) [SFinite μ]
    (mask : Ω → X → ℝ) (φ ψ : X → ℝ) (K : X → X → ℝ)
    (hKer : ∀ᵐ z : X × X ∂(ν.prod ν), (∫ w, mask w z.1*mask w z.2 ∂μ) = K z.1 z.2)
    (hInt : Integrable
      (fun z : Ω × (X × X) ↦ (φ z.2.1 * mask z.1 z.2.1) * (ψ z.2.2 * mask z.1 z.2.2))
      (μ.prod (ν.prod ν))) :
    (∫ w, (∫ x, φ x*mask w x ∂ν) * (∫ y, ψ y*mask w y ∂ν) ∂μ) =
      ∫ z : X × X, (φ z.1*ψ z.2) * K z.1 z.2 ∂(ν.prod ν) := by
  let f : Ω → X × X → ℝ := fun w z ↦ (φ z.1 * mask w z.1) * (ψ z.2 * mask w z.2)
  have he (w : Ω) : (∫ x, φ x*mask w x ∂ν) * (∫ y, ψ y*mask w y ∂ν) =
      ∫ z, f w z ∂(ν.prod ν) := by
    exact (integral_prod_mul (fun x ↦ φ x*mask w x) (fun y ↦ ψ y*mask w y)).symm
  simp_rw [he]
  rw [integral_integral_swap (f := f) hInt]
  apply integral_congr_ae
  filter_upwards [hKer] with z hz
  have hpoint (w : Ω) : f w z = (φ z.1*ψ z.2)*(mask w z.1*mask w z.2) := by dsimp [f]; ring
  simp_rw [hpoint]
  rw [integral_const_mul, hz]

/-- The capacity conclusion applies directly to the half-space Galerkin
matrix once the normalized panel supports, ball measure and pointwise
Coulomb overlap identity are supplied. -/
theorem halfspace_feature_capacity {n : ℕ} {X Ω : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
    (ν : Measure X) [SFinite ν] (μ : Measure Ω) [SFinite μ]
    (κ : ℝ) (hκ : 0 < κ) (φ : Fin n → X → ℝ) (mask : Ω → X → ℝ)
    (hKer : ∀ᵐ z : X × X ∂(ν.prod ν),
      (∫ w, mask w z.1*mask w z.2 ∂μ) = Real.pi / dist z.1 z.2)
    (hInt : ∀ i j, Integrable
      (fun z : Ω × (X × X) ↦ (φ i z.2.1 * mask z.1 z.2.1) * (φ j z.2.2 * mask z.1 z.2.2))
      (μ.prod (ν.prod ν)))
    (slab : Set Ω) (hs : MeasurableSet slab) (hfin : μ slab ≠ ∞)
    (L : ℝ) (hL : 0 < L) (hm : μ.real slab = Real.pi/(48*L))
    (hunit : ∀ i w, w ∈ slab → (∫ x, φ i x * mask w x ∂ν) = 1) :
    let S (i j : Fin n) : ℝ :=
      κ * ∫ z : X × X, (φ i z.1 * φ j z.2) / dist z.1 z.2 ∂(ν.prod ν)
    ∀ z : Fin n → ℝ, (∑ i, z i)^2 ≤ (48*L/κ) * matrixPairing S z z := by
  let F (i : Fin n) (w : Ω) := ∫ x, φ i x*mask w x ∂ν
  let S (i j : Fin n) :=
    κ * ∫ z : X × X, (φ i z.1 * φ j z.2) / dist z.1 z.2 ∂(ν.prod ν)
  have hS : featureMatrix μ (κ/Real.pi) F = S := by
    funext i j
    unfold featureMatrix S
    have h := panel_feature_assembly ν μ mask (φ i) (φ j)
      (fun x y ↦ Real.pi / dist x y) hKer (hInt i j)
    rw [show (∫ w, F i w * F j w ∂μ) =
        ∫ z : X × X, (φ i z.1*φ j z.2) * (Real.pi/dist z.1 z.2) ∂(ν.prod ν) from h]
    have hh (z : X × X) : (φ i z.1*φ j z.2)*(Real.pi/dist z.1 z.2) =
        Real.pi*((φ i z.1 * φ j z.2) / dist z.1 z.2) := by ring
    simp_rw [hh]
    rw [integral_const_mul]
    field_simp [Real.pi_ne_zero]
  change ∀ z : Fin n → ℝ, (∑ i, z i)^2 ≤ (48*L/κ) * matrixPairing S z z
  intro z
  have hProd (i j : Fin n) : Integrable (fun w ↦ F i w * F j w) μ := by
    apply (hInt i j).integral_prod_left.congr
    filter_upwards with w
    exact integral_prod_mul (fun x ↦ φ i x * mask w x) (fun y ↦ φ j y * mask w y)
  have h := featureMatrix_capacity μ (κ/Real.pi) (by positivity) F hProd slab hs
    (by rw [hm]; positivity) hfin hunit z
  rw [hS, hm] at h
  have hc : 1/(κ/Real.pi*(Real.pi/(48*L))) = 48*L/κ := by
    field_simp [hκ.ne', hL.ne', Real.pi_ne_zero]
  rw [hc] at h
  exact h

/-- The space of three-dimensional centers. The planar surface measure
may be supported in any affine plane in this ambient space. -/
abbrev ContactWorld := EuclideanSpace ℝ (Fin 3)

/-- Density of the radius variable in the overlap representation. -/
noncomputable def contactRadiusMeasure : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (r^(-5:ℝ)))

/-- Product of the weighted radius measure and ordinary center volume. -/
noncomputable def contactBallMeasure : Measure (ℝ × ContactWorld) :=
  contactRadiusMeasure.prod volume

/-- Ball indicator, projected to the planar panel before integration. -/
noncomputable def contactBallMask (w : ℝ × ContactWorld) (x : ContactWorld) : ℝ :=
  (Metric.closedBall w.2 w.1).indicator (fun _ ↦ 1) x

/-- Radii above twice the enclosing radius around centers in the
enclosing ball. Every such ball contains every panel. -/
def contactBallSlab (c : ContactWorld) (L : ℝ) : Set (ℝ × ContactWorld) :=
  Ioi (2*L) ×ˢ Metric.closedBall c L

/-- The weighted tail of the radius measure is a finite closed formula. -/
theorem contactRadius_tail (a : ℝ) (ha : 0 < a) :
    contactRadiusMeasure (Ioi a) = ENNReal.ofReal (1/(4*a^4)) := by
  unfold contactRadiusMeasure
  rw [withDensity_apply _ measurableSet_Ioi]
  have hi : Integrable (fun r : ℝ ↦ r^(-5:ℝ)) (volume.restrict (Ioi a)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun r : ℝ ↦ r^(-5:ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi a) measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (ha.le.trans hr.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  congr 1
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num
  field_simp [ha.ne']

/-- The common feature slab has exactly π/(48L) mass, from the real
radius tail and the volume of a three-dimensional enclosing ball. -/
theorem contactBallSlab_mass (c : ContactWorld) (L : ℝ) (hL : 0 < L) :
    contactBallMeasure (contactBallSlab c L) = ENNReal.ofReal (Real.pi/(48*L)) := by
  unfold contactBallMeasure contactBallSlab
  rw [Measure.prod_prod, contactRadius_tail (2*L) (by positivity),
    EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hL.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hL.ne']
  ring

/-- Turning the ball mask into a feature equals the restricted integral
of the actual panel basis. -/
theorem ballMask_panel (ν : Measure ContactWorld) (φ : ContactWorld → ℝ)
    (w : ℝ × ContactWorld) :
    (∫ x, φ x * contactBallMask w x ∂ν) = panelBallMass ν φ w.2 w.1 := by
  unfold panelBallMass
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.closedBall w.2 w.1 <;> simp [contactBallMask, hx]

/-- The standard ball-feature capacity uses exactly the proof-measurable
three-dimensional product measure, with no constants depending on the
mesh size. The Coulomb overlap identity is supplied on the planar
pair measure. -/
theorem ball_halfspace_capacity {n : ℕ} (ν : Measure ContactWorld) [SFinite ν]
    (κ : ℝ) (hκ : 0 < κ) (φ : Fin n → ContactWorld → ℝ)
    (c : ContactWorld) (L : ℝ) (hL : 0 < L)
    (hSupp : ∀ i x, x ∉ Metric.closedBall c L → φ i x = 0)
    (hUnit : ∀ i, ∫ x, φ i x ∂ν = 1)
    (hKer : ∀ᵐ z : ContactWorld × ContactWorld ∂(ν.prod ν),
      (∫ w, contactBallMask w z.1*contactBallMask w z.2 ∂contactBallMeasure) =
        Real.pi / dist z.1 z.2)
    (hInt : ∀ i j, Integrable
      (fun z : (ℝ × ContactWorld) × (ContactWorld × ContactWorld) ↦
        (φ i z.2.1 * contactBallMask z.1 z.2.1) * (φ j z.2.2 * contactBallMask z.1 z.2.2))
      (contactBallMeasure.prod (ν.prod ν))) :
    let S (i j : Fin n) : ℝ :=
      κ * ∫ z : ContactWorld × ContactWorld, (φ i z.1 * φ j z.2) / dist z.1 z.2 ∂(ν.prod ν)
    ∀ z : Fin n → ℝ, (∑ i, z i)^2 ≤ (48*L/κ) * matrixPairing S z z := by
  have : SigmaFinite contactRadiusMeasure := by
    unfold contactRadiusMeasure
    infer_instance
  have : SFinite contactBallMeasure := by
    unfold contactBallMeasure
    infer_instance
  apply halfspace_feature_capacity ν contactBallMeasure κ hκ φ contactBallMask hKer hInt
    (contactBallSlab c L) (measurableSet_Ioi.prod Metric.isClosed_closedBall.measurableSet)
  · rw [contactBallSlab_mass c L hL]
    exact ENNReal.ofReal_ne_top
  · exact hL
  · unfold Measure.real
    rw [contactBallSlab_mass c L hL, ENNReal.toReal_ofReal (by positivity)]
  · intro i w hw
    rw [ballMask_panel]
    exact panelBallMass_one ν (φ i) c w.2 L w.1 (hSupp i) (hUnit i) hw.2 hw.1.le


/-- The cross-sectional volume of the two caps meeting at the
bisecting plane. The identity is valid from the touching radius on. -/
theorem lens_cap_polynomial (d r : ℝ) :
    (2 * ∫ t in (d/2)..r, Real.pi*(r^2-t^2)) =
      4*Real.pi*r^3/3 - Real.pi*d*r^2 + Real.pi*d^3/12 := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ t^2) volume (d/2) r :=
    (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ r^2) volume (d/2) r) hi,
    intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- On any distinct pair, spherical lens volumes imply the Coulomb
overlap identity for the actual ball masks and radius measure. The
volume premise is the geometric slice identity in aligned coordinates. -/
theorem ball_kernel_from_lens (x y : ContactWorld) (hd : 0 < dist x y)
    (hVol : ∀ r : ℝ, volume.real (Metric.closedBall x r ∩ Metric.closedBall y r) =
      if dist x y / 2 < r then
        4*Real.pi*r^3/3 - Real.pi*(dist x y)*r^2 + Real.pi*(dist x y)^3/12 else 0)
    (hI : Integrable (fun w ↦ contactBallMask w x * contactBallMask w y) contactBallMeasure) :
    (∫ w, contactBallMask w x * contactBallMask w y ∂contactBallMeasure) =
      Real.pi / dist x y := by
  have : SigmaFinite contactRadiusMeasure := by
    unfold contactRadiusMeasure
    infer_instance
  unfold contactBallMeasure at hI ⊢
  rw [integral_prod _ hI]
  have hCenter (r : ℝ) :
      (∫ a, contactBallMask (r,a) x * contactBallMask (r,a) y) =
        volume.real (Metric.closedBall x r ∩ Metric.closedBall y r) := by
    rw [← integral_indicator_one
      (Metric.isClosed_closedBall.measurableSet.inter Metric.isClosed_closedBall.measurableSet)]
    apply integral_congr_ae
    filter_upwards with a
    have hx : x ∈ Metric.closedBall a r ↔ a ∈ Metric.closedBall x r := by
      simp only [Metric.mem_closedBall, dist_comm x a]
    have hy : y ∈ Metric.closedBall a r ↔ a ∈ Metric.closedBall y r := by
      simp only [Metric.mem_closedBall, dist_comm y a]
    by_cases ha : a ∈ Metric.closedBall x r <;> by_cases hb : a ∈ Metric.closedBall y r <;>
      simp [contactBallMask, hx, hy, ha, hb]
  simp_rw [hCenter, hVol]
  unfold contactRadiusMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  let d := dist x y
  have ho (r : ℝ) : (ENNReal.ofReal (r^(-5:ℝ))).toReal •
      (if d/2 < r then 4*Real.pi*r^3/3-Real.pi*d*r^2+Real.pi*d^3/12 else 0) =
        (Ioi (d/2)).indicator (overlapRadial d) r := by
    by_cases hr : d/2 < r
    · have hpos : 0 < r := by dsimp [d] at hr; linarith
      rw [ite_eq_left hr, Set.indicator_of_mem (show r ∈ Ioi (d/2) from hr), ENNReal.toReal_ofReal (Real.rpow_nonneg hpos.le _)]
      simp only [smul_eq_mul, overlapRadial]
      norm_num [Real.rpow_neg hpos.le]
      field_simp [hpos.ne']
    · rw [ite_eq_right hr, smul_zero, Set.indicator_of_notMem (show r ∉ Ioi (d/2) from hr)]
  calc
    _ = ∫ r, (Ioi (d/2)).indicator (overlapRadial d) r := integral_congr_ae (ae_of_all _ ho)
    _ = _ := by rw [integral_indicator measurableSet_Ioi]; exact overlap_radial_integral d hd

end QuantumScientificComputing.ContactReactionConicCertificates
