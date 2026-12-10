module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedElements
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Bilinear interpolation on the physical enriched square grid


On each cell the actual nodal interpolant obeys pointwise first-derivative
error bounds for fields with bounded pure and mixed second derivatives.
The estimates use the physical fine width, independently of the material
address of the cell.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Set

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Affine interpolation of endpoint values in physical coordinates. -/
@[expose] noncomputable def q1Blend (a Δ u v x : ℝ) : ℝ :=
  u + (x-a)/Δ * (v-u)

/-- The nodal bilinear interpolant on a square of width Δ. -/
@[expose] noncomputable def q1Interpolate
    (f : ℝ → ℝ → ℝ) (a b Δ x y : ℝ) : ℝ :=
  q1Blend b Δ
    (q1Blend a Δ (f a b) (f (a+Δ) b) x)
    (q1Blend a Δ (f a (b+Δ)) (f (a+Δ) (b+Δ)) x) y

/-- The horizontal derivative is the affine interpolation of the two
horizontal edge slopes. -/
theorem q1_dx (f : ℝ → ℝ → ℝ) (a b Δ x y : ℝ) :
    HasDerivAt (fun s => q1Interpolate f a b Δ s y)
      (q1Blend b Δ ((f (a+Δ) b-f a b)/Δ)
        ((f (a+Δ) (b+Δ)-f a (b+Δ))/Δ) y) x := by
  unfold q1Interpolate q1Blend
  have h0 := (((hasDerivAt_id x).sub_const a).div_const Δ).mul_const (f (a+Δ) b - f a b)
  have h1 := (((hasDerivAt_id x).sub_const a).div_const Δ).mul_const
    (f (a+Δ) (b+Δ) - f a (b+Δ))
  have h := (h0.const_add (f a b)).add
    (((h1.const_add (f a (b+Δ))).sub (h0.const_add (f a b))).const_mul ((y-b)/Δ))
  convert h using 1
  · funext t
    rfl
  · ring

private theorem q1_transpose (f : ℝ → ℝ → ℝ) (a b Δ x y : ℝ) :
    q1Interpolate f a b Δ x y = q1Interpolate (fun t s => f s t) b a Δ y x := by
  unfold q1Interpolate q1Blend
  ring

/-- Derivative error for the actual fitted Q1 cell in the horizontal
direction. The pure derivative is controlled along x and the mixed
derivative controls variation in the other coordinate. -/
theorem q1_dx_error (f fx fxx fxy : ℝ → ℝ → ℝ) (a b Δ Cxx Cxy x y : ℝ)
    (hΔ : 0 < Δ) (hx : x ∈ Icc a (a+Δ)) (hy : y ∈ Icc b (b+Δ))
    (diff : ∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ), HasDerivAt (fun z => f z t) (fx s t) s)
    (pure : ∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fun z => fx z t) (fxx s t) s ∧ |fxx s t| ≤ Cxx)
    (mixed : ∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fx s) (fxy s t) t ∧ |fxy s t| ≤ Cxy) :
    |fx x y - deriv (fun s => q1Interpolate f a b Δ s y) x| ≤ Δ*(Cxx+Cxy) := by
  have hay : b ∈ Icc b (b+Δ) := ⟨le_rfl, by linarith⟩
  have hby : b+Δ ∈ Icc b (b+Δ) := ⟨by linarith, le_rfl⟩
  have Nxx : 0 ≤ Cxx := (abs_nonneg _).trans (pure x hx y hy).2
  have Nxy : 0 ≤ Cxy := (abs_nonneg _).trans (mixed x hx y hy).2
  have edge (t : ℝ) (ht : t ∈ Icc b (b+Δ)) :
      |fx x y - (f (a+Δ) t-f a t)/Δ| ≤ Δ*(Cxx+Cxy) := by
    obtain ⟨s, hs, eq⟩ := exists_hasDerivAt_eq_slope (fun z => f z t) (fun z => fx z t)
      (show a < a+Δ by linarith)
      (fun u hu => (diff u hu t ht).continuousAt.continuousWithinAt)
      (fun u hu => diff u ⟨hu.1.le,hu.2.le⟩ t ht)
    rw [show (a+Δ-a) = Δ by ring] at eq
    have convexX : Convex ℝ (Icc a (a+Δ)) := convex_Icc _ _
    have convexY : Convex ℝ (Icc b (b+Δ)) := convex_Icc _ _
    have closeX := convexX.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (pure u hu t ht).1.differentiableAt)
      (fun u hu => by rw [(pure u hu t ht).1.deriv, Real.norm_eq_abs]; exact (pure u hu t ht).2)
      ⟨hs.1.le, hs.2.le⟩ hx
    have closeY := convexY.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (mixed x hx u hu).1.differentiableAt)
      (fun u hu => by rw [(mixed x hx u hu).1.deriv, Real.norm_eq_abs]; exact (mixed x hx u hu).2)
      ht hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, eq] at closeX
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at closeY
    have xspan : |x-s| ≤ Δ := abs_le.mpr ⟨by linarith [hx.1,hs.2], by linarith [hx.2,hs.1]⟩
    have yspan : |y-t| ≤ Δ := abs_le.mpr ⟨by linarith [hy.1,ht.2], by linarith [hy.2,ht.1]⟩
    have d0 := closeX.trans (mul_le_mul_of_nonneg_left xspan Nxx)
    have d1 := closeY.trans (mul_le_mul_of_nonneg_left yspan Nxy)
    have hsum := abs_add_le (fx x y - fx x t) (fx x t - (f (a+Δ) t-f a t)/Δ)
    rw [sub_add_sub_cancel] at hsum
    nlinarith
  rw [(q1_dx f a b Δ x y).deriv]
  let θ := (y-b)/Δ
  have t0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hy.1) hΔ.le
  have t1 : θ ≤ 1 := (div_le_one₀ hΔ).mpr (by linarith [hy.2])
  let u := fx x y - (f (a+Δ) b-f a b)/Δ
  let v := fx x y - (f (a+Δ) (b+Δ)-f a (b+Δ))/Δ
  rw [show fx x y - q1Blend b Δ ((f (a+Δ) b-f a b)/Δ)
      ((f (a+Δ) (b+Δ)-f a (b+Δ))/Δ) y = (1-θ)*u + θ*v by
    unfold q1Blend u v θ
    ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr t1), abs_of_nonneg t0]
  have hb0 := mul_le_mul_of_nonneg_left (edge b hay) (sub_nonneg.mpr t1)
  have hb1 := mul_le_mul_of_nonneg_left (edge (b+Δ) hby) t0
  change (1-θ) * |u| ≤ _ at hb0
  change θ * |v| ≤ _ at hb1
  nlinarith

/-- The transposed argument controls the vertical derivative on the same
four physical vertices. -/
theorem q1_dy_error (f fy fyy fyx : ℝ → ℝ → ℝ) (a b Δ Cyy Cyx x y : ℝ)
    (hΔ : 0 < Δ) (hx : x ∈ Icc a (a+Δ)) (hy : y ∈ Icc b (b+Δ))
    (diff : ∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ), HasDerivAt (f s) (fy s t) t)
    (pure : ∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fy s) (fyy s t) t ∧ |fyy s t| ≤ Cyy)
    (mixed : ∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fun z => fy z t) (fyx s t) s ∧ |fyx s t| ≤ Cyx) :
    |fy x y - deriv (fun t => q1Interpolate f a b Δ x t) y| ≤ Δ*(Cyy+Cyx) := by
  simp_rw [q1_transpose f a b Δ x]
  exact q1_dx_error (fun t s => f s t) (fun t s => fy s t)
    (fun t s => fyy s t) (fun t s => fyx s t) b a Δ Cyy Cyx y x hΔ hy hx
    (fun t ht s hs => diff s hs t ht) (fun t ht s hs => pure s hs t ht)
    (fun t ht s hs => mixed s hs t ht)

/-- The actual Q1 reconstruction for cell (i,j) on the M by M grid, using
exactly the four nodal values of that cell on the common grid. -/
@[expose] noncomputable def enrichedCellInterpolant {M : ℕ} (v : Fin (M+1) × Fin (M+1) → ℝ)
    (cell : Fin M × Fin M) (x y : ℝ) : ℝ :=
  let Δ := (1 : ℝ)/M
  let c := cellNodes v cell
  q1Blend (cell.2.val * Δ) Δ
    (q1Blend (cell.1.val * Δ) Δ (c (0,0)) (c (1,0)) x)
    (q1Blend (cell.1.val * Δ) Δ (c (0,1)) (c (1,1)) x) y

/-- Sampling a field on the full refined grid and restricting to a fitted
cell produces the physical cell interpolant in the derivative estimates. -/
theorem enrichedCellInterpolant_sampling {M : ℕ}
    (f : ℝ → ℝ → ℝ) (cell : Fin M × Fin M) (x y : ℝ) :
    let Δ := (1 : ℝ)/M
    let v := fun i : Fin (M+1) × Fin (M+1) => f (i.1.val * Δ) (i.2.val * Δ)
    enrichedCellInterpolant v cell x y =
      q1Interpolate f (cell.1.val * Δ) (cell.2.val * Δ) Δ x y := by
  dsimp [enrichedCellInterpolant, q1Interpolate, cellNodes]
  push_cast
  simp [add_mul]

/-- On every actual grid cell the sampled approximant has the horizontal
pointwise derivative bound at the fine width 1/M. -/
theorem enrichedCell_dx_error {M : ℕ} (cell : Fin M × Fin M)
    (f fx fxx fxy : ℝ → ℝ → ℝ) (Cxx Cxy x y : ℝ) :
    let Δ := (1 : ℝ)/M
    let a := cell.1.val * Δ
    let b := cell.2.val * Δ
    let nodal := fun i : Fin (M+1) × Fin (M+1) => f (i.1.val * Δ) (i.2.val * Δ)
    x ∈ Icc a (a+Δ) → y ∈ Icc b (b+Δ) →
    (∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ), HasDerivAt (fun z => f z t) (fx s t) s) →
    (∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fun z => fx z t) (fxx s t) s ∧ |fxx s t| ≤ Cxx) →
    (∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fx s) (fxy s t) t ∧ |fxy s t| ≤ Cxy) →
    |fx x y - deriv (fun s => enrichedCellInterpolant nodal cell s y) x| ≤ Δ*(Cxx+Cxy) := by
  dsimp only
  intro hx hy diff pure mixed
  simp_rw [enrichedCellInterpolant_sampling f cell]
  exact q1_dx_error f fx fxx fxy _ _ _ Cxx Cxy x y
    (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt cell.1.isLt))) hx hy diff pure mixed

/-- On the same actual nodal grid the vertical derivative has the
corresponding pointwise error bound. -/
theorem enrichedCell_dy_error {M : ℕ} (cell : Fin M × Fin M)
    (f fy fyy fyx : ℝ → ℝ → ℝ) (Cyy Cyx x y : ℝ) :
    let Δ := (1 : ℝ)/M
    let a := cell.1.val * Δ
    let b := cell.2.val * Δ
    let nodal := fun i : Fin (M+1) × Fin (M+1) => f (i.1.val * Δ) (i.2.val * Δ)
    x ∈ Icc a (a+Δ) → y ∈ Icc b (b+Δ) →
    (∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ), HasDerivAt (f s) (fy s t) t) →
    (∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fy s) (fyy s t) t ∧ |fyy s t| ≤ Cyy) →
    (∀ s ∈ Icc a (a+Δ), ∀ t ∈ Icc b (b+Δ),
      HasDerivAt (fun z => fy z t) (fyx s t) s ∧ |fyx s t| ≤ Cyx) →
    |fy x y - deriv (fun t => enrichedCellInterpolant nodal cell x t) y| ≤ Δ*(Cyy+Cyx) := by
  dsimp only
  intro hx hy diff pure mixed
  simp_rw [enrichedCellInterpolant_sampling f cell]
  exact q1_dy_error f fy fyy fyx _ _ _ Cyy Cyx x y
    (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt cell.1.isLt))) hx hy diff pure mixed

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
