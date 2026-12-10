module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedL2Interpolation
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor-product derivative error in integrated cell energy


The affine contraction is used on one axis at a time. The mixed error is
estimated in its own interpolation direction before changing the order of
integration. All integrals are over the physical cells.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Function MeasureTheory Set
open scoped Interval BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The iterated integral in the physical tensor-cell coordinates. -/
@[expose] noncomputable def tensorCellIntegral (a A b B : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in b..B, ∫ x in a..A, F x y

private theorem tensor_x_integrable {a A b B : ℝ} {F : ℝ → ℝ → ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (cf : ContinuousOn F.uncurry (Icc a A ×ˢ Icc b B)) :
    IntervalIntegrable (fun y => ∫ x in a..A, F x y) volume b B := by
  have rectangle : IntegrableOn F.uncurry (Icc a A ×ˢ Icc b B) :=
    cf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have product : Integrable F.uncurry ((volume.restrict (Icc a A)).prod (volume.restrict (Icc b B))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact rectangle
  have integrated := product.integral_prod_right
  rw [intervalIntegrable_iff, uIoc_of_le hb]
  simp_rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
  have onBox : IntegrableOn (fun y => ∫ x in Icc a A, F x y) (Icc b B) volume := integrated
  exact onBox.mono_set Ioc_subset_Icc_self

private theorem tensor_inner_integrable {a A b B y : ℝ} {F : ℝ → ℝ → ℝ}
    (ha : a ≤ A) (hy : y ∈ Icc b B) (cf : ContinuousOn F.uncurry (Icc a A ×ˢ Icc b B)) :
    IntervalIntegrable (fun x => F x y) volume a A := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ha]
  exact cf.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,hy⟩)

/-- Reordering the two interval integrals is valid on every closed cell
for a continuous integrand. -/
theorem tensor_cell_integral_swap {a A b B : ℝ} {F : ℝ → ℝ → ℝ}
    (ha : a ≤ A) (hb : b ≤ B) (cf : ContinuousOn F.uncurry (Icc a A ×ˢ Icc b B)) :
    tensorCellIntegral a A b B F = tensorCellIntegral b B a A (fun y x => F x y) := by
  unfold tensorCellIntegral
  symm
  apply intervalIntegral_intervalIntegral_swap
  exact (cf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (by simpa only [uIoc_of_le ha, uIoc_of_le hb] using
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem tensor_integral_mono_inner {a A b B : ℝ} {F G : ℝ → ℝ → ℝ}
    (ha : a ≤ A) (hb : b ≤ B)
    (cf : ContinuousOn F.uncurry (Icc a A ×ˢ Icc b B))
    (cg : ContinuousOn G.uncurry (Icc a A ×ˢ Icc b B))
    (order : ∀ y ∈ Icc b B, (∫ x in a..A, F x y) ≤ ∫ x in a..A, G x y) :
    tensorCellIntegral a A b B F ≤ tensorCellIntegral a A b B G :=
  intervalIntegral.integral_mono_on hb
    (tensor_x_integrable ha hb cf) (tensor_x_integrable ha hb cg) order

private theorem tensor_integral_add {a A b B : ℝ} {F G : ℝ → ℝ → ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (cf : ContinuousOn F.uncurry (Icc a A ×ˢ Icc b B))
    (cg : ContinuousOn G.uncurry (Icc a A ×ˢ Icc b B)) :
    tensorCellIntegral a A b B (fun x y => F x y + G x y) =
      tensorCellIntegral a A b B F + tensorCellIntegral a A b B G := by
  unfold tensorCellIntegral
  rw [← intervalIntegral.integral_add (tensor_x_integrable ha hb cf) (tensor_x_integrable ha hb cg)]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [uIcc_of_le hb] at hy
  exact intervalIntegral.integral_add (tensor_inner_integrable ha hy cf) (tensor_inner_integrable ha hy cg)

private theorem tensor_integral_const_mul (a A b B r : ℝ) (F : ℝ → ℝ → ℝ) :
    tensorCellIntegral a A b B (fun x y => r*F x y) =
      r * tensorCellIntegral a A b B F := by
  unfold tensorCellIntegral
  simp_rw [intervalIntegral.integral_const_mul]

private theorem tensor_integral_add_square {a A b B : ℝ} {F G : ℝ → ℝ → ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (cf : ContinuousOn F.uncurry (Icc a A ×ˢ Icc b B))
    (cg : ContinuousOn G.uncurry (Icc a A ×ˢ Icc b B)) :
    tensorCellIntegral a A b B (fun x y => (F x y+G x y)^2) ≤
      2*(tensorCellIntegral a A b B (fun x y => (F x y)^2) +
        tensorCellIntegral a A b B (fun x y => (G x y)^2)) := by
  have csF : ContinuousOn (fun p : ℝ × ℝ => (F p.1 p.2)^2) (Icc a A ×ˢ Icc b B) := cf.pow 2
  have csG : ContinuousOn (fun p : ℝ × ℝ => (G p.1 p.2)^2) (Icc a A ×ˢ Icc b B) := cg.pow 2
  have cs : ContinuousOn (fun p : ℝ × ℝ => (F p.1 p.2+G p.1 p.2)^2) (Icc a A ×ˢ Icc b B) :=
    (cf.add cg).pow 2
  have cR : ContinuousOn (fun p : ℝ × ℝ => 2*((F p.1 p.2)^2+(G p.1 p.2)^2))
        (Icc a A ×ˢ Icc b B) := continuousOn_const.mul (csF.add csG)
  let L := fun x y => (F x y+G x y)^2
  let R := fun x y => 2*((F x y)^2+(G x y)^2)
  have mono := tensor_integral_mono_inner (F := L) (G := R) ha hb cs cR (fun y hy =>
    intervalIntegral.integral_mono_on ha (tensor_inner_integrable (F := L) ha hy cs)
      (tensor_inner_integrable (F := R) ha hy cR) (fun x _ => by
        dsimp [L,R]
        nlinarith [sq_nonneg (F x y-G x y)]))
  dsimp only [L,R] at mono
  rw [tensor_integral_const_mul, tensor_integral_add (F := fun x y => (F x y)^2)
    (G := fun x y => (G x y)^2) ha hb csF csG] at mono
  exact mono

set_option maxHeartbeats 650000 in
/-- The exact tensor interpolant satisfies the integrated horizontal
derivative estimate under cell-local pure and mixed derivative data. -/
theorem q1_tensor_dx_squared_L2 (a b Δ : ℝ) (hΔ : 0 < Δ)
    (f fx fxx fxy : ℝ → ℝ → ℝ)
    (cf : ContinuousOn f.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (cfx : ContinuousOn fx.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (cfxx : ContinuousOn fxx.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (cfxy : ContinuousOn fxy.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (df : ∀ x ∈ Ioo a (a+Δ), ∀ y ∈ Icc b (b+Δ), HasDerivAt (fun t => f t y) (fx x y) x)
    (dxx : ∀ x ∈ Ioo a (a+Δ), ∀ y ∈ Icc b (b+Δ), HasDerivAt (fun t => fx t y) (fxx x y) x)
    (dxy : ∀ x ∈ Icc a (a+Δ), ∀ y ∈ Ioo b (b+Δ), HasDerivAt (fx x) (fxy x y) y) :
    tensorCellIntegral a (a+Δ) b (b+Δ) (fun x y =>
      (fx x y - deriv (fun t => q1Interpolate f a b Δ t y) x)^2) ≤
      2*Δ^2*(tensorCellIntegral a (a+Δ) b (b+Δ) (fun x y => (fxx x y)^2) +
        tensorCellIntegral a (a+Δ) b (b+Δ) (fun x y => (fxy x y)^2)) := by
  let A := a+Δ
  let B := b+Δ
  have ha : a < A := by dsimp [A]; linarith
  have hb : b < B := by dsimp [B]; linarith
  have lenx : A-a = Δ := by dsimp [A]; ring
  have leny : B-b = Δ := by dsimp [B]; ring
  let T (F : ℝ → ℝ → ℝ) (x y : ℝ) := F x y-q1Blend b Δ (F x b) (F x B) y
  let X (F : ℝ → ℝ → ℝ) (y : ℝ) := (F A y-F a y)/Δ
  let E (x y : ℝ) := fx x y-X f y
  let C (_ y : ℝ) := X (T f) y
  let Rec := Icc a A ×ˢ Icc b B
  have atx {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry Rec) {y : ℝ} (hy : y ∈ Icc b B) :
      ContinuousOn (fun x => F x y) (Icc a A) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩)
  have aty {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry Rec) {x : ℝ} (hx : x ∈ Icc a A) :
      ContinuousOn (F x) (Icc b B) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)
  have ca : a ∈ Icc a A := ⟨le_rfl,ha.le⟩
  have cA : A ∈ Icc a A := ⟨ha.le,le_rfl⟩
  have cb : b ∈ Icc b B := ⟨le_rfl,hb.le⟩
  have cB : B ∈ Icc b B := ⟨hb.le,le_rfl⟩
  have cT {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry Rec) :
      ContinuousOn (T F).uncurry Rec := by
    have hl : ContinuousOn (fun p : ℝ × ℝ => F p.1 b) Rec :=
      (atx hF cb).comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hr : ContinuousOn (fun p : ℝ × ℝ => F p.1 B) Rec :=
      (atx hF cB).comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have blend : ContinuousOn (fun p : ℝ × ℝ => q1Blend b Δ (F p.1 b) (F p.1 B) p.2) Rec :=
      hl.add (((continuous_snd.sub continuous_const).div_const Δ).continuousOn.mul (hr.sub hl))
    exact hF.sub blend
  have cX {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry Rec) :
      ContinuousOn (fun p : ℝ × ℝ => X F p.2) Rec :=
    (((aty hF cA).sub (aty hF ca)).div_const Δ).comp continuous_snd.continuousOn
      (fun _ hp => hp.2)
  have cE : ContinuousOn E.uncurry Rec := cfx.sub (cX cf)
  have cC : ContinuousOn C.uncurry Rec := cX (cT cf)
  have eSquare : ContinuousOn (fun p : ℝ × ℝ => (E p.1 p.2)^2) Rec := cE.pow 2
  have cSquare : ContinuousOn (fun p : ℝ × ℝ => (C p.1 p.2)^2) Rec := cC.pow 2
  have tSquare : ContinuousOn (fun p : ℝ × ℝ => (T fx p.1 p.2)^2) Rec := (cT cfx).pow 2
  have xxSquare : ContinuousOn (fun p : ℝ × ℝ => (fxx p.1 p.2)^2) Rec := cfxx.pow 2
  have xySquare : ContinuousOn (fun p : ℝ × ℝ => (fxy p.1 p.2)^2) Rec := cfxy.pow 2
  have td (x : ℝ) (hx : x ∈ Ioo a A) (y : ℝ) (hy : y ∈ Icc b B) :
      HasDerivAt (fun s => T f s y) (T fx x y) x := by
    let θ := (y-b)/Δ
    have h := (df x hx y hy).sub ((df x hx b cb).add
      (((df x hx B cB).sub (df x hx b cb)).const_mul θ))
    exact h
  have pure : tensorCellIntegral a A b B (fun x y => (E x y)^2) ≤
      Δ^2*tensorCellIntegral a A b B (fun x y => (fxx x y)^2) := by
    rw [← tensor_integral_const_mul]
    have weighted : ContinuousOn (fun p : ℝ × ℝ => Δ^2*(fxx p.1 p.2)^2) Rec :=
      continuousOn_const.mul xxSquare
    apply tensor_integral_mono_inner (F := fun x y => (E x y)^2)
      (G := fun x y => Δ^2*(fxx x y)^2) ha.le hb.le
      eSquare weighted
    intro y hy
    rw [intervalIntegral.integral_const_mul]
    simpa only [E, X, lenx] using q1_cell_deriv_L2 (fun x => f x y) (fun x => fx x y)
      (fun x => fxx x y) a A ha (atx cf hy) (atx cfx hy) (atx cfxx hy)
      (fun x hx => df x hx y hy) (fun x hx => dxx x hx y hy)
  have contraction : tensorCellIntegral a A b B (fun x y => (C x y)^2) ≤
      tensorCellIntegral a A b B (fun x y => (T fx x y)^2) := by
    apply tensor_integral_mono_inner (F := fun x y => (C x y)^2) (G := fun x y => (T fx x y)^2)
      ha.le hb.le cSquare tSquare
    intro y hy
    change (∫ _ in a..A, (X (T f) y)^2) ≤ _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    simpa only [X, lenx] using q1_cell_slope_contraction (fun x => T f x y)
      (fun x => T fx x y) a A ha (atx (cT cf) hy) (atx (cT cfx) hy) (fun x hx => td x hx y hy)
  have transposed_cont {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry Rec) :
      ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1) (Icc b B ×ˢ Icc a A) :=
    hF.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp => ⟨hp.2,hp.1⟩)
  have mixed : tensorCellIntegral a A b B (fun x y => (T fx x y)^2) ≤
      Δ^2*tensorCellIntegral a A b B (fun x y => (fxy x y)^2) := by
    rw [tensor_cell_integral_swap (F := fun x y => (T fx x y)^2) ha.le hb.le tSquare,
      tensor_cell_integral_swap (F := fun x y => (fxy x y)^2) ha.le hb.le xySquare,
      ← tensor_integral_const_mul]
    have weighted : ContinuousOn (fun p : ℝ × ℝ => Δ^2*(fxy p.2 p.1)^2)
        (Icc b B ×ˢ Icc a A) :=
      continuousOn_const.mul (transposed_cont (F := fun x y => (fxy x y)^2) xySquare)
    apply tensor_integral_mono_inner (F := fun y x => (T fx x y)^2)
      (G := fun y x => Δ^2*(fxy x y)^2) hb.le ha.le
      (transposed_cont (F := fun x y => (T fx x y)^2) tSquare)
      weighted
    intro x hx
    rw [intervalIntegral.integral_const_mul]
    simpa only [T, leny] using q1_cell_value_L2 (fx x) (fxy x) b B hb (aty cfx hx) (aty cfxy hx)
      (fun y hy => dxy x hx y hy)
  have split (x y : ℝ) :
      fx x y - deriv (fun t => q1Interpolate f a b Δ t y) x = E x y+C x y := by
    rw [(q1_dx f a b Δ x y).deriv]
    dsimp [q1Blend,E,C,X,T,A,B]
    ring
  simp_rw [split]
  have total := tensor_integral_add_square ha.le hb.le cE cC
  have result := add_le_add pure (contraction.trans mixed)
  exact total.trans (by linarith)

/-- The vertical derivative estimate follows by transposing the same
four-node interpolant on the same rectangle. -/
theorem q1_tensor_dy_squared_L2 (a b Δ : ℝ) (hΔ : 0 < Δ)
    (f fy fyy fyx : ℝ → ℝ → ℝ)
    (cf : ContinuousOn f.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (cfy : ContinuousOn fy.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (cfyy : ContinuousOn fyy.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (cfyx : ContinuousOn fyx.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ)))
    (df : ∀ x ∈ Icc a (a+Δ), ∀ y ∈ Ioo b (b+Δ), HasDerivAt (f x) (fy x y) y)
    (dyy : ∀ x ∈ Icc a (a+Δ), ∀ y ∈ Ioo b (b+Δ), HasDerivAt (fy x) (fyy x y) y)
    (dyx : ∀ x ∈ Ioo a (a+Δ), ∀ y ∈ Icc b (b+Δ), HasDerivAt (fun t => fy t y) (fyx x y) x) :
    tensorCellIntegral a (a+Δ) b (b+Δ) (fun x y =>
      (fy x y - deriv (fun t => q1Interpolate f a b Δ x t) y)^2) ≤
      2*Δ^2*(tensorCellIntegral a (a+Δ) b (b+Δ) (fun x y => (fyy x y)^2) +
        tensorCellIntegral a (a+Δ) b (b+Δ) (fun x y => (fyx x y)^2)) := by
  let flipXY (F : ℝ → ℝ → ℝ) (t s : ℝ) := F s t
  have swapCont {F : ℝ → ℝ → ℝ} (hF : ContinuousOn F.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))) :
      ContinuousOn (flipXY F).uncurry (Icc b (b+Δ) ×ˢ Icc a (a+Δ)) :=
    hF.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp => ⟨hp.2,hp.1⟩)
  have H := q1_tensor_dx_squared_L2 b a Δ hΔ (flipXY f) (flipXY fy) (flipXY fyy) (flipXY fyx)
    (swapCont cf) (swapCont cfy) (swapCont cfyy) (swapCont cfyx)
    (fun y hy x hx => df x hx y hy) (fun y hy x hx => dyy x hx y hy)
    (fun y hy x hx => dyx x hx y hy)
  have e (x y : ℝ) : q1Interpolate (flipXY f) b a Δ y x = q1Interpolate f a b Δ x y := by
    unfold q1Interpolate q1Blend flipXY
    ring
  simp_rw [e] at H
  dsimp only [flipXY] at H
  have swap {F : ℝ → ℝ → ℝ} (c : ContinuousOn F.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))) :
      tensorCellIntegral b (b+Δ) a (a+Δ) (fun y x => F x y) = tensorCellIntegral a (a+Δ) b (b+Δ) F :=
    (tensor_cell_integral_swap (show a ≤ a+Δ by linarith) (show b ≤ b+Δ by linarith) c).symm
  have cyy : ContinuousOn (fun p : ℝ × ℝ => (fyy p.1 p.2)^2) (Icc a (a+Δ) ×ˢ Icc b (b+Δ)) :=
    cfyy.pow 2
  have cyx : ContinuousOn (fun p : ℝ × ℝ => (fyx p.1 p.2)^2) (Icc a (a+Δ) ×ˢ Icc b (b+Δ)) :=
    cfyx.pow 2
  have derivative : ContinuousOn (fun p : ℝ × ℝ =>
      deriv (fun t => q1Interpolate f a b Δ p.1 t) p.2) (Icc a (a+Δ) ×ˢ Icc b (b+Δ)) := by
    have form (p : ℝ × ℝ) : deriv (fun t => q1Interpolate f a b Δ p.1 t) p.2 =
        q1Blend a Δ ((f a (b+Δ)-f a b)/Δ) ((f (a+Δ) (b+Δ)-f (a+Δ) b)/Δ) p.1 := by
      simp_rw [← e p.1]
      exact (q1_dx (flipXY f) b a Δ p.2 p.1).deriv
    simp_rw [form]
    exact (continuous_const.add
      (((continuous_fst.sub continuous_const).div_const Δ).mul continuous_const)).continuousOn
  have err : ContinuousOn (fun p : ℝ × ℝ =>
      (fy p.1 p.2 - deriv (fun t => q1Interpolate f a b Δ p.1 t) p.2)^2)
      (Icc a (a+Δ) ×ˢ Icc b (b+Δ)) := (cfy.sub derivative).pow 2
  rw [swap (F := fun x y => (fy x y - deriv (fun t => q1Interpolate f a b Δ x t) y)^2) err,
    swap (F := fun x y => (fyy x y)^2) cyy, swap (F := fun x y => (fyx x y)^2) cyx] at H
  exact H

/-- A cellwise jet records actual derivatives, allowing second derivatives
to be represented by their one-sided extensions on fitted cell boundaries. -/
structure FittedCellJet (f : ℝ → ℝ → ℝ) (a b Δ : ℝ) where
  dx : ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dxy : ℝ → ℝ → ℝ
  dyx : ℝ → ℝ → ℝ
  dyy : ℝ → ℝ → ℝ
  continuousValue : ContinuousOn f.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  continuousDx : ContinuousOn dx.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  continuousDy : ContinuousOn dy.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  continuousDxx : ContinuousOn dxx.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  continuousDxy : ContinuousOn dxy.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  continuousDyx : ContinuousOn dyx.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  continuousDyy : ContinuousOn dyy.uncurry (Icc a (a+Δ) ×ˢ Icc b (b+Δ))
  diffX : ∀ x ∈ Ioo a (a+Δ), ∀ y ∈ Icc b (b+Δ), HasDerivAt (fun t => f t y) (dx x y) x
  diffY : ∀ x ∈ Icc a (a+Δ), ∀ y ∈ Ioo b (b+Δ), HasDerivAt (f x) (dy x y) y
  diffXX : ∀ x ∈ Ioo a (a+Δ), ∀ y ∈ Icc b (b+Δ), HasDerivAt (fun t => dx t y) (dxx x y) x
  diffXY : ∀ x ∈ Icc a (a+Δ), ∀ y ∈ Ioo b (b+Δ), HasDerivAt (dx x) (dxy x y) y
  diffYX : ∀ x ∈ Ioo a (a+Δ), ∀ y ∈ Icc b (b+Δ), HasDerivAt (fun t => dy t y) (dyx x y) x
  diffYY : ∀ x ∈ Icc a (a+Δ), ∀ y ∈ Ioo b (b+Δ), HasDerivAt (dy x) (dyy x y) y

/-- The global broken gradient energy of the actual sampled interpolant is
controlled by the global broken Hessian energy on the enriched mesh. -/
theorem enriched_tensor_global_L2 (M : ℕ) (hM : 0 < M) (f : ℝ → ℝ → ℝ) :
    let Δ := (1 : ℝ)/M
    let left := fun c : Fin M × Fin M => c.1.val * Δ
    let bottom := fun c : Fin M × Fin M => c.2.val * Δ
    let nodal := fun i : Fin (M+1) × Fin (M+1) => f (i.1.val * Δ) (i.2.val * Δ)
    ∀ jets : ∀ c, FittedCellJet f (left c) (bottom c) Δ,
      let cellEnergy := fun c => tensorCellIntegral (left c) (left c+Δ) (bottom c) (bottom c+Δ)
      (∑ c, (cellEnergy c (fun x y =>
        ((jets c).dx x y - deriv (fun t => enrichedCellInterpolant nodal c t y) x)^2) +
        cellEnergy c (fun x y =>
          ((jets c).dy x y - deriv (fun t => enrichedCellInterpolant nodal c x t) y)^2))) ≤
        2*Δ^2 * ∑ c, (cellEnergy c (fun x y => ((jets c).dxx x y)^2) +
          cellEnergy c (fun x y => ((jets c).dxy x y)^2) +
          cellEnergy c (fun x y => ((jets c).dyx x y)^2) +
          cellEnergy c (fun x y => ((jets c).dyy x y)^2)) := by
  dsimp only
  intro jets
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro cell _
  simp_rw [enrichedCellInterpolant_sampling f cell]
  let j := jets cell
  have Δpos : 0 < (1 : ℝ)/M := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have horizontal := q1_tensor_dx_squared_L2 _ _ _ Δpos f j.dx j.dxx j.dxy j.continuousValue
    j.continuousDx j.continuousDxx j.continuousDxy j.diffX j.diffXX j.diffXY
  have vertical := q1_tensor_dy_squared_L2 _ _ _ Δpos f j.dy j.dyy j.dyx j.continuousValue
    j.continuousDy j.continuousDyy j.continuousDyx j.diffY j.diffYY j.diffYX
  have combined := add_le_add horizontal vertical
  dsimp only [j] at combined
  nlinarith only [combined]

private theorem affine_blend_mass_integral (a Δ : ℝ) (hΔ : 0 < Δ) (u v : Fin 2 → ℝ) :
    (∫ x in a..a+Δ, q1Blend a Δ (u 0) (u 1) x * q1Blend a Δ (v 0) (v 1) x) =
      Δ * affineMass u v := by
  let A := u 0 * v 0
  let B := u 0*(v 1 - v 0) + (u 1 - u 0)*v 0
  let C := (u 1 - u 0)*(v 1 - v 0)
  let prim := fun x : ℝ => A*(x-a) + B*((x-a)^2/(2*Δ)) + C*((x-a)^3/(3*Δ^2))
  have dprim (x : ℝ) :
      HasDerivAt prim (q1Blend a Δ (u 0) (u 1) x * q1Blend a Δ (v 0) (v 1) x) x := by
    have d := (hasDerivAt_id x).sub_const a
    have dA := d.const_mul A
    have dB := ((d.pow 2).div_const (2*Δ)).const_mul B
    have dC := ((d.pow 3).div_const (3*Δ^2)).const_mul C
    convert (dA.add dB).add dC using 1
    · rfl
    · simp only [q1Blend,A,B,C,id_eq]
      field_simp [hΔ.ne']
      ring
  have integrable : IntervalIntegrable (fun x => q1Blend a Δ (u 0) (u 1) x *
      q1Blend a Δ (v 0) (v 1) x) volume a (a+Δ) := by
    apply Continuous.intervalIntegrable
    unfold q1Blend
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dprim x) integrable]
  dsimp only [prim,A,B,C,affineMass]
  field_simp [hΔ.ne']
  ring

private theorem affine_scaled_blend (a Δ u v x : ℝ) (hΔ : 0 < Δ) :
    q1Blend a Δ (u/Δ) (v/Δ) x = q1Blend a Δ u v x / Δ := by
  unfold q1Blend
  field_simp [hΔ.ne']

private theorem enriched_dx (M : ℕ) (v : Fin (M+1) × Fin (M+1) → ℝ) (c : Fin M × Fin M)
    (x y : ℝ) :
    let Δ := (1 : ℝ)/M
    let d := horizontalSlope (cellNodes v c)
    deriv (fun t => enrichedCellInterpolant v c t y) x =
      q1Blend (c.2.val*Δ) Δ (d 0/Δ) (d 1/Δ) y := by
  dsimp only [enrichedCellInterpolant, horizontalSlope, q1Blend]
  let Δ := (1 : ℝ)/M
  let u := cellNodes v c
  have hx := ((hasDerivAt_id x).sub_const (c.1.val*Δ)).div_const Δ
  have h0 := (hx.mul_const (u (1,0)-u (0,0))).const_add (u (0,0))
  have h1 := (hx.mul_const (u (1,1)-u (0,1))).const_add (u (0,1))
  convert (h0.add ((h1.sub h0).const_mul ((y-c.2.val*Δ)/Δ))).deriv using 1
  · rfl
  · dsimp only [Δ,u,id_eq]
    ring

private theorem enriched_dy (M : ℕ) (v : Fin (M+1) × Fin (M+1) → ℝ) (c : Fin M × Fin M)
    (x y : ℝ) :
    let Δ := (1 : ℝ)/M
    let d := transverseSlope (cellNodes v c)
    deriv (fun t => enrichedCellInterpolant v c x t) y =
      q1Blend (c.1.val*Δ) Δ (d 0/Δ) (d 1/Δ) x := by
  dsimp only [enrichedCellInterpolant, transverseSlope, q1Blend]
  let Δ := (1 : ℝ)/M
  let u := cellNodes v c
  have h := ((hasDerivAt_id y).sub_const (c.2.val*Δ)).div_const Δ
  convert ((h.mul_const
    ((u (0,1) + (x-c.1.val*Δ)/Δ*(u (1,1)-u (0,1))) -
      (u (0,0) + (x-c.1.val*Δ)/Δ*(u (1,0)-u (0,0))))).const_add
      (u (0,0) + (x-c.1.val*Δ)/Δ*(u (1,0)-u (0,0)))).deriv using 1
  dsimp only [Δ,u,id_eq]
  ring

set_option maxHeartbeats 900000 in
/-- The fitted stiffness formula integrates the derivatives of the same
nodal polynomial used in the interpolation estimate. Each gradient
product and the cell area cancel the powers of the physical width. -/
theorem fitted_cell_derivative_energy (M : ℕ) (c : Fin M × Fin M)
    (u v : Fin (M+1) × Fin (M+1) → ℝ) (γ : ℝ) :
    let Δ := (1 : ℝ)/M
    let a := c.1.val*Δ
    let b := c.2.val*Δ
    tensorCellIntegral a (a+Δ) b (b+Δ)
      (fun x y => deriv (fun t => enrichedCellInterpolant u c t y) x *
        deriv (fun t => enrichedCellInterpolant v c t y) x) +
    γ * tensorCellIntegral a (a+Δ) b (b+Δ)
      (fun x y => deriv (fun t => enrichedCellInterpolant u c x t) y *
        deriv (fun t => enrichedCellInterpolant v c x t) y) =
      fittedCell γ (cellNodes u c) (cellNodes v c) := by
  dsimp only
  let Δ := (1 : ℝ)/M
  have hp : 0 < Δ := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt c.1.isLt))
  simp_rw [enriched_dx, enriched_dy]
  simp_rw [affine_scaled_blend _ ((1 : ℝ)/M) _ _ _ hp]
  let a := c.1.val*Δ
  let b := c.2.val*Δ
  have width (x : ℝ) : x+Δ-x = Δ := by ring
  have product (p q : ℝ) : p/Δ*(q/Δ) = (Δ^2)⁻¹*(p*q) := by
    field_simp [hp.ne']
  have collapse (d : ℝ) (p q : Fin 2 → ℝ) :
      (∫ x in d..d+Δ, (Δ^2)⁻¹ *
        (q1Blend d Δ (p 0) (p 1) x * q1Blend d Δ (q 0) (q 1) x)) =
        (Δ^2)⁻¹ * (Δ * affineMass p q) := by
    rw [intervalIntegral.integral_const_mul, affine_blend_mass_integral d Δ hp]
  have horizontal (p q : Fin 2 → ℝ) :
      tensorCellIntegral a (a+Δ) b (b+Δ) (fun _ y =>
        q1Blend b Δ (p 0) (p 1) y / Δ * (q1Blend b Δ (q 0) (q 1) y / Δ)) =
      affineMass p q := by
    simp only [product,tensorCellIntegral,intervalIntegral.integral_const,smul_eq_mul,width]
    rw [intervalIntegral.integral_const_mul,collapse]
    field_simp [hp.ne']
  have vertical (p q : Fin 2 → ℝ) :
      tensorCellIntegral a (a+Δ) b (b+Δ) (fun x _ =>
        q1Blend a Δ (p 0) (p 1) x / Δ * (q1Blend a Δ (q 0) (q 1) x / Δ)) =
      affineMass p q := by
    simp only [product,tensorCellIntegral,collapse,intervalIntegral.integral_const,smul_eq_mul,width]
    field_simp [hp.ne']
  change tensorCellIntegral a (a+Δ) b (b+Δ) _ +
    γ * tensorCellIntegral a (a+Δ) b (b+Δ) _ = _
  rw [horizontal,vertical,fittedCell]

/-- The assembled form is the sum of the physical derivative integrals
on the whole enriched mesh, with the coefficient of each cell. -/
theorem fitted_form_derivative_energy (M : ℕ) (γ : Fin M × Fin M → ℝ)
    (u v : Fin (M+1) × Fin (M+1) → ℝ) :
    let Δ := (1 : ℝ)/M
    let int := fun c : Fin M × Fin M =>
      let a := c.1.val*Δ
      let b := c.2.val*Δ
      tensorCellIntegral a (a+Δ) b (b+Δ)
    fittedForm γ u v = ∑ c, (int c
      (fun x y => deriv (fun t => enrichedCellInterpolant u c t y) x *
        deriv (fun t => enrichedCellInterpolant v c t y) x) +
      γ c * int c (fun x y => deriv (fun t => enrichedCellInterpolant u c x t) y *
        deriv (fun t => enrichedCellInterpolant v c x t) y)) := by
  dsimp only [fittedForm]
  exact Finset.sum_congr rfl fun c _ => (fitted_cell_derivative_energy M c u v (γ c)).symm

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
