module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.JointCertificate
public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy estimates on the enriched Galerkin space


The norm here is the energy norm of the base form. Approximation witnesses in
the enriched space supply the geometric input to the Ritz argument.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- A Ritz point is at least as close as any enriched-space approximation in the energy norm. -/
theorem ritz_energy_le (V : Submodule ℝ E) (a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (energy : ∀ x, a x x = ‖x‖ ^ 2) (symmetric : ∀ x y, a x y = a y x)
    (x xR v : E) (hxR : xR ∈ V) (hv : v ∈ V)
    (ritz : ∀ y ∈ V, a x y = a xR y) :
    ‖x - xR‖ ≤ ‖x - v‖ := by
  have horth : a (x - xR) (xR - v) = 0 := by
    have hd := ritz (xR - v) (V.sub_mem hxR hv)
    simp only [map_sub, LinearMap.sub_apply] at hd ⊢
    linarith
  have hreverse : a (xR - v) (x - xR) = 0 := by
    rw [symmetric, horth]
  have hsplit : x - v = (x - xR) + (xR - v) := by abel
  have hpyth : ‖x - v‖ ^ 2 = ‖x - xR‖ ^ 2 + ‖xR - v‖ ^ 2 := by
    calc
      ‖x - v‖ ^ 2 = a (x - v) (x - v) := (energy _).symm
      _ = ‖x - xR‖ ^ 2 + ‖xR - v‖ ^ 2 := by
        rw [hsplit]
        simp only [map_add, LinearMap.add_apply, energy, horth, hreverse,
          add_zero, zero_add]
  nlinarith [norm_nonneg (x - v), norm_nonneg (x - xR), sq_nonneg ‖xR - v‖]

/-- The derivative Galerkin point moves from the exact-load Ritz point by at most
twice the energy error of the primal point. -/
theorem tangent_ritz_shift (V : Submodule ℝ E) (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (energy : ∀ x, a x x = ‖x‖ ^ 2)
    (direction : ∀ x y, |b x y| ≤ 2 * ‖x‖ * ‖y‖)
    (x xh tR th : E) (htR : tR ∈ V) (hth : th ∈ V)
    (delta : ∀ y ∈ V, a tR y - a th y = -b (x - xh) y) :
    ‖tR - th‖ ≤ 2 * ‖x - xh‖ := by
  let e := tR - th
  have he : e ∈ V := V.sub_mem htR hth
  have hs : ‖e‖ ^ 2 = -b (x - xh) e := by
    calc
      ‖e‖ ^ 2 = a e e := (energy _).symm
      _ = a tR e - a th e := by
        simp only [e, map_sub, LinearMap.sub_apply]
        ring
      _ = _ := delta e he
  have he0 := norm_nonneg e
  rcases he0.eq_or_lt with hz | hp
  · change ‖e‖ ≤ _
    rw [← hz]
    positivity
  · have hmul : ‖e‖ * ‖e‖ ≤ (2 * ‖x - xh‖) * ‖e‖ := by
      rw [← pow_two, hs]
      exact (neg_le_abs _).trans (direction _ _)
    exact (mul_le_mul_iff_of_pos_right hp).mp hmul

/-- The truncation and interpolation errors transfer to the physical primal and
derivative solves through Ritz orthogonality and the shifted derivative load. -/
theorem enriched_primal_tangent_energy (V : Submodule ℝ E)
    (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (energy : ∀ x, a x x = ‖x‖ ^ 2) (symmetric : ∀ x y, a x y = a y x)
    (direction : ∀ x y, |b x y| ≤ 2 * ‖x‖ * ‖y‖)
    (x xh t th tR vx vt : E) (hx : xh ∈ V) (ht : th ∈ V) (htR : tR ∈ V)
    (hvx : vx ∈ V) (hvt : vt ∈ V)
    (rx : ∀ y ∈ V, a x y = a xh y) (rt : ∀ y ∈ V, a t y = a tR y)
    (delta : ∀ y ∈ V, a t y - a th y = -b (x - xh) y)
    (h η : ℝ) (hη : 0 ≤ η) (mesh : η ≤ h)
    (approxX : ‖x - vx‖ ≤ 510 * η) (approxT : ‖t - vt‖ ≤ 510 * η) :
    ‖x - xh‖ ≤ 600 * h ∧ ‖t - th‖ ≤ 1800 * h := by
  have hX := ritz_energy_le V a energy symmetric x xh vx hx hvx rx
  have hT := ritz_energy_le V a energy symmetric t tR vt htR hvt rt
  have shift := tangent_ritz_shift V a b energy direction x xh tR th htR ht
    (fun y hy => by rw [← rt y hy]; exact delta y hy)
  have sum : ‖t - th‖ ≤ ‖t - tR‖ + ‖tR - th‖ := by
    rw [show t - th = (t - tR) + (tR - th) by abel]
    exact norm_add_le _ _
  exact ⟨by linarith, by linarith⟩

/-- Bounds on the four energy errors give a dual-weighted product and three
directional products, all on the same enriched solution. -/
theorem enriched_goal_remainders (V : Submodule ℝ E)
    (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J p : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hzh : zh ∈ V) (hwh : wh ∈ V)
    (dual : ∀ v, a v z = J v) (primal : ∀ v ∈ V, a u v = a uh v)
    (tangent : ∀ v, a t v = p v - b u v)
    (tangentH : ∀ v ∈ V, a th v = p v - b uh v)
    (dualTangent : ∀ v, a v w = -b v z)
    (base : ∀ x y, |a x y| ≤ ‖x‖ * ‖y‖)
    (direction : ∀ x y, |b x y| ≤ 2 * ‖x‖ * ‖y‖)
    (h : ℝ) (hh : 0 ≤ h)
    (hu : ‖u - uh‖ ≤ 600 * h) (hz : ‖z - zh‖ ≤ 600 * h)
    (ht : ‖t - th‖ ≤ 1800 * h) (hw : ‖w - wh‖ ≤ 1800 * h) :
    |J u - J uh| ≤ 360000 * h ^ 2 ∧ |J t - J th| ≤ 2880000 * h ^ 2 := by
  have P {x y : E} {A B : ℝ} (hA : 0 ≤ A) (hx : ‖x‖ ≤ A * h)
      (hy : ‖y‖ ≤ B * h) : ‖x‖ * ‖y‖ ≤ A * B * h ^ 2 := by
    calc
      _ ≤ A * h * (B * h) := mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hA hh)
      _ = _ := by ring
  have h0 := (base (u - uh) (z - zh)).trans (P (by norm_num) hu hz)
  have h1 := (direction (u - uh) (z - zh)).trans (show _ ≤ 720000 * h ^ 2 by
    nlinarith [P (by norm_num) hu hz])
  have h2 := (base (u - uh) (w - wh)).trans (P (by norm_num) hu hw)
  have h3 := (base (t - th) (z - zh)).trans (P (by norm_num) ht hz)
  rw [goal_gap V a J u uh z zh hzh dual primal,
    tangent_gap V a b J p u uh z zh t th w wh hzh hwh dual primal tangent tangentH dualTangent]
  have L := abs_le.mp h1
  have M := abs_le.mp h2
  have N := abs_le.mp h3
  exact ⟨by norm_num at h0 ⊢; exact h0, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- The two enriched remainders each fit strictly inside one eighth of a
positive tolerance in the prescribed scale window. -/
theorem enriched_strict_budget (h ε : ℝ) (hε : 0 < ε)
    (window : (2 : ℝ) ^ 25 * h ^ 2 ≤ ε) :
    360000 * h ^ 2 < ε / 8 ∧ 2880000 * h ^ 2 < ε / 8 := by
  norm_num at window
  constructor <;> nlinarith [sq_nonneg h]

/-- A single finite readout law covers both physical outputs after charging
its two marginal errors, implementation loss, quantization, and enriched bias. -/
theorem enriched_joint_mass {Ω : Type*} [Fintype Ω] (V : Submodule ℝ E)
    (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J p : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hzh : zh ∈ V) (hwh : wh ∈ V)
    (dual : ∀ v, a v z = J v) (primal : ∀ v ∈ V, a u v = a uh v)
    (tangent : ∀ v, a t v = p v - b u v)
    (tangentH : ∀ v ∈ V, a th v = p v - b uh v)
    (dualTangent : ∀ v, a v w = -b v z)
    (base : ∀ x y, |a x y| ≤ ‖x‖ * ‖y‖)
    (direction : ∀ x y, |b x y| ≤ 2 * ‖x‖ * ‖y‖)
    (h ε δ physicalGoal physicalTangent loss : ℝ) (hh : 0 ≤ h) (hε : 0 < ε)
    (window : (2 : ℝ)^25 * h^2 ≤ ε) (quantization : 1024 * δ ≤ ε)
    (hu : ‖u - uh‖ ≤ 600 * h) (hz : ‖z - zh‖ ≤ 600 * h)
    (ht : ‖t - th‖ ≤ 1800 * h) (hw : ‖w - wh‖ ≤ 1800 * h)
    (Q0 : |physicalGoal - J u| ≤ 12 * δ)
    (Q1 : |physicalTangent - J t| ≤ 84 * δ)
    (goalCenter tangentCenter weight : Ω → ℝ)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (goalFailure : (∑ s, if |J uh - goalCenter s| ≤ ε / 2 then 0 else weight s) ≤ 1 / 12)
    (tangentFailure : (∑ s, if |J th - tangentCenter s| ≤ ε / 2 then 0 else weight s) ≤ 1 / 12)
    (implementation : loss ≤ 1 / 12) :
    3 / 4 ≤ (∑ s, if (goalCenter s - ε ≤ physicalGoal ∧ physicalGoal ≤ goalCenter s + ε) ∧
      (tangentCenter s - ε ≤ physicalTangent ∧ physicalTangent ≤ tangentCenter s + ε)
      then weight s else 0) - loss := by
  obtain ⟨goalBound, tangentBound⟩ := enriched_goal_remainders V a b J p u uh z zh t th w wh
    hzh hwh dual primal tangent tangentH dualTangent base direction h hh hu hz ht hw
  obtain ⟨goalBudget, tangentBudget⟩ := enriched_strict_budget h ε hε window
  apply joint_readout_mass weight (fun s => |J uh - goalCenter s| ≤ ε / 2)
    (fun s => |J th - tangentCenter s| ≤ ε / 2) _
    nonneg total _ goalFailure tangentFailure loss implementation
  intro s goalOK tangentOK
  have e0 := abs_le.mp goalBound
  have e1 := abs_le.mp tangentBound
  have q0 := abs_le.mp Q0
  have q1 := abs_le.mp Q1
  have r0 := abs_le.mp goalOK
  have r1 := abs_le.mp tangentOK
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The continuous load on each pair encodes one bit with a public amplitude
at most one half and the same net contribution on every marked pair. -/
theorem calibrated_pair_load (h w : ℝ) (hh : 0 < h) (hw : h ^ 2 / 64 ≤ w)
    (marked : Bool) :
    let x := if marked then (h ^ 2 / 128) / w else 0
    (0 ≤ x ∧ x ≤ 1 / 2) ∧ w * x = if marked then h ^ 2 / 128 else 0 := by
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  cases marked
  · norm_num
  · change (0 ≤ h ^ 2 / 128 / w ∧ h ^ 2 / 128 / w ≤ 1 / 2) ∧
      w * (h ^ 2 / 128 / w) = h ^ 2 / 128
    refine ⟨⟨by positivity, (div_le_iff₀ hwpos).mpr (by linarith)⟩, ?_⟩
    field_simp

/-- The two calibrated Hamming layers still have disjoint tolerance intervals
when each layer's target is perturbed by its own quantization error. -/
theorem calibrated_pair_separation (h ε physicalLow physicalHigh : ℝ)
    (H D : ℕ) (hh : 0 < h) (hε : 0 < ε) (gap : 512 * ε / h ^ 2 ≤ D)
    (qLow : |physicalLow - (H : ℝ) * (h ^ 2 / 128)| ≤ ε / 8)
    (qHigh : |physicalHigh - ((H : ℝ) + D) * (h ^ 2 / 128)| ≤ ε / 8) :
    physicalLow + ε < physicalHigh - ε := by
  have hgap := (div_le_iff₀ (show 0 < h ^ 2 by positivity)).mp gap
  have q₀ := (abs_le.mp qLow).2
  have q₁ := (abs_le.mp qHigh).1
  nlinarith

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
