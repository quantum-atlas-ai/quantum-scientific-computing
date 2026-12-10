module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation of the physical primal and directional equations


The common reference norm measures coefficient and load perturbations.
The directional solve uses the perturbed primal solution in its own load.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Testing a coercive weak equation on its solution bounds the reference norm
by three times the dual norm of the load. -/
theorem reference_coercive_bound (a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (coercive : ∀ v, ‖v‖^2 / 3 ≤ a v v)
    (u : E) (L : ℝ) (hL : 0 ≤ L) (residual : a u u ≤ L * ‖u‖) :
    ‖u‖ ≤ 3 * L := by
  rcases (norm_nonneg u).eq_or_lt with hu | hu
  · linarith
  · apply (mul_le_mul_iff_of_pos_right hu).mp
    nlinarith only [coercive u, residual]

/-- Perturbing both bilinear forms and both loads by δ controls the primal
error by 12δ and the full coupled directional error by 84δ. -/
theorem quantized_weak_solution_error
    (a aQ b bQ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f p fQ pQ : E →ₗ[ℝ] ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (coerce : ∀ v, ‖v‖^2 / 3 ≤ a v v)
    (coerceQ : ∀ v, ‖v‖^2 / 3 ≤ aQ v v)
    (bBound : ∀ x y, |b x y| ≤ ‖x‖ * ‖y‖)
    (bQBound : ∀ x y, |bQ x y| ≤ ‖x‖ * ‖y‖)
    (aChange : ∀ x y, |aQ x y - a x y| ≤ δ * ‖x‖ * ‖y‖)
    (bChange : ∀ x y, |bQ x y - b x y| ≤ δ * ‖x‖ * ‖y‖)
    (fSize : ∀ v, |fQ v| ≤ ‖v‖) (pSize : ∀ v, |pQ v| ≤ ‖v‖)
    (fChange : ∀ v, |f v - fQ v| ≤ δ * ‖v‖)
    (pChange : ∀ v, |p v - pQ v| ≤ δ * ‖v‖)
    (u uQ t tQ : E)
    (uEq : ∀ v, a u v = f v) (uEqQ : ∀ v, aQ uQ v = fQ v)
    (tEq : ∀ v, a t v = p v - b u v) (tEqQ : ∀ v, aQ tQ v = pQ v - bQ uQ v) :
    ‖u-uQ‖ ≤ 12*δ ∧ ‖t-tQ‖ ≤ 84*δ := by
  have uQSize : ‖uQ‖ ≤ 3 := by
    have e : aQ uQ uQ ≤ 1 * ‖uQ‖ := by
      rw [uEqQ, one_mul]
      exact (le_abs_self _).trans (fSize uQ)
    simpa only [mul_one] using reference_coercive_bound aQ coerceQ uQ 1 (by norm_num) e
  have tQSize : ‖tQ‖ ≤ 12 := by
    have e : aQ tQ tQ ≤ 4 * ‖tQ‖ := by
      rw [tEqQ]
      have h₁ := (abs_le.mp (pSize tQ)).2
      have h₂ := (abs_le.mp (bQBound uQ tQ)).1
      have h₃ := mul_le_mul_of_nonneg_right uQSize (norm_nonneg tQ)
      linarith
    simpa only [show (3 : ℝ) * 4 = 12 by norm_num] using
      reference_coercive_bound aQ coerceQ tQ 4 (by norm_num) e
  have scale {x : E} {L : ℝ} (bound : ‖x‖ ≤ L) (y : E) :
      δ * ‖x‖ * ‖y‖ ≤ δ * L * ‖y‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound hδ) (norm_nonneg y)
  have uError : ‖u-uQ‖ ≤ 12*δ := by
    let v := u-uQ
    have est : a v v ≤ (4*δ) * ‖v‖ := by
      have id : a v v = f v - fQ v + (aQ uQ v - a uQ v) := by
        change a (u-uQ) v = _
        simp only [map_sub, LinearMap.sub_apply, uEq, uEqQ]
        ring
      rw [id]
      have ha := (abs_le.mp (aChange uQ v)).2.trans (scale uQSize v)
      have hf := (abs_le.mp (fChange v)).2
      linarith
    have h := reference_coercive_bound a coerce v (4*δ) (by positivity) est
    change ‖v‖ ≤ _
    linarith
  refine ⟨uError, ?_⟩
  let v := t-tQ
  have est : a v v ≤ (28*δ) * ‖v‖ := by
    have id : a v v = p v - pQ v + (aQ tQ v - a tQ v) +
        (bQ uQ v - b uQ v) - b (u-uQ) v := by
      change a (t-tQ) v = _
      simp only [map_sub, LinearMap.sub_apply, tEq, tEqQ]
      ring
    rw [id]
    have hp := (abs_le.mp (pChange v)).2
    have ha := (abs_le.mp (aChange tQ v)).2.trans (scale tQSize v)
    have hb := (abs_le.mp (bChange uQ v)).2.trans (scale uQSize v)
    have hu : -(b (u-uQ) v) ≤ (12*δ) * ‖v‖ := by
      have h := (neg_le_abs _).trans (bBound (u-uQ) v)
      exact h.trans (mul_le_mul_of_nonneg_right uError (norm_nonneg v))
    linarith
  have h := reference_coercive_bound a coerce v (28*δ) (by positivity) est
  change ‖v‖ ≤ _
  linarith

/-- A fixed unit-norm observation transfers the weak-solution perturbation
bounds directly to the goal and directional output budgets. -/
theorem weak_quantization_readout (J : E →ₗ[ℝ] ℝ)
    (observe : ∀ v, |J v| ≤ ‖v‖) (u uQ t tQ : E) (δ : ℝ)
    (primal : ‖u-uQ‖ ≤ 12*δ) (tangent : ‖t-tQ‖ ≤ 84*δ) :
    |J u - J uQ| ≤ 12*δ ∧ |J t - J tQ| ≤ 84*δ := by
  exact ⟨by rw [← map_sub]; exact (observe _).trans primal,
    by rw [← map_sub]; exact (observe _).trans tangent⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
