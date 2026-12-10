module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinCertificate
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Existence for the four weak equations and joint interval budgets for the same Galerkin system.
The concrete Sobolev and circuit estimates enter through the stated approximation bounds.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace BigOperators

/-- Existence through the coercive inverse for a physical load in the strong dual. -/
theorem weak_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : E →L[ℝ] E →L[ℝ] ℝ) (ha : IsCoercive a)
    (f : E →L[ℝ] ℝ) : ∃ u : E, ∀ v, a u v = f v := by
  refine ⟨ha.continuousLinearEquivOfBilin.symm ((toDual ℝ E).symm f), ?_⟩
  intro v
  rw [← ha.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact toDual_symm_apply

/-- The primal, adjoint and both derivative loads are solved by the same symmetric coercive inverse. -/
theorem four_weak_solutions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a b : E →L[ℝ] E →L[ℝ] ℝ) (ha : IsCoercive a)
    (asymm : ∀ x y, a x y = a y x) (bsymm : ∀ x y, b x y = b y x)
    (f j p : E →L[ℝ] ℝ) :
    ∃ u z t w : E, ∀ v, a u v = f v ∧ a v z = j v ∧
      a t v = p v - b u v ∧ a v w = -b v z := by
  obtain ⟨u, hu⟩ := weak_exists a ha f
  obtain ⟨z, hz⟩ := weak_exists a ha j
  obtain ⟨t, ht⟩ := weak_exists a ha (p - b u)
  obtain ⟨w, hw⟩ := weak_exists a ha (-b z)
  refine ⟨u, z, t, w, fun v => ⟨hu v, ?_, ht v, ?_⟩⟩
  · rw [asymm, hz]
  · rw [asymm, hw, neg_apply, bsymm]

/-- Both output intervals cover the unquantized physical targets on one good readout event. -/
theorem joint_intervals {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J p : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hzh : zh ∈ V) (hwh : wh ∈ V)
    (dual : ∀ v, a v z = J v) (primal : ∀ v ∈ V, a u v = a uh v)
    (tangent : ∀ v, a t v = p v - b u v)
    (tangentH : ∀ v ∈ V, a th v = p v - b uh v)
    (dualTangent : ∀ v, a v w = -b v z)
    (h ε δ physicalGoal physicalTangent centerGoal centerTangent : ℝ)
    (hwin : (2 : ℝ)^25 * h^2 ≤ ε) (hδ : 1024 * δ ≤ ε)
    (B0 : |a (u - uh) (z - zh)| ≤ 360000 * h^2)
    (B1 : |b (u - uh) (z - zh)| ≤ 720000 * h^2)
    (B2 : |a (u - uh) (w - wh)| ≤ 1080000 * h^2)
    (B3 : |a (t - th) (z - zh)| ≤ 1080000 * h^2)
    (Q0 : |physicalGoal - J u| ≤ 12 * δ)
    (Q1 : |physicalTangent - J t| ≤ 84 * δ)
    (R0 : |J uh - centerGoal| ≤ ε / 2)
    (R1 : |J th - centerTangent| ≤ ε / 2) :
    (centerGoal - ε ≤ physicalGoal ∧ physicalGoal ≤ centerGoal + ε) ∧
    (centerTangent - ε ≤ physicalTangent ∧ physicalTangent ≤ centerTangent + ε) := by
  have G := goal_gap V a J u uh z zh hzh dual primal
  have T := tangent_gap V a b J p u uh z zh t th w wh hzh hwh
    dual primal tangent tangentH dualTangent
  norm_num at hwin
  rw [← G] at B0
  have Bt : |J t - J th| ≤ 2880000 * h^2 := by
    rw [T]
    have k1 := abs_le.mp B1
    have k2 := abs_le.mp B2
    have k3 := abs_le.mp B3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have e0 := abs_le.mp B0
  have e1 := abs_le.mp Bt
  have q0 := abs_le.mp Q0
  have q1 := abs_le.mp Q1
  have r0 := abs_le.mp R0
  have r1 := abs_le.mp R1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Summing two marginal failure budgets and one implementation loss leaves joint coverage. -/
theorem joint_probability (failureGoal failureTangent failureBoth implementation success : ℝ)
    (hg : failureGoal ≤ 1/12) (ht : failureTangent ≤ 1/12)
    (hu : failureBoth ≤ failureGoal + failureTangent)
    (hi : implementation ≤ 1/12) (hs : 1 - failureBoth - implementation ≤ success) :
    3/4 ≤ success := by linarith

/-- The finite weighted band tails fit inside the bound for the transverse multiplier. -/
theorem band_budget (n : ℕ) :
    (5 : ℝ) + 12 * (∑ k ∈ Finset.range n, (31/32 : ℝ)^k) < 512 := by
  have h : (∑ k ∈ Finset.range n, (31/32 : ℝ)^k) = 32*(1-(31/32 : ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 31/32) n]

/-- Both physical intervals are covered on the same finite readout distribution if
each successful pair of discrete estimates covers the physical pair. -/
theorem joint_readout_mass {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (goalOK tangentOK coversBoth : Ω → Prop)
    [DecidablePred goalOK] [DecidablePred tangentOK] [DecidablePred coversBoth]
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (physicalCover : ∀ s, goalOK s → tangentOK s → coversBoth s)
    (goalFailure : (∑ s, if goalOK s then 0 else weight s) ≤ 1 / 12)
    (tangentFailure : (∑ s, if tangentOK s then 0 else weight s) ≤ 1 / 12)
    (loss : ℝ) (implementation : loss ≤ 1 / 12) :
    3 / 4 ≤ (∑ s, if coversBoth s then weight s else 0) - loss := by
  have pointwise (s : Ω) : weight s ≤ (if coversBoth s then weight s else 0) +
      (if goalOK s then 0 else weight s) + (if tangentOK s then 0 else weight s) := by
    by_cases hg : goalOK s <;> by_cases ht : tangentOK s
    · simp [hg, ht, physicalCover s hg ht]
    · rw [ite_eq_left hg, ite_eq_right ht]
      split <;> linarith [nonneg s]
    · rw [ite_eq_right hg, ite_eq_left ht]
      split <;> linarith [nonneg s]
    · rw [ite_eq_right hg, ite_eq_right ht]
      split <;> linarith [nonneg s]
  have mass := Finset.sum_le_sum (s := Finset.univ) (fun s _ => pointwise s)
  rw [total, Finset.sum_add_distrib, Finset.sum_add_distrib] at mass
  linarith

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
