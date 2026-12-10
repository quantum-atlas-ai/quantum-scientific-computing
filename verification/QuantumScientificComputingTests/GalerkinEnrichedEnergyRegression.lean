module

import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedEnergy
import Mathlib.Tactic.NormNum

/-! # Public consumers for the enriched-space energy and readout estimates -/

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.GalerkinQuantumGoalCertificates
open scoped BigOperators

/-- Independent type check of the Ritz and perturbed derivative estimates. -/
theorem enrichedEnergyContract {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (energy : ∀ x, a x x = ‖x‖ ^ 2) (symmetric : ∀ x y, a x y = a y x)
    (direction : ∀ x y, |b x y| ≤ 2 * ‖x‖ * ‖y‖)
    (x xh t th tR vx vt : E) (hx : xh ∈ V) (ht : th ∈ V) (htR : tR ∈ V)
    (hvx : vx ∈ V) (hvt : vt ∈ V)
    (rx : ∀ y ∈ V, a x y = a xh y) (rt : ∀ y ∈ V, a t y = a tR y)
    (delta : ∀ y ∈ V, a t y - a th y = -b (x - xh) y)
    (h η : ℝ) (hη : 0 ≤ η) (mesh : η ≤ h)
    (approxX : ‖x - vx‖ ≤ 510 * η) (approxT : ‖t - vt‖ ≤ 510 * η) :
    ‖x - xh‖ ≤ 600 * h ∧ ‖t - th‖ ≤ 1800 * h :=
  enriched_primal_tangent_energy V a b energy symmetric direction x xh t th tR vx vt
    hx ht htR hvx hvt rx rt delta h η hη mesh approxX approxT

/-- The endpoint tolerance still gives strict slack for both enriched remainders. -/
theorem enrichedBoundaryContract (h : ℝ) (hh : 0 < h) :
    360000 * h ^ 2 < ((2 : ℝ)^25 * h^2) / 8 ∧
    2880000 * h ^ 2 < ((2 : ℝ)^25 * h^2) / 8 :=
  enriched_strict_budget h _ (mul_pos (by norm_num) (pow_pos hh _)) le_rfl

/-- The public certificate consumes one readout distribution and the four
energy errors without taking either physical remainder as a premise. -/
theorem enrichedJointReadoutContract {Ω E : Type*} [Fintype Ω]
    [NormedAddCommGroup E] [Module ℝ E] (V : Submodule ℝ E)
    (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J p : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hzh : zh ∈ V) (hwh : wh ∈ V)
    (dual : ∀ v, a v z = J v) (primal : ∀ v ∈ V, a u v = a uh v)
    (tangent : ∀ v, a t v = p v - b u v)
    (tangentH : ∀ v ∈ V, a th v = p v - b uh v)
    (dualTangent : ∀ v, a v w = -b v z)
    (boundedA : ∀ x y, |a x y| ≤ ‖x‖ * ‖y‖)
    (boundedB : ∀ x y, |b x y| ≤ 2 * ‖x‖ * ‖y‖)
    (h ε δ jphys tphys loss : ℝ) (hh : 0 ≤ h) (hε : 0 < ε)
    (window : (2 : ℝ)^25 * h^2 ≤ ε) (quantization : 1024 * δ ≤ ε)
    (hu : ‖u - uh‖ ≤ 600 * h) (hz : ‖z - zh‖ ≤ 600 * h)
    (ht : ‖t - th‖ ≤ 1800 * h) (hw : ‖w - wh‖ ≤ 1800 * h)
    (Q0 : |jphys - J u| ≤ 12 * δ) (Q1 : |tphys - J t| ≤ 84 * δ)
    (goalCenter tangentCenter weight : Ω → ℝ)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (goalFailure : (∑ s, if |J uh - goalCenter s| ≤ ε / 2 then 0 else weight s) ≤ 1 / 12)
    (tangentFailure : (∑ s, if |J th - tangentCenter s| ≤ ε / 2 then 0 else weight s) ≤ 1 / 12)
    (implementation : loss ≤ 1 / 12) :
    3 / 4 ≤ (∑ s, if (goalCenter s - ε ≤ jphys ∧ jphys ≤ goalCenter s + ε) ∧
      (tangentCenter s - ε ≤ tphys ∧ tphys ≤ tangentCenter s + ε)
      then weight s else 0) - loss :=
  enriched_joint_mass V a b J p u uh z zh t th w wh hzh hwh dual primal tangent tangentH
    dualTangent boundedA boundedB h ε δ jphys tphys loss hh hε window quantization hu hz ht hw
    Q0 Q1 goalCenter tangentCenter weight nonneg total goalFailure tangentFailure implementation

#print axioms enrichedEnergyContract
#print axioms enrichedBoundaryContract
#print axioms enrichedJointReadoutContract
#print axioms calibrated_pair_load
#print axioms calibrated_pair_separation
