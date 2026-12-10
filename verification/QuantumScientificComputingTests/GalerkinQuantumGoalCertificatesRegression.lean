module

import QuantumScientificComputing.GalerkinQuantumGoalCertificates.DiscreteEnergy
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinCertificate
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.JointCertificate
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.NeumannJet
import Mathlib.Tactic.NormNum

/-! # Downstream checks of the Galerkin certificate components -/

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.GalerkinQuantumGoalCertificates
open scoped BigOperators

/-- The same discrete weak solution gives both error intervals in one successful readout. -/
theorem jointIntervalContract {E : Type*} [AddCommGroup E] [Module ℝ E]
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
    (centerTangent - ε ≤ physicalTangent ∧ physicalTangent ≤ centerTangent + ε) :=
  joint_intervals V a b J p u uh z zh t th w wh hzh hwh dual primal tangent tangentH
    dualTangent h ε δ physicalGoal physicalTangent centerGoal centerTangent hwin hδ
    B0 B1 B2 B3 Q0 Q1 R0 R1

/-- Two ideal failure budgets and their common implementation loss leave joint coverage. -/
theorem jointProbabilityContract (goal tangent failure loss success : ℝ)
    (hg : goal ≤ 1 / 12) (ht : tangent ≤ 1 / 12) (hunion : failure ≤ goal + tangent)
    (hloss : loss ≤ 1 / 12) (hsucc : 1 - failure - loss ≤ success) :
    3 / 4 ≤ success :=
  joint_probability goal tangent failure loss success hg ht hunion hloss hsucc

/-- Both physical endpoints are certified against the same distribution of estimator outputs. -/
theorem jointIntervalMassContract {Ω : Type*} [Fintype Ω] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J p : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hzh : zh ∈ V) (hwh : wh ∈ V)
    (dual : ∀ v, a v z = J v) (primal : ∀ v ∈ V, a u v = a uh v)
    (tangent : ∀ v, a t v = p v - b u v)
    (tangentH : ∀ v ∈ V, a th v = p v - b uh v)
    (dualTangent : ∀ v, a v w = -b v z)
    (h ε δ physicalGoal physicalTangent : ℝ)
    (centerGoal centerTangent weight : Ω → ℝ) (loss : ℝ)
    (hwin : (2 : ℝ)^25 * h^2 ≤ ε) (hδ : 1024 * δ ≤ ε)
    (B0 : |a (u - uh) (z - zh)| ≤ 360000 * h^2)
    (B1 : |b (u - uh) (z - zh)| ≤ 720000 * h^2)
    (B2 : |a (u - uh) (w - wh)| ≤ 1080000 * h^2)
    (B3 : |a (t - th) (z - zh)| ≤ 1080000 * h^2)
    (Q0 : |physicalGoal - J u| ≤ 12 * δ)
    (Q1 : |physicalTangent - J t| ≤ 84 * δ)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (goalFailure : (∑ s, if |J uh - centerGoal s| ≤ ε / 2 then 0 else weight s) ≤ 1 / 12)
    (tangentFailure : (∑ s, if |J th - centerTangent s| ≤ ε / 2 then 0 else weight s) ≤ 1 / 12)
    (implementation : loss ≤ 1 / 12) :
    3 / 4 ≤ (∑ s, if (centerGoal s - ε ≤ physicalGoal ∧ physicalGoal ≤ centerGoal s + ε) ∧
      (centerTangent s - ε ≤ physicalTangent ∧ physicalTangent ≤ centerTangent s + ε)
      then weight s else 0) - loss := by
  apply joint_readout_mass weight
    (fun s => |J uh - centerGoal s| ≤ ε / 2) (fun s => |J th - centerTangent s| ≤ ε / 2)
    _ nonneg total _ goalFailure tangentFailure loss implementation
  intro s goodGoal goodTangent
  exact jointIntervalContract V a b J p u uh z zh t th w wh hzh hwh dual primal tangent
    tangentH dualTangent h ε δ physicalGoal physicalTangent (centerGoal s) (centerTangent s)
    hwin hδ B0 B1 B2 B3 Q0 Q1 goodGoal goodTangent

example {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] ℝ)
    (u uh z zh : E) (hz : zh ∈ V) (hJ : ∀ v, a v z = J v)
    (hG : ∀ v ∈ V, a u v = a uh v) :
    J u - J uh = a (u - uh) (z - zh) :=
  goal_gap V a J u uh z zh hz hJ hG

example {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a aDir : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J fDir : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hz : zh ∈ V) (hw : wh ∈ V)
    (hJ : ∀ v, a v z = J v) (hG : ∀ v ∈ V, a u v = a uh v)
    (ht : ∀ v, a t v = fDir v - aDir u v)
    (hth : ∀ v ∈ V, a th v = fDir v - aDir uh v)
    (hwDir : ∀ v, a v w = -aDir v z) :
    J t - J th =
      aDir (u - uh) (z - zh) + a (u - uh) (w - wh) + a (t - th) (z - zh) :=
  tangent_gap V a aDir J fDir u uh z zh t th w wh hz hw hJ hG ht hth hwDir

-- The update operator and load may be elements of a noncommutative ring.
example {R : Type*} [Ring R] (P F : R) (K : ℕ) :
    (1 - P) * ((∑ k ∈ Finset.range K, P ^ k) * F) = F - P ^ K * F :=
  neumann_residual_applied P F K

example (q B : ℝ) (x y : ℕ → ℝ) (hq : 0 ≤ q)
    (hx : x 0 ≤ B) (hy : y 0 ≤ B)
    (stepX : ∀ k, x (k + 1) ≤ q * x k)
    (stepY : ∀ k, y (k + 1) ≤ q * y k + q * x k) (k : ℕ) :
    x k ≤ B * q ^ k ∧ y k ≤ ((k : ℝ) + 1) * (B * q ^ k) :=
  jet_level_envelope q B x y hq hx hy stepX stepY k

-- Unequal slopes in the two cells still give the full signed pair integral.
example (h : ℝ) (hh : 0 < h) :
    h * (1 + 2) / 2 - h * (2 + 5) / 2 =
      -(h ^ 2 / 2) * ((2 - 1) / h + (5 - 2) / h) := by
  simpa using pair_integral_identity h 1 1 2 5 hh

-- At the minimum transverse mass and zero transverse derivative the bound is tight.
example : (1 : ℝ) ^ 2 / (1 ^ 2 * (1 / 3) + 1 * 1 * 0 ^ 2) ≤ 3 :=
  horizontal_pair_energy_bound 1 (1 / 3) 1 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example :
    let moment (k : ℕ) (lo hi : ℝ) := (hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1)
    let eta k := moment k 0 (1 / 4) - moment k (1 / 4) (1 / 2) -
      moment k (1 / 2) (3 / 4) + moment k (3 / 4) 1
    eta 0 = 0 ∧ eta 1 = 0 ∧ eta 2 = 1 / 16 :=
  hidden_quarter_moments
