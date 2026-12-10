module

import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedInterpolation
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PaidJointReadout
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PairQuantumLower
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PairRandomizedLower
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.WeakQuantization
import Mathlib.Tactic.NormNum

/-! # Fitted Galerkin assembly and paid readout consumers -/

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.GalerkinQuantumGoalCertificates
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open scoped BigOperators

/-- The concrete material refinement keeps the whole fit inside one raw block. -/
theorem fitted_address_contract (i : Fin 24) (j : Fin 32) :
    materialAddress 24 32 (by decide) ⟨32*i.val + j.val, by omega⟩ = i := by
  simpa only [Nat.mul_comm 32] using materialAddress_block 24 32 (by decide) i j

/-- The cell interpolation check uses the two actual derivative errors. -/
theorem fitted_cell_contract :
    affineMass (fun i => if i = 0 then (-1 : ℝ) else 1)
      (fun i => if i = 0 then (-1 : ℝ) else 1) = 1/3 := by
  have h := quadratic_edge_interpolation 1 3 1 2 (by norm_num)
  dsimp only at h
  norm_num at h
  exact h

/-- The counter law and exact number of raw accesses belong to the same
word with a public marked-answer event, for every addressed Boolean array. -/
theorem fitted_paid_contract (k : ℕ) (hk : 0 < k) (x : Fin (k*k) → Bool)
    (h ε physical : ℝ) (hh : 0 < h)
    (budget : ((k*k : ℕ) : ℝ) * (h^2/128) / (2*(k : ℝ)) ≤ ε/2)
    (rounding : |physical -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8) :
    let seed : Fin (k*k) × Bool := (⟨0, Nat.mul_pos hk hk⟩, false)
    let S := markedPairAnswer (k*k)
    let w := TokenPreservingAmplitudeEstimation.instructions (16*k) (pairPreparation (k*k)) seed S
    let result := TokenPreservingAmplitudeEstimation.output (16*k) (by omega) (BitOracleOn x)
      (pairPreparation (k*k)) seed S
    let center := fun z : Fin (16*k) => ((k*k : ℕ) : ℝ) * (h^2/128) * aeEstimate (16*k) z
    adjointQueryCount w = 32*k - 1 ∧
      8 / Real.pi^2 ≤ MeasureProb result
        (Finset.univ.filter fun z => center z.1 - ε ≤ physical ∧ physical ≤ center z.1 + ε) :=
  paid_calibrated_pair_interval k hk x h ε physical hh budget rounding

/-- An adaptive classical tree with one unseen bit cannot certify both
of two calibrated layers, even with unrestricted classical postprocessing. -/
theorem fitted_tree_contract (tree : BoolQueryTree (Fin 8) ℝ) (x : Fin 8 → Bool)
    (hx : (Finset.univ.filter fun i => x i = true).card = 2)
    (physical : (Fin 8 → Bool) → ℝ)
    (rnd : ∀ y, |physical y -
      ((Finset.univ.filter fun i => y i = true).card : ℝ) * (1/128)| ≤ (1/512)/8)
    (correct : ∀ y, let w := (Finset.univ.filter fun i => y i = true).card
      w = 2 ∨ w = 3 → |(BoolQueryTree.Run y tree).1 - physical y| ≤ 1/512) :
    6 ≤ (BoolQueryTree.Run x tree).2 := by
  have h := pair_deterministic_lower (H := 2) (D := 1) tree x hx 1 (1/512)
    (by norm_num) (by norm_num) (by norm_num) physical (by simpa using rnd) correct
  omega

/-- The continuous load and coefficient deviations imply the two observation
budgets used by the joint interval theorem. -/
theorem fitted_quantization_contract
    {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (a aQ b bQ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f p fQ pQ J : E →ₗ[ℝ] ℝ)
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
    (obs : ∀ v, |J v| ≤ ‖v‖)
    (u uQ t tQ : E)
    (uEq : ∀ v, a u v = f v) (uEqQ : ∀ v, aQ uQ v = fQ v)
    (tEq : ∀ v, a t v = p v - b u v) (tEqQ : ∀ v, aQ tQ v = pQ v - bQ uQ v) :
    |J u - J uQ| ≤ 12*δ ∧ |J t - J tQ| ≤ 84*δ := by
  obtain ⟨h₀, h₁⟩ := quantized_weak_solution_error a aQ b bQ f p fQ pQ δ hδ coerce coerceQ
    bBound bQBound aChange bChange fSize pSize fChange pChange u uQ t tQ uEq uEqQ tEq tEqQ
  exact weak_quantization_readout J obs u uQ t tQ δ h₀ h₁

/-- On the square-root scale, the same public schedule outputs both
calibrated intervals and derives the cost from the executed words. -/
theorem fitted_joint_pair_contract (k : ℕ) (hk : 0 < k)
    (input : Bool → Fin (k*k) → Bool) (h ε : ℝ) (hh : 0 < h)
    (window : (k : ℝ) * h^2 / 128 ≤ ε)
    (physical : Bool → ℝ)
    (rounding : ∀ f, |physical f -
      ((Finset.univ.filter fun i => input f i = true).card : ℝ) * (h^2/128)| ≤ ε/8) :
    let ψ := TensorState (pairTripleState (pairCounterState k hk (input false)))
      (pairTripleState (pairCounterState k hk (input true)))
    ((paidPairSchedule k hk).map fun r => adjointQueryCount r.2).sum = 6 * (32*k-1) ∧
      ((paidPairSchedule k hk).map fun r => adjointGateCount r.2).sum =
        6 * ((32*k-1) + 4*(16*k-1) + 2) ∧
      (3 : ℝ)/4 ≤ MeasureProb ψ (Finset.univ.filter fun a : JointPairOutcome k =>
        |physical false - (pairedCenters k h a).1| ≤ ε ∧
          |physical true - (pairedCenters k h a).2| ≤ ε) := by
  apply paid_calibrated_joint_pair_intervals k hk input h ε hh physical _ rounding
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have identity : ((k*k : ℕ) : ℝ) * (h^2/128) / (2*(k : ℝ)) = (k : ℝ) * h^2 / 256 := by
    push_cast
    field_simp [hk'.ne']
    norm_num
  rw [identity]
  linarith

/-- The same calibrated marginal obliges an executed unitary word to make
a square-root number of actual queries. -/
theorem fitted_quantum_lower_contract (k : ℕ) (hk : 1024 ≤ k)
    (h ε : ℝ) (hε : 0 < ε) (precision : ε ≤ (k : ℝ) * h^2)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin (k*k)) W))
    (ψ : QState (PolynomialWorkspace (Fin (k*k)) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin (k*k)) W → ℝ)
    (physical : (Fin (k*k) → Bool) → ℝ)
    (calibration : ∀ x, |physical x -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8)
    (correct : ∀ x : Fin (k*k) → Bool, (2 : ℝ) / 3 ≤
      MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ)
        (Finset.univ.filter fun y => |decode y - physical x| ≤ ε)) :
    k ≤ 4096 * QueryCount C :=
  pair_quantum_square_root_lower k hk h ε hε precision C ψ unitary normalized decode physical
    calibration correct

/-- The calibrated marginal also yields the linear lower bound for
bounded-error randomized adaptive trees. -/
theorem fitted_randomized_lower_contract (k : ℕ) (hk : 8192 ≤ k)
    (h ε : ℝ) (hε : 0 < ε) (precision : ε ≤ (k : ℝ)*h^2)
    {Ω : Type*} [Fintype Ω] (tree : Ω → BoolQueryTree (Fin (k*k)) ℝ)
    (weight : Ω → ℝ) (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (T : ℕ) (budget : ∀ s x, (BoolQueryTree.Run x (tree s)).2 ≤ T)
    (physical : (Fin (k*k) → Bool) → ℝ)
    (calibration : ∀ x, |physical x -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8)
    (correct : ∀ x, (2 : ℝ)/3 ≤
      ∑ s, if |(BoolQueryTree.Run x (tree s)).1 - physical x| ≤ ε then weight s else 0) :
    k*k ≤ (1152*1024^2)*T :=
  pair_randomized_linear_executed_lower k hk h ε hε precision tree weight hw total T budget physical
    calibration correct

#print axioms enrichedCell_dx_error
#print axioms enrichedCell_dy_error
#print axioms fitted_joint_pair_contract
#print axioms fitted_quantum_lower_contract
#print axioms fitted_randomized_lower_contract
#print axioms fitted_address_contract
#print axioms fitted_cell_contract
#print axioms fittedForm_energy_bounds
#print axioms fittedForm_symmetric
#print axioms fitted_raw_reference
#print axioms fittedCell_eq_gauss
#print axioms paid_pair_counting
#print axioms fitted_paid_contract
#print axioms fitted_tree_contract
#print axioms fitted_quantization_contract
