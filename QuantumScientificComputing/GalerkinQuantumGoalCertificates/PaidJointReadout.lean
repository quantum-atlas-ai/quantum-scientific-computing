module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PaidPairReadout
public import Qatlib.Foundations.BornMetrics.EventProbability
public import Qatlib.Foundations.PureStateMath.Tensor
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Joint paid interval readout of two calibrated load fields


The input is a pair of Boolean fields on the public pair addresses. Three
independent runs per field suffice for simultaneous interval coverage.
Each repetition executes the corresponding token-preserving query word.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The scalar median used in the public outcome decoder. -/
@[expose] noncomputable def pairMedian (a b c : ℝ) : ℝ :=
  max (min a b) (min (max a b) c)

/-- If any two observations lie inside an interval, their median with the
third observation lies in that interval. -/
theorem pairMedian_interval (lower upper a b c : ℝ)
    (h : (lower ≤ a ∧ a ≤ upper) ∧ (lower ≤ b ∧ b ≤ upper) ∨
      (lower ≤ a ∧ a ≤ upper) ∧ (lower ≤ c ∧ c ≤ upper) ∨
      (lower ≤ b ∧ b ≤ upper) ∧ (lower ≤ c ∧ c ≤ upper)) :
    lower ≤ pairMedian a b c ∧ pairMedian a b c ≤ upper := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
  · exact ⟨(le_min ha.1 hb.1).trans (le_max_left _ _),
      max_le ((min_le_left _ _).trans ha.2) ((min_le_left _ _).trans (max_le ha.2 hb.2))⟩
  · exact ⟨(le_min (ha.1.trans (le_max_left _ _)) hc.1).trans (le_max_right _ _),
      max_le ((min_le_left _ _).trans ha.2) ((min_le_right _ _).trans hc.2)⟩
  · exact ⟨(le_min (hb.1.trans (le_max_right _ _)) hc.1).trans (le_max_right _ _),
      max_le ((min_le_right _ _).trans hb.2) ((min_le_right _ _).trans hc.2)⟩

/-- Three independent executions of one prepared readout. -/
@[expose] noncomputable def pairTripleState {I : Type*} (ψ : QState I) : QState (I × (I × I)) :=
  TensorState ψ (TensorState ψ ψ)

/-- At least two of the three independent outcomes pass the given event. -/
@[expose] def pairMajorityEvent {I : Type*} [Fintype I] [DecidableEq I] (G : Finset I) :
    Finset (I × (I × I)) :=
  Finset.univ.filter fun a =>
    (a.1 ∈ G ∧ a.2.1 ∈ G) ∨ (a.1 ∈ G ∧ a.2.2 ∈ G) ∨ (a.2.1 ∈ G ∧ a.2.2 ∈ G)

/-- Three repetitions are enough to reduce the marginal failure probability
to at most three twenty-fifths. This uses the actual product Born law. -/
theorem pair_majority_mass {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : QState I) (hψ : Normalized ψ) (G : Finset I)
    (good : (4 : ℝ) / 5 ≤ MeasureProb ψ G) :
    (22 : ℝ) / 25 ≤ MeasureProb (pairTripleState ψ) (pairMajorityEvent G) := by
  let A : Finset (I × (I × I)) := G ×ˢ (G ×ˢ Finset.univ)
  let B : Finset (I × (I × I)) := G ×ˢ (Gᶜ ×ˢ G)
  let C : Finset (I × (I × I)) := Gᶜ ×ˢ (G ×ˢ G)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    simp [A, B]
    tauto
  have hABC : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    simp [A, B, C]
    tauto
  have hEvent : A ∪ B ∪ C ⊆ pairMajorityEvent G := by
    intro a ha
    simp [A, B, C] at ha
    simp only [pairMajorityEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  let p := MeasureProb ψ G
  have hcomplement : MeasureProb ψ Gᶜ = 1-p := by
    have h := measureProb_union ψ (disjoint_compl_right : Disjoint G Gᶜ)
    rw [Finset.union_compl, measureProb_univ hψ] at h
    linarith
  have hpass : (22 : ℝ)/25 ≤ MeasureProb (pairTripleState ψ) (A ∪ B ∪ C) := by
    rw [measureProb_union _ hABC, measureProb_union _ hAB]
    simp only [A, B, C, pairTripleState, measureProb_tensorState_prod,
      measureProb_univ hψ, hcomplement]
    change (22 : ℝ)/25 ≤ p * (p * 1) + p * ((1-p) * p) + (1-p) * (p*p)
    have hp₁ : p ≤ 1 := measureProb_le_one hψ G
    have hp₀ : (4 : ℝ)/5 ≤ p := good
    have hq : 0 ≤ 1-p := by linarith
    have bound : (1-p)^2 ≤ (1/5 : ℝ)^2 := by
      apply pow_le_pow_left₀ hq _ _
      linarith
    nlinarith [mul_nonneg (sq_nonneg (1-p)) hq]
  exact hpass.trans (measureProb_mono _ hEvent)

/-- The counter, output registers and public interval center of each pair readout. -/
abbrev PairCounter (k : ℕ) := Fin (16*k) × (Bool × (Fin (k*k) × Bool))

/-- Execute one paid pair-counting word on the selected field. -/
@[expose] noncomputable def pairCounterState (k : ℕ) (hk : 0 < k)
    (x : Fin (k*k) → Bool) : QState (PairCounter k) :=
  TokenPreservingAmplitudeEstimation.output (16*k) (by omega) (BitOracleOn x)
    (pairPreparation (k*k)) (⟨0,Nat.mul_pos hk hk⟩,false) (markedPairAnswer (k*k))

/-- The counter state contains the normalized output of the one paid word. -/
theorem pairCounterState_normalized (k : ℕ) (hk : 0 < k) (x : Fin (k*k) → Bool) :
    Normalized (pairCounterState k hk x) :=
  TokenPreservingAmplitudeEstimation.output_normalized _ _ _ _ _ _
    (bitOracleOn_unitary x) (pairPreparation_wellFormed _ (Nat.mul_pos hk hk))

/-- Convert the measured amplitude to units of the calibrated functional. -/
@[expose] noncomputable def pairCounterCenter (k : ℕ) (h : ℝ) (a : PairCounter k) : ℝ :=
  ((k*k : ℕ) : ℝ) * (h^2/128) * aeEstimate (16*k) a.1

/-- Joint outcome space for three executions on each of two public fields. -/
abbrev JointPairOutcome (k : ℕ) :=
  (PairCounter k × (PairCounter k × PairCounter k)) ×
    (PairCounter k × (PairCounter k × PairCounter k))

/-- Both readout centers are decoded from the same joint outcome. -/
@[expose] noncomputable def pairedCenters (k : ℕ) (h : ℝ) (a : JointPairOutcome k) : ℝ × ℝ :=
  let center := pairCounterCenter k h
  (pairMedian (center a.1.1) (center a.1.2.1) (center a.1.2.2),
    pairMedian (center a.2.1) (center a.2.2.1) (center a.2.2.2))

/-- The selected field is public and constant per run. The two selected
field oracles execute the same public instruction word. -/
@[expose] noncomputable def paidPairSchedule (k : ℕ) (hk : 0 < k) :=
  [false, false, false, true, true, true].map fun field =>
    (field, TokenPreservingAmplitudeEstimation.instructions (16*k) (pairPreparation (k*k))
      ((⟨0,Nat.mul_pos hk hk⟩ : Fin (k*k)),false) (markedPairAnswer (k*k)))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform on both calibrated load fields, the scheduled executed words
give a joint interval certificate at three-quarters success probability. -/
theorem paid_calibrated_joint_pair_intervals (k : ℕ) (hk : 0 < k)
    (input : Bool → Fin (k*k) → Bool) (h ε : ℝ) (hh : 0 < h)
    (physical : Bool → ℝ)
    (tolerance : ((k*k : ℕ) : ℝ) * (h^2/128) / (2*(k : ℝ)) ≤ ε/2)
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
  classical
  let G (f : Bool) : Finset (PairCounter k) := Finset.univ.filter fun a =>
    pairCounterCenter k h a - ε ≤ physical f ∧ physical f ≤ pairCounterCenter k h a + ε
  let A (f : Bool) := pairMajorityEvent (G f)
  have bound : (4 : ℝ)/5 ≤ 8/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    have hp := Real.pi_lt_d2
    have hpos := Real.pi_pos
    have hs := mul_nonneg hpos.le (sub_nonneg.mpr hp.le)
    nlinarith
  have perField (f : Bool) :
      (22 : ℝ)/25 ≤ MeasureProb (pairTripleState (pairCounterState k hk (input f))) (A f) := by
    have result := paid_calibrated_pair_interval k hk (input f) h ε (physical f) hh tolerance (rounding f)
    have eqG : G f = Finset.univ.filter (fun a : PairCounter k =>
        ((k*k : ℕ) : ℝ) * (h^2/128) * aeEstimate (16*k) a.1 - ε ≤ physical f ∧
          physical f ≤ ((k*k : ℕ) : ℝ) * (h^2/128) * aeEstimate (16*k) a.1 + ε) := by
      ext a
      simp [G, pairCounterCenter]
    have hg : (4 : ℝ)/5 ≤ MeasureProb (pairCounterState k hk (input f)) (G f) :=
      bound.trans (by rw [eqG, pairCounterState]; exact result.2)
    exact pair_majority_mass _ (pairCounterState_normalized k hk (input f)) (G f) hg
  obtain ⟨queries, gates, _⟩ := paid_pair_counting k hk (input false)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [paidPairSchedule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, queries]
    omega
  · simp only [paidPairSchedule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gates]
    omega
  · have mass : (3 : ℝ)/4 ≤ MeasureProb
        (TensorState (pairTripleState (pairCounterState k hk (input false)))
          (pairTripleState (pairCounterState k hk (input true)))) (A false ×ˢ A true) := by
      rw [measureProb_tensorState_prod]
      have h0 := perField false
      have h1 := perField true
      have hprod := mul_le_mul h0 h1 (by norm_num) (by linarith)
      norm_num at hprod
      linarith
    apply mass.trans
    apply measureProb_mono
    intro a ha
    obtain ⟨h0,h1⟩ := Finset.mem_product.mp ha
    have good (f : Bool) (p : PairCounter k × (PairCounter k × PairCounter k)) (hp : p ∈ A f) :
        |physical f - pairMedian (pairCounterCenter k h p.1) (pairCounterCenter k h p.2.1)
          (pairCounterCenter k h p.2.2)| ≤ ε := by
      have convert (j : PairCounter k) (hj : j ∈ G f) :
          physical f - ε ≤ pairCounterCenter k h j ∧ pairCounterCenter k h j ≤ physical f + ε := by
        have e := (Finset.mem_filter.mp hj).2
        exact ⟨by linarith [e.2], by linarith [e.1]⟩
      have hs : (p.1 ∈ G f ∧ p.2.1 ∈ G f) ∨ (p.1 ∈ G f ∧ p.2.2 ∈ G f) ∨
          (p.2.1 ∈ G f ∧ p.2.2 ∈ G f) := by
        simpa only [A, pairMajorityEvent, Finset.mem_filter, Finset.mem_univ, true_and] using hp
      have hm := pairMedian_interval (physical f - ε) (physical f + ε)
        (pairCounterCenter k h p.1) (pairCounterCenter k h p.2.1) (pairCounterCenter k h p.2.2)
        (by
          rcases hs with ⟨h12,h13⟩ | ⟨h12,h13⟩ | ⟨h12,h13⟩
          · exact Or.inl ⟨convert _ h12, convert _ h13⟩
          · exact Or.inr (Or.inl ⟨convert _ h12, convert _ h13⟩)
          · exact Or.inr (Or.inr ⟨convert _ h12, convert _ h13⟩))
      exact abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, good false a.1 h0, good true a.2 h1⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
