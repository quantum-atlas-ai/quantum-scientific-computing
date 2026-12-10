module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinRawControlCompiler
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PaidJointReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint readout lowering to the original word oracle


Both counters use the same original material table. The control and
counter are spectators of each raw query. The target is the pair of
probabilities of the two supplied preparation words.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {I A D : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

/-- The physical counter has a flag and the original query register. -/
abbrev GalRawCounter (M : ℕ) (I A D : Type) := GalLogicalQuerySpace (Fin M) I A D

/-- A raw toggle with the counter and flag as spectators. -/
@[expose] def galRawCounterToggle {M : ℕ} (table : A → D → Bool) :
    GalRawCounter M I A D → GalRawCounter M I A D :=
  fun u => (u.1,u.2.1,galWordToggle table u.2.2)

omit [Fintype I] [Fintype A] [DecidableEq D] in
/-- Each counter token makes one original word query, with no control
assumption on the physical table lookup. -/
theorem gal_raw_counter_oracle (M : ℕ) (table : A → D → Bool) :
    TokenPreservingAmplitudeEstimation.oracle M (galWordOracle (I := I) table) =
      permMatrix (galRawCounterToggle (M := M) table) := by
  ext ⟨k,c,x⟩ ⟨l,b,y⟩
  cases c <;> cases b <;> by_cases e : k = l <;>
    simp [TokenPreservingAmplitudeEstimation.oracle,TokenPreservingAmplitudeEstimation.counterLift,
      Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle, select,
      galRawCounterToggle,TensorGate,galWordOracle,permMatrix,e]

/-- The token-preserving counter word calls only the original lookup. -/
@[expose] noncomputable def galRawCounterWord (M : ℕ)
    (word : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) : List (AdjointStep (GalRawCounter M I A D)) :=
  TokenPreservingAmplitudeEstimation.instructions M word seed marked

/-- Execute the word on the clean logical state using the original
lookup, independent of the observed target probability. -/
@[expose] noncomputable def galRawCounterState (M : ℕ) (positive : 0 < M)
    (word : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (table : A → D → Bool) : QState (GalRawCounter M I A D) :=
  evaluate (permMatrix (galRawCounterToggle table)) (galRawCounterWord M word seed marked) *ᵥ
    TokenPreservingAmplitudeEstimation.input M positive seed

private theorem raw_counter_state_eq (M : ℕ) (positive : 0 < M)
    (word : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (table : A → D → Bool) :
    galRawCounterState M positive word seed marked table =
      TokenPreservingAmplitudeEstimation.output M positive (galWordOracle table) word seed marked := by
  unfold galRawCounterState galRawCounterWord
  rw [← gal_raw_counter_oracle]
  rfl

/-- The raw counter price counts the original queries and public word
instructions of the token-preserving counter. -/
theorem gal_raw_counter_resources (M : ℕ) (positive : 0 < M)
    (word : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D))
    (legal : WellFormedAdjointCircuit word) :
    let code := galRawCounterWord M word seed marked
    WellFormedAdjointCircuit code ∧
      adjointQueryCount code = (2*M-1)*adjointQueryCount word ∧
      adjointGateCount code = (2*M-1)*adjointGateCount word + 4*(M-1)+2 :=
  TokenPreservingAmplitudeEstimation.resources M positive word seed marked legal

/-- The actual marked probability of a raw preparation. -/
@[expose] noncomputable def galRawTarget (word : List (AdjointStep (RoutedWordSpace I A D)))
    (seed : RoutedWordSpace I A D) (marked : Finset (RoutedWordSpace I A D)) (table : A → D → Bool) : ℝ :=
  MeasureProb (evaluate (galWordOracle table) word *ᵥ Qatlib.Foundations.PureStateMath.Ket seed) marked

/-- The uniform one-execution error radius of the raw counter. -/
@[expose] noncomputable def galCounterRadius (M : ℕ) : ℝ := 4/(M : ℝ) + 16/(M : ℝ)^2

/-- One actual raw counter execution has BHMT coverage uniformly in its original table. -/
theorem gal_raw_counter_success (M : ℕ) (hM : 2 ≤ M)
    (word : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (table : A → D → Bool) (legal : WellFormedAdjointCircuit word) :
    let ψ := galRawCounterState M (by omega) word seed marked table
    let G := Finset.univ.filter (fun x : GalRawCounter M I A D =>
      |aeEstimate M x.1 - galRawTarget word seed marked table| ≤ galCounterRadius M)
    Normalized ψ ∧ (4 : ℝ)/5 ≤ MeasureProb ψ G := by
  let U := galWordOracle (I := I) table
  have hu : U ∈ Matrix.unitaryGroup _ ℂ := permMatrix_unitary (galWordToggle_involutive table)
  have hψ := TokenPreservingAmplitudeEstimation.output_normalized M (by omega) U word seed marked hu legal
  dsimp only
  rw [raw_counter_state_eq M (by omega) word seed marked table]
  refine ⟨hψ, ?_⟩
  let p := galRawTarget word seed marked table
  let G : Finset (GalLogicalQuerySpace (Fin M) I A D) :=
    Finset.univ.filter (fun x => |aeEstimate M x.1 - p| ≤ galCounterRadius M)
  change (4 : ℝ)/5 ≤ MeasureProb _ G
  have hp := TokenPreservingAmplitudeEstimation.bhmt_actual M hM U word seed marked hu legal
  dsimp only at hp
  change _ ≤ MeasureProb _ (Finset.univ.filter (fun z : GalLogicalQuerySpace (Fin M) I A D =>
    |aeEstimate M z.1 - p| ≤ 2*Real.pi*Real.sqrt (p*(1-p))/(M : ℝ)+Real.pi^2/(M : ℝ)^2)) at hp
  have ratio : (4 : ℝ)/5 ≤ 8/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    have bounds := Real.pi_lt_d2
    nlinarith only [bounds.le,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bounds.le)]
  refine ratio.trans (hp.trans (measureProb_mono _ ?_))
  intro z hz
  simp only [G,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
  have sr : Real.sqrt (p*(1-p)) ≤ 1/2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg (p-1/2)]⟩
  have h₁ : 2*Real.pi*Real.sqrt (p*(1-p)) ≤ 4 := by
    have b := mul_le_mul_of_nonneg_left sr (show 0 ≤ 2*Real.pi by positivity)
    linarith [Real.pi_lt_four]
  have h₂ : Real.pi^2 ≤ 16 := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hpi),hpi]
  exact hz.trans (add_le_add (div_le_div_of_nonneg_right h₁ (by positivity))
    (div_le_div_of_nonneg_right h₂ (sq_nonneg _)))

/-- A joint outcome consists of three paid runs on each public setting. -/
abbrev GalRawJointOutcome (M : ℕ) (I A D : Type) :=
  (GalRawCounter M I A D × (GalRawCounter M I A D × GalRawCounter M I A D)) ×
    (GalRawCounter M I A D × (GalRawCounter M I A D × GalRawCounter M I A D))

/-- The public decoder reads both counter medians from one joint outcome. -/
@[expose] noncomputable def galRawJointCenter (M : ℕ) (x : GalRawJointOutcome M I A D) : ℝ × ℝ :=
  let c (a : GalRawCounter M I A D) := aeEstimate M a.1
  (pairMedian (c x.1.1) (c x.1.2.1) (c x.1.2.2),
    pairMedian (c x.2.1) (c x.2.2.1) (c x.2.2.2))

/-- The six-word schedule is public for every input table. -/
@[expose] noncomputable def galRawJointSchedule (M : ℕ)
    (body : Bool → List (AdjointStep (RoutedWordSpace I A D)))
    (seed : Bool → RoutedWordSpace I A D) (marked : Bool → Finset (RoutedWordSpace I A D)) :
    List (List (AdjointStep (GalRawCounter M I A D))) :=
  [false,false,false,true,true,true].map fun b => galRawCounterWord M (body b) (seed b) (marked b)

set_option maxHeartbeats 1500000 in
/-- The public schedule simultaneously reads both marked probabilities
using physical raw queries and a fixed decoder on all original tables. -/
theorem gal_raw_joint_counters (M : ℕ) (hM : 2 ≤ M)
    (body : Bool → List (AdjointStep (RoutedWordSpace I A D)))
    (seed : Bool → RoutedWordSpace I A D) (marked : Bool → Finset (RoutedWordSpace I A D))
    (legal : ∀ b, WellFormedAdjointCircuit (body b)) :
    let code := galRawJointSchedule M body seed marked
    ∀ table : A → D → Bool,
      let run := fun b => galRawCounterState M (by omega) (body b) (seed b) (marked b) table
      let target := fun b => galRawTarget (body b) (seed b) (marked b) table
      let ψ := TensorState (pairTripleState (run false)) (pairTripleState (run true))
      (code.map adjointQueryCount).sum =
        3*((2*M-1)*(adjointQueryCount (body false) + adjointQueryCount (body true))) ∧
      (code.map adjointGateCount).sum =
        3*((2*M-1)*(adjointGateCount (body false) + adjointGateCount (body true)) +
          2*(4*(M-1)+2)) ∧
      (3 : ℝ)/4 ≤ MeasureProb ψ (Finset.univ.filter (fun x =>
        |(galRawJointCenter M x).1 - target false| ≤ galCounterRadius M ∧
        |(galRawJointCenter M x).2 - target true| ≤ galCounterRadius M)) := by
  dsimp only
  intro table
  let run := fun b => galRawCounterState M (by omega) (body b) (seed b) (marked b) table
  let target := fun b => galRawTarget (body b) (seed b) (marked b) table
  let G (b : Bool) := Finset.univ.filter (fun x : GalRawCounter M I A D =>
    |aeEstimate M x.1 - target b| ≤ galCounterRadius M)
  let H (b : Bool) := pairMajorityEvent (G b)
  have pass (b : Bool) : (22 : ℝ)/25 ≤ MeasureProb (pairTripleState (run b)) (H b) := by
    have good := gal_raw_counter_success M hM (body b) (seed b) (marked b) table (legal b)
    exact pair_majority_mass _ good.1 _ good.2
  have q (b : Bool) := (gal_raw_counter_resources M (by omega) (body b) (seed b)
    (marked b) (legal b)).2.1
  have gates (b : Bool) := (gal_raw_counter_resources M (by omega) (body b) (seed b)
    (marked b) (legal b)).2.2
  refine ⟨?_, ?_, ?_⟩
  · simp only [galRawJointSchedule,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,q]
    ring
  · simp only [galRawJointSchedule,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,gates]
    ring
  · have mass : (3 : ℝ)/4 ≤ MeasureProb
        (TensorState (pairTripleState (run false)) (pairTripleState (run true))) (H false ×ˢ H true) := by
      rw [measureProb_tensorState_prod]
      have hprod := mul_le_mul (pass false) (pass true) (by norm_num) (by linarith [pass false])
      norm_num at hprod
      linarith
    refine mass.trans (measureProb_mono _ ?_)
    intro x hx
    obtain ⟨h0,h1⟩ := Finset.mem_product.mp hx
    have good (b : Bool) (z : GalRawCounter M I A D ×
        (GalRawCounter M I A D × GalRawCounter M I A D)) (hz : z ∈ H b) :
        |pairMedian (aeEstimate M z.1.1) (aeEstimate M z.2.1.1) (aeEstimate M z.2.2.1) -
          target b| ≤ galCounterRadius M := by
      have point (u : GalRawCounter M I A D) (hu : u ∈ G b) :
          target b - galCounterRadius M ≤ aeEstimate M u.1 ∧
          aeEstimate M u.1 ≤ target b + galCounterRadius M := by
        have e := abs_le.mp (Finset.mem_filter.mp hu).2
        exact ⟨by linarith [e.1],by linarith [e.2]⟩
      have h := pairMedian_interval (target b - galCounterRadius M) (target b + galCounterRadius M)
        (aeEstimate M z.1.1) (aeEstimate M z.2.1.1) (aeEstimate M z.2.2.1) (by
          simp only [H,pairMajorityEvent,Finset.mem_filter,Finset.mem_univ,true_and] at hz
          rcases hz with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · exact Or.inl ⟨point _ h₁,point _ h₂⟩
          · exact Or.inr (Or.inl ⟨point _ h₁,point _ h₂⟩)
          · exact Or.inr (Or.inr ⟨point _ h₁,point _ h₂⟩))
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good false x.1 h0,good true x.2 h1⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
