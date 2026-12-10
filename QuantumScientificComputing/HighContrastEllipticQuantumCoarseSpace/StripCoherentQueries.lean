module

public import Qatlib.Concepts.AEMeanReadout.RankOneSubspace.Theorem5ApproximateCountingQuan
public import Qatlib.Concepts.QueryWordCore.QueryMachinery.Oracle
public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.AsymmetricStrip
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Coherent queries for the calibrated strip statistics


The raw phase query takes a section address and one selected Boolean field.
The evaluated word and its gate and query counts use the same oracle. Fourier
gates are counted as macros here.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

open Qatlib.Concepts.AEMeanReadout.RankOneSubspace
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The unknown field is read at the selected section address as a Boolean phase. -/
@[expose] noncomputable def stripControlledPhase {m : ℕ} (P : ℕ) (bit : Fin m → Bool) :
    Matrix (Fin P × (Bool × Fin m)) (Fin P × (Bool × Fin m)) ℂ :=
  aeControlledGate P (PhaseOracle bit)

/-- The prepared marking matrix only queries the selected bit at its basis address. -/
theorem strip_phase_mark {m : ℕ} (bit : Fin m → Bool) :
    preparedMark (Finset.univ.filter fun i => bit i = true) = PhaseOracle bit := by
  ext i j
  by_cases h : i = j
  · subst j
    cases hb : bit i <;> simp [preparedMark, Projector, PhaseOracle, hb]
    all_goals norm_num
  · simp [preparedMark, Projector, PhaseOracle, h]

/-- The original phase oracle, with no hidden weight table in the preparation
gates, suffices for an actual amplitude-estimation circuit on any section mask. -/
theorem strip_count_circuit (m P : ℕ) (hm : 0 < m) (hP : 2 ≤ P)
    (bit : Fin m → Bool) :
    let seed : Fin m := ⟨0, hm⟩
    let A := QFTMatrix m
    let S := Finset.univ.filter fun i => bit i = true
    let C := countedAECircuit P A seed
    let p := (S.card : ℝ) / (m : ℝ)
    let out := Run (stripControlledPhase P bit) C
      (TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
        (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
          (Qatlib.Foundations.PureStateMath.Ket seed)))
    QueryCount C = P - 1 ∧ GateCount C = 5*(P-1)+3 ∧
      8 / Real.pi^2 ≤ MeasureProb out
        (Finset.univ.filter fun z => |aeEstimate P z.1 - p| ≤
          2*Real.pi*Real.sqrt (p*(1-p))/(P : ℝ)+Real.pi^2/(P : ℝ)^2) := by
  dsimp only
  let seed : Fin m := ⟨0, hm⟩
  let A := QFTMatrix m
  let S : Finset (Fin m) := Finset.univ.filter fun i => bit i = true
  let p := (S.card : ℝ) / (m : ℝ)
  have hu := qftMatrix_unitary hm
  have hres := prepared_ae_access_ledger P (by omega) A seed
  refine ⟨hres.1, hres.2.1, ?_⟩
  let good : Fin P → Prop := fun z => |aeEstimate P z - p| ≤
    2*Real.pi*Real.sqrt (p*(1-p))/(P : ℝ)+Real.pi^2/(P : ℝ)^2
  have hgood := (prepared_ae_bhmt_error_and_endpoints P hP A seed S hu).1
  rw [prepared_qft_mark_mass m hm S] at hgood
  have hevent := aeLaw_event P hP A seed S hu good
  rw [strip_phase_mark bit] at hevent
  exact hgood.trans_eq hevent

/-- The public decoder for resistance is Lipschitz in the fraction of reduced
sections. A sufficiently accurate fraction gives both direct and reciprocal outputs. -/
theorem strip_fraction_relative (m : ℕ) (r p est ε : ℝ)
    (hm : 0 < m) (hr : 0 ≤ r) (hp : 0 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (accurate : |est-p| ≤ ε) :
    let I : ℝ := 1 + r + (m : ℝ)/4 + (m : ℝ)*p/12
    let estimate : ℝ := 1 + r + (m : ℝ)/4 + (m : ℝ)*est/12
    0 < estimate ∧ |estimate-I| ≤ ε*I ∧ |1/estimate-1/I| ≤ ε*(1/I) := by
  dsimp only
  let scale := (m : ℝ)/12
  let I := 1 + r + (m : ℝ)/4 + (m : ℝ)*p/12
  let estimate := 1 + r + (m : ℝ)/4 + (m : ℝ)*est/12
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs : 0 < scale := by dsimp [scale]; positivity
  have diff : estimate - I = scale * (est-p) := by dsimp [estimate, I, scale]; ring
  have bound : |estimate-I| ≤ scale*ε := by
    rw [diff, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left accurate hs.le
  have hI : 3*scale ≤ I := by
    dsimp [I, scale]
    nlinarith [mul_nonneg hm'.le hp]
  have hlo : 2*scale ≤ estimate := by
    have direction := (abs_le.mp bound).1
    have cost := mul_le_mul_of_nonneg_left hε1 hs.le
    nlinarith
  have hIpos : 0 < I := by linarith
  have hEstPos : 0 < estimate := by linarith
  change 0 < estimate ∧ |estimate-I| ≤ ε*I ∧ |1/estimate-1/I| ≤ ε*(1/I)
  refine ⟨hEstPos, bound.trans ?_, ?_⟩
  · have : scale ≤ I := by linarith
    simpa only [mul_comm scale ε] using mul_le_mul_of_nonneg_left this hε.le
  · have ident : 1/estimate-1/I = (I-estimate)/(estimate*I) := by
      field_simp [hIpos.ne', hEstPos.ne']
    rw [ident, abs_div, abs_of_pos (mul_pos hEstPos hIpos), abs_sub_comm]
    apply (div_le_iff₀ (mul_pos hEstPos hIpos)).2
    have factor : ε*(1/I)*(estimate*I) = ε*estimate := by field_simp [hIpos.ne']
    rw [factor]
    exact bound.trans (by
      rw [mul_comm scale ε]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le)

/-- Detect whether any section has a weak flag. The fixed grid depends only on
the public strip length. For every nonempty mask, the chance of declaring it
empty is at most 1/16, even if there is just one marked address. -/
theorem strip_paid_weak_detection (m : ℕ) (hm : 0 < m) (weak : Fin m → Bool) :
    let P := 4 * (Nat.sqrt m + 1)
    let seed : Fin m := ⟨0, hm⟩
    let C := countedAECircuit P (QFTMatrix m) seed
    let out := Run (stripControlledPhase P weak) C
      (TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
        (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
          (Qatlib.Foundations.PureStateMath.Ket seed)))
    let zeroMass := MeasureProb out (Finset.univ.filter fun z => z.1.val = 0)
    QueryCount C = 4 * (Nat.sqrt m + 1) - 1 ∧
      ((∀ i, weak i = false) → zeroMass = 1) ∧
      ((∃ i, weak i = true) → zeroMass ≤ 1/16) := by
  dsimp only
  let P := 4 * (Nat.sqrt m + 1)
  have hP : 2 ≤ P := by dsimp [P]; omega
  let seed : Fin m := ⟨0, hm⟩
  let S := Finset.univ.filter fun i => weak i = true
  let A := QFTMatrix m
  have hU := qftMatrix_unitary hm
  let zero : Fin P := ⟨0, by omega⟩
  have hcount := (prepared_ae_access_ledger P (by omega) A seed).1
  have hfilter (d : DecidablePred (fun z : Fin P => z.val = 0)) :
      @Finset.filter (Fin P) (fun z => z.val = 0) d Finset.univ = {zero} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact (Fin.ext_iff (a := z) (b := zero)).symm
  have equality := aeLaw_event P hP A seed S hU (fun z => z.val = 0)
  rw [strip_phase_mark weak, hfilter, Finset.sum_singleton] at equality
  refine ⟨hcount, ?_, ?_⟩
  · intro noWeak
    have empty : S = ∅ := by ext i; simp [S, noWeak i]
    have hm0 : MeasureProb (preparedAAState A seed) S = 0 := by simp [empty, MeasureProb]
    have mass := (prepared_ae_bhmt_error_and_endpoints P hP A seed S hU).2.1 hm0
    unfold stripControlledPhase
    convert equality.symm.trans mass using 2
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro present
    obtain ⟨j, hj⟩ := present
    have hS : 0 < S.card := Finset.card_pos.mpr ⟨j, by simp [S, hj]⟩
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hs' : (1 : ℝ) ≤ S.card := by exact_mod_cast hS
    have hm0 : 0 < MeasureProb (preparedAAState A seed) S := by
      rw [prepared_qft_mark_mass m hm S]
      positivity
    have h := aeLaw_zero_label_mass_bound P hP A seed S hU hm0
    rw [prepared_qft_mark_mass m hm S] at h
    unfold stripControlledPhase
    refine (show _ ≤ (aeLaw P A seed S hU hP).prob zero from ?_).trans (h.trans ?_)
    · convert equality.symm.le using 2
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · have hmesh : (m : ℝ) ≤ ((Nat.sqrt m : ℝ) + 1)^2 := by
        exact_mod_cast (Nat.lt_succ_sqrt' m).le
      have hP2 : 16 * (m : ℝ) ≤ (P : ℝ)^2 := by
        dsimp [P]
        push_cast
        nlinarith
      have denom : 16 ≤ (P : ℝ)^2 * ((S.card : ℝ) / (m : ℝ)) := by
        have d := (le_div_iff₀ hm').2 hP2
        calc
          _ ≤ (P : ℝ)^2 / (m : ℝ) := d
          _ = (P : ℝ)^2 * ((1 : ℝ) / (m : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hs' hm'.le) (sq_nonneg _)
      exact one_div_le_one_div_of_le (by norm_num) denom

/-- At any accuracy 1/K, the uniform prepared circuit estimates the reduced
section fraction on all masks using at most 16 K marking instructions. -/
theorem strip_paid_good_fraction (m K : ℕ) (hm : 0 < m) (hK : 0 < K)
    (bit : Fin m → Bool) :
    let P := 16*K
    let seed : Fin m := ⟨0, hm⟩
    let C := countedAECircuit P (QFTMatrix m) seed
    let out := Run (stripControlledPhase P bit) C
      (TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
        (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
          (Qatlib.Foundations.PureStateMath.Ket seed)))
    let truth := ((Finset.univ.filter fun i => bit i = true).card : ℝ) / m
    QueryCount C = 16*K - 1 ∧
      8 / Real.pi^2 ≤ MeasureProb out
        (Finset.univ.filter fun z => |aeEstimate P z.1 - truth| ≤ 1 / (K : ℝ)) := by
  dsimp only
  obtain ⟨hc, _, hs⟩ := strip_count_circuit m (16*K) hm (by omega) bit
  refine ⟨hc, hs.trans ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    let p := ((Finset.univ.filter fun i => bit i = true).card : ℝ) / m
    have hk' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have root : Real.sqrt (p*(1-p)) ≤ 1/2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, by nlinarith [sq_nonneg (p-1/2)]⟩
    have hpi := Real.pi_lt_four
    have hpipos := Real.pi_pos
    have first : 2*Real.pi*Real.sqrt (p*(1-p)) ≤ 4 := by
      linarith [mul_le_mul_of_nonneg_left root (show 0 ≤ 2*Real.pi by positivity)]
    have second : Real.pi^2 ≤ 16*(K : ℝ) := by
      nlinarith [mul_nonneg hpipos.le (sub_nonneg.mpr hpi.le)]
    refine hz.trans ?_
    push_cast
    have b₁ : 2*Real.pi*Real.sqrt (p*(1-p))/(16*(K : ℝ)) ≤ 1/(4*(K : ℝ)) := by
      simpa only [show (4 : ℝ)/(16*(K : ℝ)) = 1/(4*(K : ℝ)) by ring] using
        div_le_div_of_nonneg_right first (show 0 ≤ 16*(K : ℝ) by positivity)
    have b₂ : Real.pi^2/(16*(K : ℝ))^2 ≤ 1/(16*(K : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right second (show 0 ≤ 16*(K : ℝ) by positivity)]
    have b₃ : (1 : ℝ)/(16*K) ≤ 1/(4*K) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have he : (1 : ℝ)/(4*K) + 1/(4*K) ≤ 1/(K : ℝ) := by
      rw [show (1 : ℝ)/(4*K)+1/(4*K) = (1/2)*(1/K) by ring]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    linarith
  · intro z _ _
    exact bornProb_nonneg _ _

/-- Encoding the decoded dense counter in port units gives two simultaneously
accurate physical outputs for the symmetric strip once the weak count is known. -/
theorem strip_paid_relative_known_count (m K : ℕ) (hm : 0 < m) (hK : 0 < K)
    (R : ℝ) (hR : 1 ≤ R) (weak reduced : Fin m → Bool)
    (disjoint : ∀ i, weak i = true → reduced i = false) (weakCount : ℕ)
    (count : (Finset.univ.filter fun i => weak i = true).card = weakCount) :
    let P := 16*K
    let seed : Fin m := ⟨0, hm⟩
    let C := countedAECircuit P (QFTMatrix m) seed
    let out := Run (stripControlledPhase P reduced) C
      (TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
        (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
          (Qatlib.Foundations.PureStateMath.Ket seed)))
    let physical := 1 + ∑ i, 1/(4*symmetricSection R weak reduced i)
    let estimate := fun z : Fin P => 1 + (weakCount : ℝ)*(R-1)/4 + (m : ℝ)/4 +
      (m : ℝ)*aeEstimate P z/12
    let ε := 1/(K : ℝ)
    QueryCount C = 16*K - 1 ∧
      8 / Real.pi^2 ≤ MeasureProb out (Finset.univ.filter fun z =>
        |estimate z.1 - physical| ≤ ε*physical ∧
        |1/estimate z.1 - 1/physical| ≤ ε*(1/physical)) := by
  dsimp only
  obtain ⟨hc, hgood⟩ := strip_paid_good_fraction m K hm hK reduced
  refine ⟨hc, hgood.trans ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    let p := ((Finset.univ.filter fun i => reduced i = true).card : ℝ) / (m : ℝ)
    let r := (weakCount : ℝ)*(R-1)/4
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have exactPort : 1 + (∑ i, 1/(4*symmetricSection R weak reduced i)) =
        1 + r + (m : ℝ)/4 + (m : ℝ)*p/12 := by
      rw [symmetric_strip_count R weak reduced disjoint, count]
      dsimp [r, p]
      field_simp [hm'.ne']
      ring
    rw [exactPort]
    exact (strip_fraction_relative m r p (aeEstimate (16*K) z.1) (1/(K : ℝ))
      hm hr hp (one_div_pos.mpr hk') ((div_le_one hk').2 hk1) hz).2
  · intro z _ _
    exact bornProb_nonneg _ _

/-- The actual output state from the public Fourier preparation and a selected
Boolean field at one section address. -/
@[expose] noncomputable def stripCounterState (m P : ℕ) (hm : 0 < m) (hP : 0 < P)
    (bit : Fin m → Bool) : QState (Fin P × (Bool × Fin m)) :=
  Run (stripControlledPhase P bit) (countedAECircuit P (QFTMatrix m) ⟨0, hm⟩)
    (TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, hP⟩ : Fin P))
      (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
        (Qatlib.Foundations.PureStateMath.Ket (⟨0, hm⟩ : Fin m))))

/-- Both counters are normalized actual circuit outputs for every mask. -/
theorem stripCounterState_normalized (m P : ℕ) (hm : 0 < m) (hP : 2 ≤ P)
    (bit : Fin m → Bool) : Normalized (stripCounterState m P hm (by omega) bit) := by
  have h := (prepared_ae_expanded_access_and_output P hP (QFTMatrix m)
    (⟨0,hm⟩ : Fin m) (Finset.univ.filter fun i => bit i = true)
    (qftMatrix_unitary hm)).2.2.2.1
  rw [strip_phase_mark bit] at h
  exact h

/-- The two runs on the two selected fields of a symmetric strip are sampled
independently. The probability of an event is their joint Born mass. -/
@[expose] noncomputable def stripJointMass {I J : Type*} [Fintype I] [Fintype J]
    (ψ : QState I) (φ : QState J) (event : I × J → Prop)
    [DecidablePred event] : ℝ :=
  ∑ a ∈ Finset.univ.filter event, BornProb ψ a.1 * BornProb φ a.2

/-- The probability of a rectangle in the joint law is the product of its
two marginal probabilities. -/
theorem stripJointMass_inter {I J : Type*} [Fintype I] [Fintype J]
    (ψ : QState I) (φ : QState J) (U : I → Prop) (V : J → Prop)
    [DecidablePred U] [DecidablePred V] :
    MeasureProb ψ (Finset.univ.filter U) * MeasureProb φ (Finset.univ.filter V) =
      stripJointMass ψ φ (fun a => U a.1 ∧ V a.2) := by
  let f := fun a : I => if U a then BornProb ψ a else 0
  let g := fun b : J => if V b then BornProb φ b else 0
  simp only [MeasureProb, stripJointMass, Finset.sum_filter]
  change (∑ a, f a) * (∑ b, g b) = _
  calc
    _ = ∑ a, ∑ b, f a * g b := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    _ = ∑ a : I × J, f a.1 * g a.2 :=
      (Fintype.sum_prod_type (fun a : I × J => f a.1 * g a.2)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h₁ : U a.1 <;> by_cases h₂ : V a.2 <;> simp [f, g, h₁, h₂]

set_option maxHeartbeats 500000 in
/-- On the entire symmetric strip subfamily with at most one weak section,
the fixed two-circuit estimator returns both original-scale ports in one
successful run. Its raw phase-query count is derived from the two words. -/
theorem strip_symmetric_joint_paid (m K : ℕ) (hm : 0 < m) (hK : 0 < K)
    (R : ℝ) (hR : 1 ≤ R) (weak reduced : Fin m → Bool)
    (disjoint : ∀ i, weak i = true → reduced i = false)
    (single : (Finset.univ.filter fun i => weak i = true).card ≤ 1) :
    let P := 4*(Nat.sqrt m+1)
    let Q := 16*K
    let ψ := stripCounterState m P hm (by omega) weak
    let φ := stripCounterState m Q hm (by omega) reduced
    let seed : Fin m := ⟨0,hm⟩
    let physical := 1 + ∑ i, 1/(4*symmetricSection R weak reduced i)
    let estimate := fun a : Fin P × Fin Q =>
      1 + (if a.1.val = 0 then 0 else (R-1)/4) + (m : ℝ)/4 +
        (m : ℝ)*aeEstimate Q a.2/12
    let ε := 1/(K : ℝ)
    QueryCount (countedAECircuit P (QFTMatrix m) seed) +
        QueryCount (countedAECircuit Q (QFTMatrix m) seed) = (P-1)+(Q-1) ∧
      2/3 ≤ stripJointMass ψ φ (fun a =>
        |estimate (a.1.1,a.2.1) - physical| ≤ ε*physical ∧
          |1/estimate (a.1.1,a.2.1) - 1/physical| ≤ ε*(1/physical)) := by
  classical
  dsimp only
  let P := 4*(Nat.sqrt m+1)
  let Q := 16*K
  have hP : 2 ≤ P := by dsimp [P]; omega
  have hQ : 2 ≤ Q := by dsimp [Q]; omega
  let ψ := stripCounterState m P hm (by omega) weak
  let φ := stripCounterState m Q hm (by omega) reduced
  let S := Finset.univ.filter fun i => weak i = true
  let c := S.card
  let weakOK := fun a : Fin P × (Bool × Fin m) => (if a.1.val = 0 then 0 else 1) = c
  let physical := 1 + ∑ i, 1/(4*symmetricSection R weak reduced i)
  let estimate := fun z : Fin Q => 1 + (c : ℝ)*(R-1)/4 + (m : ℝ)/4 +
      (m : ℝ)*aeEstimate Q z/12
  let ε := 1/(K : ℝ)
  let denseOK := fun b : Fin Q × (Bool × Fin m) =>
    |estimate b.1 - physical| ≤ ε*physical ∧
      |1/estimate b.1 - 1/physical| ≤ ε*(1/physical)
  obtain ⟨costP, empty, nonempty⟩ := strip_paid_weak_detection m hm weak
  obtain ⟨costQ, dense⟩ := strip_paid_relative_known_count m K hm hK R hR weak reduced
    disjoint c rfl
  have normψ := stripCounterState_normalized m P hm hP weak
  have total : ∑ a, BornProb ψ a = 1 := normψ
  have weakMass : (15/16 : ℝ) ≤ MeasureProb ψ (Finset.univ.filter weakOK) := by
    by_cases hc : c = 0
    · have allFalse (i : Fin m) : weak i = false := by
        cases hi : weak i
        · rfl
        · have pos : 0 < c := Finset.card_pos.mpr ⟨i, by simp [S, hi]⟩
          omega
      have hit := empty allFalse
      change MeasureProb ψ _ = 1 at hit
      have evt : (Finset.univ.filter weakOK) = Finset.univ.filter
          (fun a : Fin P × (Bool × Fin m) => a.1.val = 0) := by
        ext a
        simp [weakOK, hc]
      rw [evt]
      rw [Finset.filter_congr_decidable] at hit
      rw [hit]
      norm_num
    · have hc1 : c = 1 := by change c ≤ 1 at single; omega
      have present : ∃ i, weak i = true := by
        obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega : 0 < c)
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      have miss := nonempty present
      change MeasureProb ψ _ ≤ 1/16 at miss
      have sum : MeasureProb ψ (Finset.univ.filter weakOK) +
          MeasureProb ψ (Finset.univ.filter (fun a => a.1.val = 0)) = 1 := by
        rw [← total]
        simp only [MeasureProb, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : a.1 = 0 <;> simp [weakOK, hc1, h]
      have ms : MeasureProb ψ (Finset.univ.filter (fun a => a.1.val = 0)) ≤ 1/16 := by
        convert miss using 2
      linarith
  have denseMass : 8/Real.pi^2 ≤ MeasureProb φ (Finset.univ.filter denseOK) := by
    convert dense using 2
    congr
  have prod := stripJointMass_inter ψ φ weakOK denseOK
  refine ⟨congrArg₂ (·+·) costP costQ, ?_⟩
  calc
    (2 : ℝ)/3 ≤ (15/16)*(8/Real.pi^2) := by
      have hp : 0 < Real.pi^2 := by positivity
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hp).2
      nlinarith [Real.pi_lt_d2, mul_nonneg Real.pi_pos.le
        (sub_nonneg.mpr Real.pi_lt_d2.le)]
    _ ≤ MeasureProb ψ (Finset.univ.filter weakOK) *
          MeasureProb φ (Finset.univ.filter denseOK) :=
      mul_le_mul weakMass denseMass (by positivity) (by linarith)
    _ = _ := prod
    _ ≤ _ := by
      unfold stripJointMass
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        have hpair := (Finset.mem_filter.mp ha).2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcost : (if a.1.1.val = 0 then 0 else (R-1)/4) = (c : ℝ)*(R-1)/4 := by
          change (if a.1.1.val = 0 then 0 else 1) = c at hpair
          by_cases hz : a.1.1.val = 0
          · simp only [hz, ite_true] at hpair
            simp [hz, ← hpair]
          · simp only [hz, ite_false] at hpair
            simp [hz, ← hpair]
        rw [hcost]
        exact (Finset.mem_filter.mp ha).2.2
      · intro a _ _
        exact mul_nonneg (bornProb_nonneg _ _) (bornProb_nonneg _ _)

/-- The raw-query workspace holds the logical state, an edge address, and
a register of exactly `b` answer bits. -/
abbrev StripRawWorkspace (I Address : Type*) (b : ℕ) := I × (Address × (Fin b → Bool))

/-- XOR the word returned at the physical edge address into the answer register. -/
@[expose] def stripRawFlip {I Address : Type*} {b : ℕ} (raw : Address → Fin b → Bool)
    (x : StripRawWorkspace I Address b) : StripRawWorkspace I Address b :=
  (x.1, x.2.1, fun k => x.2.2 k ^^ raw x.2.1 k)

/-- Two calls at the same address restore all answer bits. -/
theorem strip_raw_flip_involutive {I Address : Type*} {b : ℕ}
    (raw : Address → Fin b → Bool) :
    Function.Involutive (stripRawFlip (I := I) raw) := by
  rintro ⟨i, a, w⟩
  change (i, a, fun k => (w k ^^ raw a k) ^^ raw a k) = (i, a, w)
  congr 2
  funext k
  cases w k <;> cases raw a k <;> rfl

/-- Reversibly select the physical edge associated with the logical address. -/
@[expose] def stripRawSelect {I Address : Type*} [DecidableEq Address] {b : ℕ}
    (idle : Address) (address : I → Address)
    (x : StripRawWorkspace I Address b) : StripRawWorkspace I Address b :=
  (x.1, Equiv.swap idle (address x.1) x.2.1, x.2.2)

/-- The selected address can be erased by applying the same permutation. -/
theorem strip_raw_select_involutive {I Address : Type*} [DecidableEq Address] {b : ℕ}
    (idle : Address) (address : I → Address) :
    Function.Involutive (stripRawSelect (b := b) idle address) := by
  rintro ⟨i,a,w⟩
  simp [stripRawSelect]

section Raw
variable {I Address : Type*} [Fintype I] [DecidableEq I]
  [Fintype Address] [DecidableEq Address] {b : ℕ}

/-- Replace a logical query by address selection, an XOR edge query, the
controlled predicate on the returned word, and both inverse operations. -/
@[expose] noncomputable def stripRawWord (idle : Address) (address : I → Address)
    (marked : I → (Fin b → Bool) → Bool) :
    Circuit I → Circuit (StripRawWorkspace I Address b)
  | [] => []
  | .gate U :: rest => .gate (TensorGate U 1) :: stripRawWord idle address marked rest
  | .query :: rest =>
    let select := permMatrix (stripRawSelect (b := b) idle address)
    .gate select :: .query :: .gate (PhaseOracle fun x => marked x.1 x.2.2) ::
      .query :: .gate select :: stripRawWord idle address marked rest

omit [Fintype I] [Fintype Address] in
/-- Resource counts come from the executed word. Every logical query pays
for two word XOR calls and three public macro gates. -/
theorem strip_raw_word_cost (idle : Address) (address : I → Address)
    (marked : I → (Fin b → Bool) → Bool) (C : Circuit I) :
    QueryCount (stripRawWord idle address marked C) = 2 * QueryCount C ∧
      GateCount (stripRawWord idle address marked C) = GateCount C + 3 * QueryCount C := by
  induction C with
  | nil => simp [stripRawWord]
  | cons step C ih =>
    cases step <;> simp [stripRawWord, ih] <;> omega

/-- The translation preserves unitary non-oracle gates. The only new
explicit gates are a reversible address swap and a Boolean phase. -/
theorem strip_raw_word_unitary (idle : Address) (address : I → Address)
    (marked : I → (Fin b → Bool) → Bool) (C : Circuit I) (unitary : IsUnitaryCircuit C) :
    IsUnitaryCircuit (stripRawWord idle address marked C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons step C ih =>
    cases step with
    | gate U =>
      obtain ⟨hU, hC⟩ := isUnitaryCircuit_gate U C |>.mp unitary
      simp only [stripRawWord, isUnitaryCircuit_gate]
      exact ⟨tensorGate_unitary hU (Submonoid.one_mem _), ih hC⟩
    | query =>
      have hC := (isUnitaryCircuit_query C).mp unitary
      have hsel := permMatrix_unitary (strip_raw_select_involutive (b := b) idle address)
      simp only [stripRawWord, isUnitaryCircuit_gate, isUnitaryCircuit_query]
      exact ⟨hsel, phaseOracle_unitary _, hsel, ih hC⟩

/-- The raw circuit implements the logical marking circuit on arbitrary
input amplitudes, returning both scratch registers to their initial states. -/
theorem strip_raw_word_run (idle : Address) (address : I → Address)
    (marked : I → (Fin b → Bool) → Bool) (raw : Address → Fin b → Bool)
    (C : Circuit I) (ψ : QState I) :
    let clean := Qatlib.Foundations.PureStateMath.Ket (idle, fun _ : Fin b => false)
    Run (permMatrix (stripRawFlip raw)) (stripRawWord idle address marked C)
        (TensorState ψ clean) =
      TensorState (Run (PhaseOracle fun i => marked i (raw (address i))) C ψ) clean := by
  dsimp only
  induction C generalizing ψ with
  | nil => rfl
  | cons step C ih =>
    cases step with
    | gate U =>
      simp only [stripRawWord, Run, applyGate_tensorGate, applyGate_one]
      exact ih _
    | query =>
      simp only [stripRawWord, Run]
      rw [← ih]
      congr 1
      funext x
      rw [applyGate_permMatrix (strip_raw_select_involutive idle address),
        applyGate_permMatrix (strip_raw_flip_involutive raw), applyGate_phaseOracle,
        applyGate_permMatrix (strip_raw_flip_involutive raw),
        applyGate_permMatrix (strip_raw_select_involutive idle address),
        strip_raw_flip_involutive raw, strip_raw_select_involutive idle address]
      rcases x with ⟨i,a,w⟩
      simp only [tensorState_apply, applyGate_phaseOracle, Qatlib.Foundations.PureStateMath.Ket]
      by_cases h : (a,w) = (idle, fun _ : Fin b => false)
      · rcases Prod.mk.inj h with ⟨ha,hw⟩
        subst a
        subst w
        simp [stripRawSelect, stripRawFlip]
      · simp [h]

end Raw

/-- A logical outcome set lifts to all scratch-register values, and its
probability is unchanged when the scratch registers finish in one basis state. -/
theorem strip_raw_word_measure {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J] (ψ : QState I) (idle : J)
    (event : I → Prop) [DecidablePred event] :
    MeasureProb (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket idle))
      (Finset.univ.filter (fun p : I × J => event p.1)) =
    MeasureProb ψ (Finset.univ.filter event) := by
  rw [show (Finset.univ.filter (fun p : I × J => event p.1)) =
      (Finset.univ.filter event) ×ˢ (Finset.univ : Finset J) by ext p; simp]
  rw [measureProb_tensorState_prod]
  have h : MeasureProb (Qatlib.Foundations.PureStateMath.Ket idle) Finset.univ = 1 :=
    normalized_ket idle
  rw [h, mul_one]

/-- Controlled section marking as a diagonal gate on the actual counter workspace. -/
theorem strip_controlled_phase_eq {m P : ℕ} (weak : Fin m → Bool) :
    stripControlledPhase P weak =
      PhaseOracle (fun x : Fin P × (Bool × Fin m) => x.2.1 && weak x.2.2) := by
  have ctrl (U : Matrix (Fin m) (Fin m) ℂ) (f g : Bool) (i j : Fin m) :
      Qatlib.Concepts.LocalMachine.LocalTransport.controlOracle U (f,i) (g,j) =
        if f = g then (if f then U else 1) i j else 0 := rfl
  ext ⟨i,f,j⟩ ⟨i',f',j'⟩
  simp only [stripControlledPhase, aeControlledGate, TensorGate, Matrix.kroneckerMap_apply,
    ctrl, PhaseOracle, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    cases f <;> cases f' <;> simp [hi, hj, Matrix.one_apply]

/-- The weak marker computes its bit from a word at a physical crossing.
The original XOR word is the only oracle used by the executed tape. -/
theorem strip_raw_counter_detection (m b : ℕ) (hm : 0 < m)
    (raw : StripCrossing m → Fin b → Bool) (mark : (Fin b → Bool) → Bool) :
    let P := 4*(Nat.sqrt m+1)
    let seed : Fin m := ⟨0,hm⟩
    let idle : StripCrossing m := (seed,false,false)
    let address := fun z : Fin P × (Bool × Fin m) => (z.2.2,false,false)
    let test := fun (z : Fin P × (Bool × Fin m)) word => z.2.1 && mark word
    let C := stripRawWord idle address test (countedAECircuit P (QFTMatrix m) seed)
    let ψ := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
      (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
        (Qatlib.Foundations.PureStateMath.Ket seed))
    let out := Run (permMatrix (stripRawFlip raw)) C
      (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (idle,fun _ : Fin b => false)))
    let weak := fun i => mark (raw (i,false,false))
    let zeroMass := MeasureProb out (Finset.univ.filter fun z => z.1.1.val = 0)
    QueryCount C = 2*(P-1) ∧ GateCount C = 8*(P-1)+3 ∧
      Normalized out ∧
      ((∀ i, weak i = false) → zeroMass = 1) ∧
      ((∃ i, weak i = true) → zeroMass ≤ 1/16) := by
  dsimp only
  let P := 4*(Nat.sqrt m+1)
  let seed : Fin m := ⟨0,hm⟩
  let idle : StripCrossing m := (seed,false,false)
  let address := fun z : Fin P × (Bool × Fin m) => (z.2.2,false,false)
  let test := fun (z : Fin P × (Bool × Fin m)) word => z.2.1 && mark word
  let C := countedAECircuit P (QFTMatrix m) seed
  let ψ := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
    (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
      (Qatlib.Foundations.PureStateMath.Ket seed))
  let clean := Qatlib.Foundations.PureStateMath.Ket (idle,fun _ : Fin b => false)
  let weak := fun i => mark (raw (i,false,false))
  have hP : 2 ≤ P := by dsimp [P]; omega
  have run := strip_raw_word_run idle address test raw C ψ
  change Run (permMatrix (stripRawFlip raw)) (stripRawWord idle address test C)
    (TensorState ψ clean) =
      TensorState (Run (PhaseOracle fun z : Fin P × (Bool × Fin m) => z.2.1 && weak z.2.2)
        C ψ) clean at run
  rw [← strip_controlled_phase_eq] at run
  rw [run]
  obtain ⟨nq, ng⟩ := strip_raw_word_cost idle address test C
  have ledger := prepared_ae_access_ledger P (by omega) (QFTMatrix m) seed
  change QueryCount C = P-1 ∧ GateCount C = 5*(P-1)+3 ∧ _ at ledger
  refine ⟨nq.trans (congrArg (2 * ·) ledger.1), ?_, ?_, ?_⟩
  · change GateCount (stripRawWord idle address test C) = _
    rw [ng, ledger.1, ledger.2.1]
    omega
  · exact normalized_tensorState (stripCounterState_normalized m P hm hP weak)
      (normalized_ket _)
  · have h := strip_raw_word_measure (Run (stripControlledPhase P weak) C ψ)
      (idle,fun _ : Fin b => false) (fun z => z.1.val = 0)
    rw [h]
    exact (strip_paid_weak_detection m hm weak).2

/-- Interpret a finite edge word as an unsigned little-endian integer. -/
@[expose] def stripWordNumerator {b : ℕ} (word : Fin b → Bool) : ℕ :=
  Fin.foldl b (fun n i => n + if word i then 2^i.val else 0) 0

/-- The common fixed-point denominator is public. The comparison against
one half is integer arithmetic on the actual returned word. -/
@[expose] def stripWordWeak {b : ℕ} (D : ℕ) (word : Fin b → Bool) : Bool :=
  decide (2 * stripWordNumerator word < D)

/-- The weight read by the physical energy model is the exact decoded value. -/
@[expose] noncomputable def stripWordWeight {b : ℕ} (D : ℕ) (word : Fin b → Bool) : ℝ :=
  (stripWordNumerator word : ℝ) / D

/-- The implemented fixed-point threshold equals the physical threshold. -/
theorem strip_word_weak_iff {b D : ℕ} (hD : 0 < D) (word : Fin b → Bool) :
    stripWordWeak D word = true ↔ stripWordWeight D word < 1/2 := by
  rw [stripWordWeak, decide_eq_true_eq, stripWordWeight, div_lt_iff₀ (Nat.cast_pos.mpr hD)]
  constructor
  · intro h
    have hh : (2 : ℝ) * stripWordNumerator word < D := by exact_mod_cast h
    linarith
  · intro h
    have hh : (2 : ℝ) * stripWordNumerator word < D := by linarith
    exact_mod_cast hh

/-- A classical pair of rational ports decoded from the actual counter value.
The formula contains no reference to the raw oracle or to an unobserved mark. -/
@[expose] def stripCoarseReadout (m R counter : ℕ) : ℚ × ℚ :=
  let S := (1 : ℚ) + (m : ℚ)/4 + (if counter = 0 then 0 else ((R : ℚ)-1)/4)
  let I := (7/6 : ℚ) * S
  (I, 1/I)

/-- A single fixed paid XOR tape gives both relative readouts simultaneously
on independently weighted good crossings, with at most one weak section.
Only public dimensions and the measured counter determine the answers. -/
theorem strip_asymmetric_coarse_raw (m b D R : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hR : 4 ≤ R) (raw : StripCrossing m → Fin b → Bool)
    (single : (Finset.univ.filter fun i => stripWordWeak D (raw (i,false,false)) = true).card ≤ 1)
    (weakExact : ∀ e : StripCrossing m, stripWordWeak D (raw (e.1,false,false)) = true →
      stripWordWeight D (raw e) = 1/(R : ℝ))
    (good : ∀ e : StripCrossing m, stripWordWeak D (raw (e.1,false,false)) = false →
      (3/4 : ℝ) ≤ stripWordWeight D (raw e) ∧ stripWordWeight D (raw e) ≤ 1)
    (pos : ∀ e, 0 < stripWordWeight D (raw e)) :
    let P := 4*(Nat.sqrt m+1)
    let seed : Fin m := ⟨0,hm⟩
    let idle : StripCrossing m := (seed,false,false)
    let address := fun z : Fin P × (Bool × Fin m) => (z.2.2,false,false)
    let test := fun (z : Fin P × (Bool × Fin m)) (word : Fin b → Bool) => z.2.1 && stripWordWeak D word
    let C := stripRawWord idle address test (countedAECircuit P (QFTMatrix m) seed)
    let ψ := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
      (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
        (Qatlib.Foundations.PureStateMath.Ket seed))
    let out := Run (permMatrix (stripRawFlip raw)) C
      (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (idle,fun _ : Fin b => false)))
    let I := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
    let event := fun z : StripRawWorkspace (Fin P × (Bool × Fin m)) (StripCrossing m) b =>
      let ports := stripCoarseReadout m R z.1.1.val
      |(ports.1 : ℝ) - I| ≤ I/6 ∧ |(ports.2 : ℝ) - 1/I| ≤ (1/I)/6
    (∀ e, stripWordWeak D (raw e) = true ↔ stripWordWeight D (raw e) < 1/2) ∧
    QueryCount C = 2*(P-1) ∧ GateCount C = 8*(P-1)+3 ∧
      (15/16 : ℝ) ≤ MeasureProb out (Finset.univ.filter event) := by
  classical
  dsimp only
  let P := 4*(Nat.sqrt m+1)
  let seed : Fin m := ⟨0,hm⟩
  let idle : StripCrossing m := (seed,false,false)
  let address := fun z : Fin P × (Bool × Fin m) => (z.2.2,false,false)
  let test := fun (z : Fin P × (Bool × Fin m)) (word : Fin b → Bool) => z.2.1 && stripWordWeak D word
  let C := stripRawWord idle address test (countedAECircuit P (QFTMatrix m) seed)
  let ψ := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
      (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
        (Qatlib.Foundations.PureStateMath.Ket seed))
  let out := Run (permMatrix (stripRawFlip raw)) C
      (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (idle,fun _ : Fin b => false)))
  let w := fun e => stripWordWeight D (raw e)
  let I := stripPortDrop (asymmetricStripSolve w pos)
  let weak := fun i => stripWordWeak D (raw (i,false,false))
  let S := Finset.univ.filter fun i => weak i = true
  let A := fun i => if weak i then 1/(R : ℝ) else 1
  have Rpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have Ra (i : Fin m) : 0 < A i := by dsimp [A]; split_ifs <;> positivity
  have Alo (e : StripCrossing m) : (3/4 : ℝ) * A e.1 ≤ w e := by
    rcases h : weak e.1 with _|_
    · simpa [A,h,w] using (good e h).1
    · simp only [A,h,ite_true,w,weakExact e h]
      linarith [one_div_pos.mpr Rpos]
  have Ahi (e : StripCrossing m) : w e ≤ A e.1 := by
    rcases h : weak e.1 with _|_
    · simpa [A,h,w] using (good e h).2
    · simp [A,h,w,weakExact e h]
  obtain ⟨_, _, _, lower, upper⟩ := asymmetric_strip_reference_ports A w Ra Alo Ahi
  obtain ⟨nq, ng, norm, empty, present⟩ := strip_raw_counter_detection m b hm raw (stripWordWeak D)
  refine ⟨fun e => (strip_word_weak_iff hD (raw e)), nq, ng, ?_⟩
  let Good : StripRawWorkspace (Fin P × (Bool × Fin m)) (StripCrossing m) b → Prop :=
    fun z => (if z.1.1.val = 0 then 0 else 1) = S.card
  have mass : (15/16 : ℝ) ≤ MeasureProb out (Finset.univ.filter Good) := by
    by_cases h : S.card = 0
    · have hweak (i : Fin m) : weak i = false := by
        cases hi : weak i
        · rfl
        · have c : 0 < S.card := Finset.card_pos.mpr ⟨i, by simp [S,hi]⟩
          omega
      have hmass := empty hweak
      change MeasureProb out (Finset.univ.filter fun z => z.1.1.val = 0) = 1 at hmass
      have evt : Finset.univ.filter Good =
          Finset.univ.filter (fun z : StripRawWorkspace (Fin P × (Bool × Fin m))
            (StripCrossing m) b => z.1.1.val = 0) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good, h]
        split_ifs <;> simp_all
      have goodMass : MeasureProb out (Finset.univ.filter Good) = 1 := by
        rw [evt]
        convert hmass using 2
      rw [goodMass]
      norm_num
    · have hcard : S.card = 1 := by change S.card ≤ 1 at single; omega
      obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      have hmass := present ⟨i,(Finset.mem_filter.mp hi).2⟩
      change MeasureProb out (Finset.univ.filter fun z => z.1.1.val = 0) ≤ 1/16 at hmass
      have sum : (∑ z, BornProb out z) = 1 := norm
      have part : MeasureProb out (Finset.univ.filter Good) +
          MeasureProb out (Finset.univ.filter fun z => z.1.1.val = 0) = 1 := by
        rw [← sum]
        simp only [MeasureProb, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        simp only [Good, hcard]
        split_ifs <;> simp_all
      linarith
  refine mass.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => bornProb_nonneg _ z))
  intro z hz
  have hc : (if z.1.1.val = 0 then 0 else 1) = S.card := (Finset.mem_filter.mp hz).2
  have scale : 1 + (∑ i, 1/(4*A i)) =
      1 + (m : ℝ)/4 + (if z.1.1.val = 0 then 0 else ((R : ℝ)-1)/4) := by
    have terms (i : Fin m) : 1/(4*A i) =
        1/4 + if weak i = true then ((R : ℝ)-1)/4 else 0 := by
      cases h : weak i <;> simp [A,h]
      field_simp [Rpos.ne']
      ring
    simp only [terms, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter]
    change 1 + ((m : ℝ) * (1/4) + (S.card : ℝ) * _) = _
    rw [← hc]
    split_ifs <;> norm_num <;> ring
  have hs : 0 < 1 + ∑ i, 1/(4*A i) :=
    add_pos_of_pos_of_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity [Ra i])
  have decode := asymmetric_strip_reference_decoder _ I hs lower upper
  rw [scale] at decode
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
  change |((stripCoarseReadout m R z.1.1.val).1 : ℝ) - I| ≤ I/6 ∧
    |((stripCoarseReadout m R z.1.1.val).2 : ℝ) - 1/I| ≤ (1/I)/6
  by_cases hz : z.1.1.val = 0 <;> simpa [stripCoarseReadout,hz,div_eq_mul_inv,mul_comm] using decode

/-- Build a charged raw-edge amplitude-estimation tape for an arbitrary
public word predicate and public counter dimension. -/
@[expose] noncomputable def stripRawCounterTape (m P b : ℕ) (hm : 0 < m)
    (mark : (Fin b → Bool) → Bool) :
    Circuit (StripRawWorkspace (Fin P × (Bool × Fin m)) (StripCrossing m) b) :=
  stripRawWord (⟨0,hm⟩,false,false) (fun z => (z.2.2,false,false))
    (fun z word => z.2.1 && mark word) (countedAECircuit P (QFTMatrix m) ⟨0,hm⟩)

/-- The output is the execution of that tape against the original XOR
oracle, with both scratch registers initially clean. -/
@[expose] noncomputable def stripRawCounterOutput (m P b : ℕ) (hm : 0 < m) (hP : 0 < P)
    (mark : (Fin b → Bool) → Bool) (raw : StripCrossing m → Fin b → Bool) :
    QState (StripRawWorkspace (Fin P × (Bool × Fin m)) (StripCrossing m) b) :=
  let seed : Fin m := ⟨0,hm⟩
  let init := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0,hP⟩ : Fin P))
    (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
      (Qatlib.Foundations.PureStateMath.Ket seed))
  Run (permMatrix (stripRawFlip raw)) (stripRawCounterTape m P b hm mark)
    (TensorState init (Qatlib.Foundations.PureStateMath.Ket ((seed,false,false),fun _ : Fin b => false)))

/-- Exact amplitude and query ledger for the raw implementation of any
counter built from the chosen predicate of the actual edge word. -/
theorem strip_raw_counter_lift (m P b : ℕ) (hm : 0 < m) (hP : 0 < P)
    (mark : (Fin b → Bool) → Bool) (raw : StripCrossing m → Fin b → Bool) :
    QueryCount (stripRawCounterTape m P b hm mark) = 2*(P-1) ∧
    stripRawCounterOutput m P b hm hP mark raw =
      TensorState (stripCounterState m P hm hP (fun i => mark (raw (i,false,false))))
        (Qatlib.Foundations.PureStateMath.Ket (((⟨0,hm⟩ : Fin m),false,false),fun _ : Fin b => false)) := by
  let seed : Fin m := ⟨0,hm⟩
  let A := QFTMatrix m
  let idle : StripCrossing m := (seed,false,false)
  let address := fun z : Fin P × (Bool × Fin m) => (z.2.2,false,false)
  let test := fun (z : Fin P × (Bool × Fin m)) (word : Fin b → Bool) => z.2.1 && mark word
  let C := countedAECircuit P A seed
  have hc := (strip_raw_word_cost idle address test C).1
  have ledger := (prepared_ae_access_ledger P hP A seed).1
  refine ⟨hc.trans (congrArg (2*·) ledger), ?_⟩
  let init := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0,hP⟩ : Fin P))
    (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
      (Qatlib.Foundations.PureStateMath.Ket seed))
  have run := strip_raw_word_run idle address test raw C init
  let weak := fun i : Fin m => mark (raw (i,false,false))
  let clean := Qatlib.Foundations.PureStateMath.Ket (idle,fun _ : Fin b => false)
  change _ = TensorState (Run (PhaseOracle fun z : Fin P × (Bool × Fin m) =>
    z.2.1 && weak z.2.2) C init) clean at run
  rw [← strip_controlled_phase_eq] at run
  exact run

/-- Pairing independent counter outputs and observing the two logical
coordinates is unaffected by their clean scratch registers. -/
theorem strip_joint_scratch {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (ψ : QState I) (φ : QState J) (x₀ : X) (y₀ : Y)
    (event : I × J → Prop) [DecidablePred event] :
    stripJointMass (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket x₀))
      (TensorState φ (Qatlib.Foundations.PureStateMath.Ket y₀)) (fun z => event (z.1.1,z.2.1)) =
        stripJointMass ψ φ event := by
  simp only [stripJointMass, Finset.sum_filter, Fintype.sum_prod_type, bornProb_tensorState,
    bornProb_ket]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single x₀]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single y₀]
    · simp only [ite_true, mul_one]
    · intro y _ hy
      simp [hy]
    · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- The fine-precision counter decoder uses only the two measured labels. -/
@[expose] noncomputable def stripFineSymmetricReadout (m Q : ℕ) (R : ℝ) (counter : ℕ)
    (z : Fin Q) : ℝ :=
  1 + (if counter = 0 then 0 else (R-1)/4) + (m : ℝ)/4 + (m : ℝ)*aeEstimate Q z/12

/-- On calibrated rail-symmetric inputs, both fine-precision counter
observations come from actual tapes querying the same raw word oracle. -/
theorem strip_symmetric_fine_raw (m b D K : ℕ) (hm : 0 < m) (hK : 0 < K)
    (R : ℝ) (hR : 1 ≤ R) (raw : StripCrossing m → Fin b → Bool)
    (weakMark reducedMark : (Fin b → Bool) → Bool)
    (disjoint : ∀ i, weakMark (raw (i,false,false)) = true → reducedMark (raw (i,false,false)) = false)
    (single : (Finset.univ.filter fun i => weakMark (raw (i,false,false)) = true).card ≤ 1)
    (pos : ∀ e, 0 < stripWordWeight D (raw e))
    (table : ∀ e, stripWordWeight D (raw e) =
      symmetricSection R (fun i => weakMark (raw (i,false,false)))
        (fun i => reducedMark (raw (i,false,false))) e.1) :
    let P := 4*(Nat.sqrt m+1)
    let Q := 16*K
    let out₁ := stripRawCounterOutput m P b hm (by omega) weakMark raw
    let out₂ := stripRawCounterOutput m Q b hm (by omega) reducedMark raw
    let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
    QueryCount (stripRawCounterTape m P b hm weakMark) +
        QueryCount (stripRawCounterTape m Q b hm reducedMark) = 2*(P-1)+2*(Q-1) ∧
      (2 : ℝ)/3 ≤ stripJointMass out₁ out₂ (fun z =>
        let I := stripFineSymmetricReadout m Q R z.1.1.1.val z.2.1.1
        |I-value| ≤ (1/(K : ℝ))*value ∧ |1/I-1/value| ≤ (1/(K : ℝ))*(1/value)) := by
  classical
  dsimp only
  let P := 4*(Nat.sqrt m+1)
  let Q := 16*K
  have hP : 0 < P := by dsimp [P]; omega
  have hQ : 0 < Q := by dsimp [Q]; omega
  let weak := fun i => weakMark (raw (i,false,false))
  let reduced := fun i => reducedMark (raw (i,false,false))
  let a := symmetricSection R weak reduced
  have pa (i : Fin m) : 0 < a i := by
    simp only [a,symmetricSection]
    split_ifs <;> positivity
  have port : stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos) =
      1 + ∑ i, 1/(4*a i) := by
    have eq : ∀ (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e),
        w = (fun e => a e.1) →
        stripPortDrop (asymmetricStripSolve w pw) = 1 + ∑ i, 1/(4*a i) := by
      rintro _ _ rfl
      exact asymmetric_strip_symmetric_port a pa
    exact eq _ pos (funext table)
  obtain ⟨q₁, out₁⟩ := strip_raw_counter_lift m P b hm hP weakMark raw
  obtain ⟨q₂, out₂⟩ := strip_raw_counter_lift m Q b hm hQ reducedMark raw
  refine ⟨congrArg₂ (·+·) q₁ q₂, ?_⟩
  rw [port, out₁, out₂]
  let accept := fun z : (Fin P × (Bool × Fin m)) × (Fin Q × (Bool × Fin m)) =>
    let value := 1 + ∑ i, 1/(4*a i)
    let I := stripFineSymmetricReadout m Q R z.1.1.val z.2.1
    |I-value| ≤ (1/(K : ℝ))*value ∧ |1/I-1/value| ≤ (1/(K : ℝ))*(1/value)
  have scramble := strip_joint_scratch (stripCounterState m P hm hP weak)
    (stripCounterState m Q hm hQ reduced) (((⟨0,hm⟩ : Fin m),false,false),fun _ : Fin b => false)
    (((⟨0,hm⟩ : Fin m),false,false),fun _ : Fin b => false) accept
  rw [scramble]
  have h := (strip_symmetric_joint_paid m K hm hK R hR weak reduced disjoint single).2
  refine h.trans_eq ?_
  unfold stripJointMass
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro z _
    rfl
  · intro z _
    rfl

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
