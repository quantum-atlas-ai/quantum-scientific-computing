module

public import Qatlib.Concepts.QueryComplexity.DegreeMethod.ClassicalQuery
public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.SymmetricStrip
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A classical query lower bound for a hidden weak section


Random seeds select ordinary adaptive oracle trees. The accounting is over
the addresses in the tree's actual execution on the no-weak-section input.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

open Qatlib.Concepts.QueryComplexity.DegreeMethod
open BoolQueryTree

/-- A one-location change is represented as a Boolean point oracle. -/
@[expose] def singleWeak {m : ℕ} (j i : Fin m) : Bool := decide (i = j)

/-- The addresses actually asked along a no-weak-section run. -/
@[expose] def stripBaselineAddresses {m : ℕ} {Y : Type*} :
    BoolQueryTree (Fin m) Y → Finset (Fin m)
  | .halt _ => ∅
  | .ask i f _ => insert i (stripBaselineAddresses f)

/-- Repeated addresses are charged in the executed run even though the set
of distinct addresses is smaller. -/
theorem stripBaselineAddresses_card {m : ℕ} {Y : Type*} (tree : BoolQueryTree (Fin m) Y) :
    (stripBaselineAddresses tree).card ≤ (Run (fun _ => false) tree).2 := by
  induction tree with
  | halt a => simp [stripBaselineAddresses, Run]
  | ask i f t ihF ihT =>
    simp only [stripBaselineAddresses, Run, Bool.false_eq_true, ite_false]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ihF 1)

/-- A mark outside the baseline trace leaves the entire execution unchanged. -/
theorem strip_unseen_weak {m : ℕ} {Y : Type*}
    (tree : BoolQueryTree (Fin m) Y) (j : Fin m) (unseen : j ∉ stripBaselineAddresses tree) :
    Run (singleWeak j) tree = Run (fun _ => false) tree := by
  induction tree with
  | halt a => rfl
  | ask i f t ihF ihT =>
    simp only [stripBaselineAddresses, Finset.mem_insert, not_or] at unseen
    have hij : i ≠ j := Ne.symm unseen.1
    simp [Run, singleWeak, hij, ihF unseen.2]

/-- Probability of an observed event for a finite random seed and a fixed
input oracle. Every seed runs its entire adaptive decision tree. -/
@[expose] noncomputable def stripAcceptance {m : ℕ} {Ω Y : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (tree : Ω → BoolQueryTree (Fin m) Y)
    (event : Y → Bool) (input : Fin m → Bool) : ℝ :=
  ∑ s, if event (Run input (tree s)).1 then weight s else 0

/-- Distinguishing every single weak section from the all-strong oracle
requires at least m/3 baseline queries at error at most one third. -/
theorem strip_randomized_discovery_lower {m : ℕ} {Ω Y : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (tree : Ω → BoolQueryTree (Fin m) Y) (event : Y → Bool) (T : ℕ)
    (budget : ∀ s, (Run (fun _ => false) (tree s)).2 ≤ T)
    (noWeak : stripAcceptance weight tree event (fun _ => false) ≤ 1/3)
    (oneWeak : ∀ j, 2/3 ≤ stripAcceptance weight tree event (singleWeak j)) :
    (m : ℝ) / 3 ≤ T := by
  have each (j : Fin m) :
      stripAcceptance weight tree event (singleWeak j) -
        stripAcceptance weight tree event (fun _ => false) ≤
      ∑ s, if j ∈ stripBaselineAddresses (tree s) then weight s else 0 := by
    unfold stripAcceptance
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s _
    by_cases hj : j ∈ stripBaselineAddresses (tree s)
    · rw [ite_eq_left hj]
      split <;> split <;> linarith [nonneg s]
    · rw [strip_unseen_weak (tree s) j hj, sub_self, ite_eq_right hj]
  have hmass : (∑ j : Fin m, ∑ s, if j ∈ stripBaselineAddresses (tree s)
      then weight s else 0) ≤ T := by
    rw [Finset.sum_comm]
    have eachSeed (s : Ω) :
        (∑ j : Fin m, if j ∈ stripBaselineAddresses (tree s) then weight s else 0) ≤
          (T : ℝ) * weight s := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (nonneg s)
      exact_mod_cast ((stripBaselineAddresses_card (tree s)).trans (budget s))
    exact (Finset.sum_le_sum (fun s _ => eachSeed s)).trans_eq
      (by rw [← Finset.mul_sum, total, mul_one])
  have hsum : (∑ _ : Fin m, (1/3 : ℝ)) ≤
      ∑ j : Fin m, ∑ s, if j ∈ stripBaselineAddresses (tree s) then weight s else 0 := by
    apply Finset.sum_le_sum
    intro j _
    linarith [each j, oneWeak j]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    using hsum.trans hmass

/-- A physical interval or relative-readout consumer can reuse the same
lower bound by decoding its real output with a public threshold. -/
theorem strip_randomized_threshold_lower {m : ℕ} {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (tree : Ω → BoolQueryTree (Fin m) ℝ) (T : ℕ)
    (budget : ∀ s, (Run (fun _ => false) (tree s)).2 ≤ T)
    (low : ℝ) (high : Fin m → ℝ) (ε threshold : ℝ)
    (lowBelow : (1+ε)*low ≤ threshold) (highAbove : ∀ j, threshold < (1-ε)*high j)
    (okLow : 2/3 ≤ ∑ s, if |(Run (fun _ => false) (tree s)).1 - low| ≤ ε*low then weight s else 0)
    (okHigh : ∀ j, 2/3 ≤ ∑ s,
      if |(Run (singleWeak j) (tree s)).1 - high j| ≤ ε*high j then weight s else 0) :
    (m : ℝ) / 3 ≤ T := by
  classical
  let decideRead := fun z : ℝ => decide (threshold < z)
  apply strip_randomized_discovery_lower weight nonneg total tree decideRead T budget
  · have split : (∑ s, if |(Run (fun _ => false) (tree s)).1 - low| ≤ ε*low then weight s else 0) +
        stripAcceptance weight tree decideRead (fun _ => false) ≤ 1 := by
      rw [stripAcceptance, ← Finset.sum_add_distrib, ← total]
      apply Finset.sum_le_sum
      intro s _
      by_cases h : |(Run (fun _ => false) (tree s)).1 - low| ≤ ε*low
      · have ht : ¬ threshold < (Run (fun _ => false) (tree s)).1 := by
          have hi := (abs_le.mp h).2
          linarith
        simp [h, decideRead, ht]
      · simp only [ite_eq_right h, zero_add]
        split <;> linarith [nonneg s]
    linarith
  · intro j
    refine (okHigh j).trans ?_
    unfold stripAcceptance
    apply Finset.sum_le_sum
    intro s _
    by_cases h : |(Run (singleWeak j) (tree s)).1 - high j| ≤ ε*high j
    · have ht : threshold < (Run (singleWeak j) (tree s)).1 := by
        have hi := (abs_le.mp h).1
        linarith [highAbove j]
      simp [h, decideRead, ht]
    · simp only [ite_eq_right h, decideRead, decide_eq_true_eq]
      split
      · exact nonneg s
      · exact le_rfl

/-- The calibrated symmetric resistance has a common no-weak value, and every
single weak section is separated by the same public threshold. -/
theorem strip_symmetric_visible {m : ℕ} (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R)
    (hε : ε ≤ 1/4) :
    let low : ℝ := 1 + (m : ℝ)/4
    let high : ℝ := low + (R-1)/4
    (1 + ε)*low ≤ 2*low ∧ 2*low < (1-ε)*high ∧
    (1 + ∑ i : Fin m, 1/(4*symmetricSection R (fun _ => false) (fun _ => false) i)) = low ∧
    (∀ j : Fin m, (1 + ∑ i, 1/(4*symmetricSection R (singleWeak j) (fun _ => false) i)) = high) := by
  dsimp only
  let low : ℝ := 1 + (m : ℝ)/4
  let high := low + (R-1)/4
  have hl : 0 < low := by dsimp [low]; positivity
  have vis : 3*low < high := by
    dsimp [low, high]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp : 0 < high := by linarith
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hε hl.le], ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (show (3/4 : ℝ) ≤ 1-ε by linarith) hp.le
    change 2*low < (1-ε)*high
    linarith
  · rw [symmetric_strip_count R (fun _ => false) (fun _ => false) (fun _ _ => rfl)]
    simp
  · intro j
    rw [symmetric_strip_count R (singleWeak j) (fun _ => false) (fun _ _ => rfl)]
    have singleton : (Finset.univ.filter fun i => singleWeak j i = true) = {j} := by
      ext i
      simp [singleWeak]
    rw [singleton]
    simp

/-- For the physical symmetric crossing strip, every bounded-error classical
resistance estimator has a linear worst-case raw query budget. -/
theorem strip_symmetric_classical_lower {m : ℕ} {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (tree : Ω → BoolQueryTree (Fin m) ℝ) (T : ℕ)
    (budget : ∀ s, (Run (fun _ => false) (tree s)).2 ≤ T)
    (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R) (hε : ε ≤ 1/4)
    (ok : ∀ weak : Fin m → Bool,
      (weak = (fun _ => false) ∨ ∃ j, weak = singleWeak j) →
      let resistance := 1 + ∑ i, 1/(4*symmetricSection R weak (fun _ => false) i)
      2/3 ≤ ∑ s, if |(Run weak (tree s)).1 - resistance| ≤ ε*resistance then weight s else 0) :
    (m : ℝ)/3 ≤ T := by
  obtain ⟨hl, hh, e₀, e₁⟩ := strip_symmetric_visible (m := m) R ε hR hε
  let low : ℝ := 1 + (m : ℝ)/4
  let high : ℝ := low + (R-1)/4
  refine strip_randomized_threshold_lower weight nonneg total tree T budget low (fun _ => high)
    ε (2*low) hl (fun _ => hh) ?_ ?_
  · have h := ok (fun _ => false) (Or.inl rfl)
    dsimp only at h
    rw [e₀] at h
    exact h
  · intro j
    have h := ok (singleWeak j) (Or.inr ⟨j, rfl⟩)
    dsimp only at h
    rw [e₁ j] at h
    exact h

/-- Read all entries of the supplied public address list and accumulate the
number of reduced sections. -/
@[expose] def stripScan {m : ℕ} : List (Fin m) → ℕ → BoolQueryTree (Fin m) ℕ
  | [], acc => .halt acc
  | i :: rest, acc => .ask i (stripScan rest acc) (stripScan rest (acc+1))

/-- An exact scan's output and cost come from its executed decision tree. -/
theorem strip_scan_run {m : ℕ} (bit : Fin m → Bool) (addresses : List (Fin m)) (acc : ℕ) :
    Run bit (stripScan addresses acc) =
      (acc + (addresses.filter bit).length, addresses.length) := by
  induction addresses generalizing acc with
  | nil => simp [stripScan, Run]
  | cons i rest ih =>
    cases hi : bit i
    · simp [stripScan, Run, hi, ih]
    · simp [stripScan, Run, hi, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Scanning the public section range returns the exact count in m raw calls. -/
theorem strip_scan_all (m : ℕ) (bit : Fin m → Bool) :
    Run bit (stripScan (List.finRange m) 0) =
      ((Finset.univ.filter fun i => bit i = true).card, m) := by
  rw [strip_scan_run, zero_add]
  have hc : ((Finset.univ.filter fun i : Fin m => bit i = true).card) =
      Multiset.countP (fun i : Fin m => bit i = true) (Finset.univ : Finset (Fin m)).val := by
    show Multiset.card (Finset.univ.filter fun i : Fin m => bit i = true).val = _
    rw [Finset.filter_val, ← Multiset.countP_eq_card_filter]
  rw [hc]
  rw [show (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) from rfl]
  rw [Multiset.coe_countP, List.countP_eq_length_filter]
  simp

/-- Scanning both selected fields recovers the two exact physical port values. -/
theorem strip_symmetric_scan_readouts (m : ℕ) (R : ℝ) (weak reduced : Fin m → Bool)
    (disjoint : ∀ i, weak i = true → reduced i = false) :
    let weakRead := Run weak (stripScan (List.finRange m) 0)
    let reducedRead := Run reduced (stripScan (List.finRange m) 0)
    let estimate := 1 + (m : ℝ)/4 + (reducedRead.1 : ℝ)/12 + (weakRead.1 : ℝ)*(R-1)/4
    let actual := 1 + ∑ i, 1/(4*symmetricSection R weak reduced i)
    weakRead.2 + reducedRead.2 = 2*m ∧ estimate = actual ∧ 1/estimate = 1/actual := by
  dsimp only
  rw [strip_scan_all, strip_scan_all, symmetric_strip_count R weak reduced disjoint]
  exact ⟨(two_mul m).symm, rfl, rfl⟩

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
