module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurEnvelope
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!

A nonsymmetric load/test record is obtained from a positive symmetric
extension by using different auxiliary labels for its rows and columns.
Its exact intermediate entries inherit a uniform bound along the
physical pivot order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.AugmentedTraceEnvelope

open scoped BigOperators
open SchurTrace (Entries exactTrace step live)
open SchurBlocks (quadratic)
open SegmentInitialization (augmented)
open SchurEnvelope (extension extension_positive trace_bound)

noncomputable section

/-- Restrict rows and columns independently. Both maps coincide on a
    physical pivot, so its exact trace is respected. -/
theorem asymmetric_trace {I J : Type*} (a : Entries J) (r c : I → J)
    (p : ℕ → I) (depth : ℕ) (h : ∀ t < depth, r (p t)=c (p t)) :
    ∀ i j, exactTrace p (fun i j => a (r i) (c j)) depth i j =
      exactTrace (fun t => r (p t)) a depth (r i) (c j) := by
  induction depth with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    intro i j
    have ha := ih (fun t ht => h t (by omega))
    simp only [exactTrace,step,ha,h d (by omega)]

private theorem live_inl {P H : Type*} [DecidableEq P] [DecidableEq H] [Fintype P] [Fintype H]
    (p : ℕ → P) (t : ℕ) (x : P) :
    (Sum.inl x : P ⊕ H) ∈ live (fun i => Sum.inl (p i)) Finset.univ t ↔
      x ∈ live p Finset.univ t := by
  induction t with
  | zero => simp [live]
  | succ t ih => simp [live,Finset.mem_erase,ne_eq,ih]

private theorem live_inr {P H : Type*} [DecidableEq P] [DecidableEq H] [Fintype P] [Fintype H]
    (p : ℕ → P) (t : ℕ) (x : H) :
    (Sum.inr x : P ⊕ H) ∈ live (fun i => Sum.inl (p i)) Finset.univ t := by
  induction t with
  | zero => simp [live]
  | succ t ih => exact Finset.mem_erase.mpr ⟨Sum.inr_ne_inl,ih⟩

/-- Put loads and observations in disjoint sets of auxiliary labels.
    The larger record is positive and every physical pivot retains its
    unit lower bound. The displayed envelope applies at every depth. -/
theorem physical_trace_bounded {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H]
    (a : Entries P) (load obs : H → P → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hsym : ∀ i j, a i j=a j i)
    (hdiag : ∀ i, a i i ≤ M)
    (hunit : ∀ x, (∑ i : P, (x i)^2) ≤ quadratic a Finset.univ x)
    (hload : ∀ i j, |load i j| ≤ L) (hobs : ∀ i j, |obs i j| ≤ L)
    (p : ℕ → P) (depth : ℕ)
    (visits : ∀ t < depth, p t ∈ live p Finset.univ t) :
    ∀ t ≤ depth, ∀ i j : P ⊕ H,
      i ∈ live (fun s => Sum.inl (p s)) Finset.univ t →
      j ∈ live (fun s => Sum.inl (p s)) Finset.univ t →
      |exactTrace (fun s => Sum.inl (p s)) (augmented a load obs 0) t i j| ≤
        max M (2*(Fintype.card P : ℝ)*((Fintype.card (H ⊕ H) : ℝ)+1)*L^2) := by
  let C : P → H ⊕ H → ℝ := fun i h =>
    h.elim (fun j => obs j i) (fun j => -load j i)
  let D : ℝ := 2*(Fintype.card P : ℝ)*((Fintype.card (H ⊕ H) : ℝ)+1)*L^2
  let A := extension a C D
  let η (row : Bool) (i : P ⊕ H) : P ⊕ (H ⊕ H) :=
    i.elim Sum.inl (fun j => .inr (if row then .inl j else .inr j))
  let large (t : ℕ) : P ⊕ (H ⊕ H) := .inl (p t)
  let small (t : ℕ) : P ⊕ H := .inl (p t)
  have hfit (i : P) (j : H ⊕ H) : |C i j| ≤ L := by
    cases j
    · exact hobs _ _
    · simpa [C,abs_neg] using hload _ i
  have hsym' (i j : P ⊕ (H ⊕ H)) (_hi : i ∈ Finset.univ) (_hj : j ∈ Finset.univ) :
      A i j=A j i := by
    rcases i with i|i <;> rcases j with j|j <;> simp only [A,extension]
    · exact hsym i j
    · by_cases h : i=j
      · subst j
        rfl
      · simp [h,Ne.symm h]
  have hdiag' (i : P ⊕ (H ⊕ H)) (_hi : i ∈ Finset.univ) : A i i ≤ max M D := by
    cases i with
    | inl x => exact (hdiag x).trans (le_max_left _ _)
    | inr x => simp [A,extension]
  have hext : ∀ x, 0 ≤ quadratic A Finset.univ x := extension_positive a C L hL hunit hfit
  have hlift (t : ℕ) (row : Bool) (i : P ⊕ H)
      (hi : i ∈ live small Finset.univ t) : η row i ∈ live large Finset.univ t := by
    cases i with
    | inl x => exact (live_inl p t x).2 ((live_inl p t x).1 hi)
    | inr x => exact live_inr p t _
  have hphys : (fun i j => A (.inl i) (.inl j)) = a := rfl
  have hp (t : ℕ) (ht : t < depth) : large t ∈ live large Finset.univ t ∧
      0 < exactTrace large A t (large t) (large t) := by
    refine ⟨(live_inl p t (p t)).2 (visits t ht),?_⟩
    have h := asymmetric_trace A (Sum.inl : P → P ⊕ (H ⊕ H)) Sum.inl p t (fun _ _ => rfl) (p t) (p t)
    rw [hphys] at h
    rw [← h]
    exact zero_lt_one.trans_le (SchurBlocks.trace_coercive a Finset.univ p depth visits
      (fun i j _ _ => hsym i j) hunit t ht)
  have htrace := trace_bound A Finset.univ large depth (max M D) (hM.trans (le_max_left _ _))
    hsym' hext hdiag' hp
  intro t ht i j hi hj
  have hallow : (fun i j => A (η true i) (η false j)) = augmented a load obs 0 := by
    funext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [A,C,η,extension,augmented]
  have he := asymmetric_trace A (η true) (η false) small t (fun _ _ => rfl) i j
  rw [hallow] at he
  rw [he]
  exact htrace t ht _ _ (hlift _ true _ hi) (hlift _ false _ hj)


/-- Eliminated rows and columns are identically zero throughout the
    later exact trace. This also covers the inactive entries in compact
    tables that still physically store an earlier pivot slot. -/
theorem trace_zero_of_removed {I : Type*} [DecidableEq I] [Fintype I]
    (p : ℕ → I) (a : Entries I) (t : ℕ)
    (hp : ∀ j < t, exactTrace p a j (p j) (p j) ≠ 0)
    (i : I) (hi : i ∉ live p Finset.univ t) :
    ∀ j, exactTrace p a t i j=0 ∧ exactTrace p a t j i=0 := by
  induction t with
  | zero => simp [live] at hi
  | succ t ih =>
    by_cases h : i=p t
    · subst i
      have hpos := hp t (Nat.lt_succ_self _)
      intro j
      simp only [exactTrace,step,RoundedSearch.schurEntry]
      constructor <;> (field_simp; simp)
    · have hno : i ∉ live p Finset.univ t := fun hn =>
        hi (Finset.mem_erase.mpr ⟨h,hn⟩)
      have hout := ih (fun r hr => hp r (hr.trans (Nat.lt_succ_self _))) hno
      intro j
      simp only [exactTrace,step,RoundedSearch.schurEntry,(hout j).1,(hout j).2,
        (hout (p t)).1,(hout (p t)).2,zero_mul,mul_zero,zero_div,sub_zero,and_self]

/-- The positive extension controls every stored cell, including
    entries outside the live coordinate set. -/
theorem physical_trace_bounded_all {P H : Type*} [Fintype P] [Fintype H]
    [DecidableEq P] [DecidableEq H]
    (a : Entries P) (load obs : H → P → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hsym : ∀ i j, a i j=a j i)
    (hdiag : ∀ i, a i i ≤ M)
    (hunit : ∀ x, (∑ i : P, (x i)^2) ≤ quadratic a Finset.univ x)
    (hload : ∀ i j, |load i j| ≤ L) (hobs : ∀ i j, |obs i j| ≤ L)
    (p : ℕ → P) (depth : ℕ)
    (visits : ∀ t < depth, p t ∈ live p Finset.univ t) :
    ∀ t ≤ depth, ∀ i j,
      |exactTrace (fun s => Sum.inl (p s)) (augmented a load obs 0) t i j| ≤
        max M (2*(Fintype.card P : ℝ)*((Fintype.card (H ⊕ H) : ℝ)+1)*L^2) := by
  intro t ht i j
  let q : ℕ → P ⊕ H := fun s => Sum.inl (p s)
  let A := augmented a load obs 0
  have hpos (v : ℕ) (hv : v < t) : exactTrace q A v (q v) (q v) ≠ 0 := by
    have h := ModalCoercivity.augmented_physical_trace a load obs 0 p v (p v) (p v)
    change exactTrace q A v (q v) (q v) = _ at h
    rw [h]
    exact (zero_lt_one.trans_le (SchurBlocks.trace_coercive a Finset.univ p depth visits
      (fun a b _ _ => hsym a b) hunit v (hv.trans_le ht))).ne'
  by_cases hi : i ∈ live q Finset.univ t
  · by_cases hj : j ∈ live q Finset.univ t
    · exact physical_trace_bounded a load obs L M hL hM hsym hdiag hunit hload hobs p depth visits t ht i j hi hj
    · rw [(trace_zero_of_removed q A t hpos j hj i).2,abs_zero]
      exact hM.trans (le_max_left _ _)
  · rw [(trace_zero_of_removed q A t hpos i hi j).1,abs_zero]
    exact hM.trans (le_max_left _ _)

end

end QuantumScientificComputing.WetDryQuantumInverseScale.AugmentedTraceEnvelope
