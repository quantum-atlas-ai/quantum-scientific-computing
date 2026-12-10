module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedEnergy
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.ClassicalQuery
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Indistinguishable adaptive transcripts for hidden paired loads


The query cost is the cost of running the actual Boolean decision tree.
The conclusion here is for deterministic trees required to certify all inputs.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

open Qatlib.Concepts.QueryComplexity.DegreeMethod
open BoolQueryTree

/-- Inspect which addresses the tree actually uses for this oracle. -/
@[expose] def pairTrace {I Y : Type*} (oracle : I → Bool) : BoolQueryTree I Y → List I
  | .halt _ => []
  | .ask i f t => i :: if oracle i then pairTrace oracle t else pairTrace oracle f

/-- The raw-query count is the length of the executed address trace. -/
theorem pairTrace_length {I Y : Type*} (oracle : I → Bool) (tree : BoolQueryTree I Y) :
    (pairTrace oracle tree).length = (Run oracle tree).2 := by
  induction tree with
  | halt a => rfl
  | ask i f t ihF ihT =>
    cases h : oracle i <;> simp [pairTrace, Run, h, ihF, ihT]

/-- Two oracles agreeing on the executed trace yield the same output and
query count even when subsequent addresses are chosen adaptively. -/
theorem pairTrace_agree {I Y : Type*} (x y : I → Bool) (tree : BoolQueryTree I Y)
    (agree : ∀ i ∈ pairTrace x tree, x i = y i) : Run x tree = Run y tree := by
  induction tree with
  | halt a => rfl
  | ask i f t ihF ihT =>
    have same : x i = y i := agree i (by simp [pairTrace])
    cases h : x i
    · have inner : ∀ j ∈ pairTrace x f, x j = y j :=
        fun j hj => agree j (by simp [pairTrace, h, hj])
      simp [Run, h, ← same, ihF inner]
    · have inner : ∀ j ∈ pairTrace x t, x j = y j :=
        fun j hj => agree j (by simp [pairTrace, h, hj])
      simp [Run, h, ← same, ihT inner]

/-- For an input of weight H, if at least D unqueried zero bits remain, they
can be turned on together without changing any part of the execution. -/
theorem indistinguishable_pair_layers {n : ℕ} {Y : Type*}
    (tree : BoolQueryTree (Fin n) Y) (x : Fin n → Bool) (D : ℕ)
    (room : (Run x tree).2 + (Finset.univ.filter fun i => x i = true).card + D ≤ n) :
    ∃ y : Fin n → Bool,
      (Finset.univ.filter fun i => y i = true).card =
        (Finset.univ.filter fun i => x i = true).card + D ∧ Run y tree = Run x tree := by
  let marked := Finset.univ.filter fun i => x i = true
  let pressed := (pairTrace x tree).toFinset
  let unused := (Finset.univ : Finset (Fin n)) \ (pressed ∪ marked)
  have npress : pressed.card ≤ (Run x tree).2 :=
    (List.toFinset_card_le _).trans_eq (pairTrace_length x tree)
  have hunion : (pressed ∪ marked).card ≤ (Run x tree).2 + marked.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right npress _)
  have hunused : D ≤ unused.card := by
    simp only [unused, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    change (Run x tree).2 + marked.card + D ≤ n at room
    omega
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hunused
  let y : Fin n → Bool := fun i => x i || decide (i ∈ S)
  have hdisj : Disjoint marked S := by
    rw [Finset.disjoint_left]
    intro i hi hsi
    exact (Finset.mem_sdiff.mp (hS hsi)).2 (Finset.mem_union_right _ hi)
  refine ⟨y, ?_, (pairTrace_agree x y tree ?_).symm⟩
  · have e : (Finset.univ.filter fun i => y i = true) = marked ∪ S := by
      ext i
      simp [y, marked]
    rw [e, Finset.card_union_of_disjoint hdisj, hcard]
  · intro i hi
    have hnot : i ∉ S := by
      intro hsi
      apply (Finset.mem_sdiff.mp (hS hsi)).2
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr hi)
    simp [y, hnot]

/-- Deterministic bounded-width certificates for the two calibrated Hamming
layers must inspect more than the unmarked margin on every low-layer run. -/
theorem pair_deterministic_lower {n H D : ℕ}
    (tree : BoolQueryTree (Fin n) ℝ) (x : Fin n → Bool)
    (hx : (Finset.univ.filter fun i => x i = true).card = H)
    (h ε : ℝ) (hh : 0 < h) (hε : 0 < ε) (gap : 512 * ε / h^2 ≤ D)
    (physical : (Fin n → Bool) → ℝ)
    (quantized : ∀ y, |physical y -
      ((Finset.univ.filter fun i => y i = true).card : ℝ) * (h^2 / 128)| ≤ ε / 8)
    (correct : ∀ y, let w := (Finset.univ.filter fun i => y i = true).card
      w = H ∨ w = H + D → |(Run y tree).1 - physical y| ≤ ε) :
    n < (Run x tree).2 + H + D := by
  by_contra! room
  obtain ⟨y, hy, agree⟩ := indistinguishable_pair_layers tree x D (by simpa [hx] using room)
  rw [hx] at hy
  have hl := quantized x
  have hu := quantized y
  rw [hx] at hl
  rw [hy, Nat.cast_add] at hu
  have sep := calibrated_pair_separation h ε (physical x) (physical y) H D hh hε gap hl hu
  have lo := (abs_le.mp (correct x (Or.inl hx))).2
  have hi := (abs_le.mp (correct y (Or.inr hy))).1
  rw [agree] at hi
  linarith

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
