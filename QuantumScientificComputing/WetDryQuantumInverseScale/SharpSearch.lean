module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Randomized query lower bound for an empty input versus a single mark
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale

@[expose] public section

open scoped BigOperators

/-- A deterministic adaptive decision tree, branching on a null or changed reply. -/
inductive QueryTree (ι : Type)
  | leaf (answer : Bool)
  | node (address : ι) (zero one : QueryTree ι)

namespace QueryTree

variable {ι μ σ : Type} [DecidableEq μ]

/-- The worst-case number of queries along a branch. -/
def depth : QueryTree ι → ℕ
  | .leaf _ => 0
  | .node _ zero one => 1 + max zero.depth one.depth

/-- Run the tree against an empty input or a single mark. -/
def run (targets : ι → Finset μ) (mark : Option μ) : QueryTree ι → Bool
  | .leaf answer => answer
  | .node address zero one =>
      match mark with
      | none => zero.run targets none
      | some m => if m ∈ targets address then one.run targets mark else zero.run targets mark

/-- The single marks exposed by some query on the all-null transcript. -/
def scanned (targets : ι → Finset μ) : QueryTree ι → Finset μ
  | .leaf _ => ∅
  | .node address zero _ => targets address ∪ zero.scanned targets

/-- A mark outside the null transcript's scanned set leaves the answer unchanged. -/
theorem run_eq_empty_of_not_scanned (targets : ι → Finset μ) (m : μ) (t : QueryTree ι)
    (h : m ∉ t.scanned targets) : t.run targets (some m) = t.run targets none := by
  induction t with
  | leaf _ => rfl
  | node address zero _ ih _ =>
    simp only [scanned, Finset.mem_union, not_or] at h
    simpa [run, h.1] using ih h.2

/-- A tree of depth q exposes at most c*q marks if each address exposes at most c. -/
theorem card_scanned_le (targets : ι → Finset μ) (c : ℕ)
    (hc : ∀ a, (targets a).card ≤ c) (t : QueryTree ι) :
    (t.scanned targets).card ≤ c * t.depth := by
  induction t with
  | leaf _ => simp [scanned, depth]
  | node address zero one ih _ =>
    simp only [scanned, depth, Nat.mul_add, Nat.mul_one]
    exact (Finset.card_union_le _ _).trans <|
      Nat.add_le_add (hc address) (ih.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))

variable [Fintype μ] [Fintype σ]

/-- Acceptance probability for an explicit finite distribution over deterministic trees. -/
noncomputable def acceptance (targets : ι → Finset μ) (trees : σ → QueryTree ι)
    (weight : σ → ℝ) (mark : Option μ) : ℝ :=
  ∑ s, if (trees s).run targets mark then weight s else 0

/-- Two-thirds success on null and all singleton inputs requires at least n exposed slots per two. -/
theorem sharp_randomized_lower_bound (targets : ι → Finset μ) (trees : σ → QueryTree ι)
    (weight : σ → ℝ) (c q : ℕ) (hc : ∀ a, (targets a).card ≤ c)
    (hd : ∀ s, (trees s).depth ≤ q) (hw : ∀ s, 0 ≤ weight s)
    (hsum : ∑ s, weight s = 1)
    (hempty : acceptance targets trees weight none ≤ 1 / 3)
    (hmark : ∀ m, 2 / 3 ≤ acceptance targets trees weight (some m)) :
    Fintype.card μ ≤ 2 * (c * q) := by
  by_contra h
  let n : ℝ := Fintype.card μ
  let k : ℝ := (c * q : ℕ)
  let p := acceptance targets trees weight none
  have hnk : 2 * k < n := by
    dsimp [k, n]
    exact_mod_cast lt_of_not_ge h
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsumRows :
      (∑ m, acceptance targets trees weight (some m)) ≤ k + (n - k) * p := by
    unfold acceptance
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ s, (k * weight s + (n - k) *
            (if (trees s).run targets none then weight s else 0)) := by
        apply Finset.sum_le_sum
        intro s _
        let accepted : Finset μ := Finset.univ.filter
          (fun m => (trees s).run targets (some m) = true)
        have hcount :
            (∑ m : μ, if (trees s).run targets (some m) then weight s else 0) =
              (accepted.card : ℝ) * weight s := by
          rw [← Finset.sum_filter]
          simp [accepted, nsmul_eq_mul]
        rw [hcount]
        cases hrun : (trees s).run targets none with
        | false =>
          have hsub : accepted ⊆ (trees s).scanned targets := by
            intro m hm
            by_contra hout
            have ha := (Finset.mem_filter.mp hm).2
            rw [run_eq_empty_of_not_scanned targets m _ hout, hrun] at ha
            contradiction
          have hcard := (Finset.card_le_card hsub).trans <|
            (card_scanned_le targets c hc _).trans (Nat.mul_le_mul_left _ (hd s))
          have hcast : (accepted.card : ℝ) ≤ k := by
            dsimp only [k]
            exact_mod_cast hcard
          simpa [hrun] using mul_le_mul_of_nonneg_right hcast (hw s)
        | true =>
          have hcard : (accepted.card : ℝ) ≤ n := by
            dsimp only [n]
            exact_mod_cast (Finset.card_le_univ accepted)
          simp only [ite_true]
          calc
            _ ≤ n * weight s := mul_le_mul_of_nonneg_right hcard (hw s)
            _ = _ := by ring
      _ = _ := by
        dsimp only [p, acceptance]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]
  have hlarge : n * (2 / 3) ≤ ∑ m, acceptance targets trees weight (some m) := by
    simpa [n, nsmul_eq_mul] using Finset.sum_le_sum
      (fun m (_ : m ∈ (Finset.univ : Finset μ)) => hmark m)
  have hpd : (n - k) * p ≤ (n - k) * (1 / 3) :=
    mul_le_mul_of_nonneg_left hempty (by linarith)
  linarith

end QueryTree

end

end QuantumScientificComputing.WetDryQuantumInverseScale
