module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SignedBitArithmetic
public import QuantumScientificComputing.WetDryQuantumInverseScale.GridEndToEnd
public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization
import Mathlib.Tactic.NormNum

/-!

The public record emits one verified Boolean update per surviving cell and
a signed subtraction for the final difference. The classical preprocessing
cost is the length of this emitted tape.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.BitReadout

open scoped BigOperators
open BitArithmetic SignedBitArithmetic SchurTrace

/-- One pivot on an addressed record of actual signed bit words. -/
def cell {I : Type*} (p : I) (record : I → I → Word) (i j : I) : Run Word :=
  schur (record i j) (record i p) (record p j) (record p p)

/-- The order is public input to the circuit and is filtered to live cells. -/
def addresses {I : Type*} [DecidableEq I] (order : List I) (domain : Finset I) : List I :=
  order.filter fun i => decide (i ∈ domain)

theorem mem_addresses {I : Type*} [DecidableEq I] (order : List I) (domain : Finset I)
    (i : I) : i ∈ addresses order domain ↔ i ∈ order ∧ i ∈ domain := by
  simp [addresses]

/-- The tape carries all and only the updates of the addressed live cells. -/
def batch {I : Type*} [DecidableEq I] (order : List I) (p : I) (liveCells : Finset I)
    (record : I → I → Word) : Run (I → I → Word) :=
  let active := addresses order liveCells
  ⟨fun i j => if i ∈ active ∧ j ∈ active then (cell p record i j).value else record i j,
    active.flatMap (fun i => active.flatMap (fun j => (cell p record i j).tape))⟩

theorem batch_value {I : Type*} [DecidableEq I] (order : List I) (p i j : I) (domain : Finset I)
    (record : I → I → Word) (hi : i ∈ domain) (hj : j ∈ domain)
    (covers : ∀ a ∈ domain, a ∈ order) (hpos : 0 < evaluate (record p p)) :
    evaluate ((batch order p domain record).value i j) =
      integerStep p (fun a b => evaluate (record a b)) i j := by
  have hmi := (mem_addresses order domain i).2 ⟨covers i hi,hi⟩
  have hmj := (mem_addresses order domain j).2 ⟨covers j hj,hj⟩
  simp only [batch, hmi, hmj, and_self, ite_true, cell, integerStep]
  exact schur_correct _ _ _ _ hpos

private theorem flatMap_budget {α : Type*} (a : List α) (f : α → List Gate) (q : ℕ)
    (bound : ∀ x ∈ a, (f x).length ≤ q) :
    (a.flatMap f).length ≤ a.length*q := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have h₀ := bound x (List.mem_cons_self)
    have h₁ := ih fun y hy => bound y (List.mem_cons_of_mem _ hy)
    omega

theorem addresses_card {I : Type*} [DecidableEq I] (order : List I) (domain : Finset I)
    (nodup : order.Nodup) (covers : ∀ a ∈ domain, a ∈ order) :
    (addresses order domain).length = domain.card := by
  have h₀ : (addresses order domain).Nodup := nodup.filter _
  have h₁ : (addresses order domain).toFinset = domain := by
    ext a
    rw [List.mem_toFinset, mem_addresses]
    exact ⟨And.right, fun h => ⟨covers a h,h⟩⟩
  exact (List.toFinset_card_of_nodup h₀).symm.trans (congrArg Finset.card h₁)

/-- At most one checked scalar tape per live database cell. -/
theorem batch_cost {I : Type*} [DecidableEq I] (order : List I) (p : I) (domain : Finset I)
    (record : I → I → Word) (w : ℕ) (nodup : order.Nodup)
    (covers : ∀ a ∈ domain, a ∈ order)
    (widths : ∀ i j, (i = p ∨ i ∈ domain) → (j = p ∨ j ∈ domain) →
      (record i j).magnitude.length ≤ w) :
    (batch order p domain record).tape.length ≤ domain.card^2*schurBudget w := by
  let active := addresses order domain
  have hlen : active.length = domain.card := addresses_card order domain nodup covers
  have hc (i : I) (hi : i ∈ active) (j : I) (hj : j ∈ active) :
      (cell p record i j).tape.length ≤ schurBudget w := by
    have hmi := ((mem_addresses order domain i).1 hi).2
    have hmj := ((mem_addresses order domain j).1 hj).2
    exact schur_bounded _ _ _ _ w (widths _ _ (.inr hmi) (.inr hmj))
      (widths _ _ (.inr hmi) (.inl rfl)) (widths _ _ (.inl rfl) (.inr hmj))
      (widths _ _ (.inl rfl) (.inl rfl))
  have h := flatMap_budget active (fun i => active.flatMap (fun j => (cell p record i j).tape))
    (active.length*schurBudget w) (fun i hi => flatMap_budget active _ _ (hc i hi))
  change (active.flatMap (fun i => active.flatMap (fun j => (cell p record i j).tape))).length ≤ _
  simpa only [hlen, pow_two, Nat.mul_assoc] using h

private theorem live_subset {I : Type*} [DecidableEq I] (p : ℕ → I) (domain : Finset I) (t : ℕ) :
    live p domain t ⊆ domain := by
  induction t with
  | zero => exact Finset.Subset.rfl
  | succ t ih => exact (Finset.erase_subset _ _).trans ih

/-- Execute the prescribed public schedule, recording actual bits evaluated
    at each live pivot. Inactive cells are simply carried along. -/
def execute {I : Type*} [DecidableEq I] (order : List I) (pivot : ℕ → I) (domain : Finset I)
    (initial : I → I → Word) : ℕ → Run (I → I → Word)
  | 0 => empty initial
  | t+1 =>
    let prev := execute order pivot domain initial t
    let next := batch order (pivot t) (live pivot domain (t+1)) prev.value
    ⟨next.value,prev.tape++next.tape⟩

/-- Executing the circuit gives the integer Schur trace on all live cells. -/
theorem execute_correct {I : Type*} [DecidableEq I] (order : List I) (pivot : ℕ → I) (domain : Finset I)
    (initial : I → I → Word) (encoded : I → I → ℤ) (depth : ℕ)
    (input : ∀ i j, evaluate (initial i j) = encoded i j)
    (covers : ∀ a ∈ domain, a ∈ order)
    (valid : ∀ t < depth, pivot t ∈ live pivot domain t ∧
      0 < integerTrace pivot encoded t (pivot t) (pivot t)) :
    ∀ i j, i ∈ live pivot domain depth → j ∈ live pivot domain depth →
      evaluate ((execute order pivot domain initial depth).value i j) =
        integerTrace pivot encoded depth i j := by
  induction depth with
  | zero => exact fun i j _ _ => input i j
  | succ t ih =>
    intro i j hi hj
    have ht := ih (fun u hu => valid u (by omega))
    have ⟨hp,hn⟩ := valid t (by omega)
    let prev := (execute order pivot domain initial t).value
    have hpos : 0 < evaluate (prev (pivot t) (pivot t)) := by
      change 0 < evaluate ((execute order pivot domain initial t).value (pivot t) (pivot t))
      rw [ht _ _ hp hp]
      exact hn
    have ha : i ∈ live pivot domain t := (Finset.mem_erase.mp hi).2
    have hb : j ∈ live pivot domain t := (Finset.mem_erase.mp hj).2
    change evaluate ((batch order (pivot t) (live pivot domain (t+1)) prev).value i j) = _
    rw [batch_value order (pivot t) i j _ prev hi hj
      (fun a ha => covers a (live_subset pivot domain (t+1) ha)) hpos]
    simp only [integerStep, integerTrace, prev, ht _ _ ha hb, ht _ _ ha hp, ht _ _ hp hb, ht _ _ hp hp]

/-- Uniform worst-case cost in terms of actual live-set cardinalities and
    a bound on the actual signed input widths. -/
theorem execute_cost {I : Type*} [DecidableEq I] (order : List I) (pivot : ℕ → I) (domain : Finset I)
    (initial : I → I → Word) (depth w : ℕ) (nodup : order.Nodup)
    (covers : ∀ a ∈ domain, a ∈ order)
    (widths : ∀ t < depth, ∀ i j, (i = pivot t ∨ i ∈ live pivot domain (t+1)) →
      (j = pivot t ∨ j ∈ live pivot domain (t+1)) →
      ((execute order pivot domain initial t).value i j).magnitude.length ≤ w) :
    (execute order pivot domain initial depth).tape.length ≤
      (∑ t ∈ Finset.range depth, (live pivot domain (t+1)).card^2)*schurBudget w := by
  induction depth with
  | zero => simp [execute,empty]
  | succ t ih =>
    have ht := ih (fun u hu => widths u (by omega))
    have hb := batch_cost order (pivot t) (live pivot domain (t+1))
      (execute order pivot domain initial t).value w nodup
      (fun a ha => covers a (live_subset pivot domain (t+1) ha)) (widths t (by omega))
    change ((execute order pivot domain initial t).tape++
      (batch order (pivot t) (live pivot domain (t+1)) (execute order pivot domain initial t).value).tape).length ≤ _
    rw [List.length_append, Finset.sum_range_succ, Nat.add_mul]
    exact Nat.add_le_add ht hb

/-- Outputs include the integer subtraction on the very same bit tape. -/
def read {I : Type*} [DecidableEq I] (order : List I) (r : ReadoutRecord I) (initial : I → I → Word) :
    Run (Word × Word) :=
  let table := execute order r.pivot r.domain initial r.depth
  let a := table.value r.baseline.1 r.baseline.2
  let b := negate (table.value r.gap.1 r.gap.2)
  let out := SignedBitArithmetic.add a b.value
  ⟨(a,out.value),table.tape++b.tape++out.tape⟩

theorem read_correct {I : Type*} [DecidableEq I] (order : List I) (r : ReadoutRecord I) (initial : I → I → Word)
    (input : ∀ i j, evaluate (initial i j) = r.encoded i j)
    (covers : ∀ a ∈ r.domain, a ∈ order)
    (valid : ∀ t < r.depth, r.pivot t ∈ live r.pivot r.domain t ∧
      0 < integerTrace r.pivot r.encoded t (r.pivot t) (r.pivot t))
    (keep₀ : r.baseline.1 ∈ live r.pivot r.domain r.depth ∧
      r.baseline.2 ∈ live r.pivot r.domain r.depth)
    (keep₁ : r.gap.1 ∈ live r.pivot r.domain r.depth ∧
      r.gap.2 ∈ live r.pivot r.domain r.depth) :
    (evaluate (read order r initial).value.1, evaluate (read order r initial).value.2) = r.output := by
  have h := execute_correct order r.pivot r.domain initial r.encoded r.depth input covers valid
  simp only [read, SignedBitArithmetic.add_correct, negate_correct,
    h _ _ keep₀.1 keep₀.2, h _ _ keep₁.1 keep₁.2, ReadoutRecord.output, sub_eq_add_neg]

/-- Cost of the exact integer finishing arithmetic is paid together with the
    pivot replay. Output words are also included in the public width bound. -/
theorem read_cost {I : Type*} [DecidableEq I] (order : List I) (r : ReadoutRecord I)
    (initial : I → I → Word) (w : ℕ) (nodup : order.Nodup)
    (covers : ∀ a ∈ r.domain, a ∈ order)
    (widths : ∀ t < r.depth, ∀ i j, (i = r.pivot t ∨ i ∈ live r.pivot r.domain (t+1)) →
      (j = r.pivot t ∨ j ∈ live r.pivot r.domain (t+1)) →
      ((execute order r.pivot r.domain initial t).value i j).magnitude.length ≤ w)
    (width₀ : ((execute order r.pivot r.domain initial r.depth).value
      r.baseline.1 r.baseline.2).magnitude.length ≤ w)
    (width₁ : ((execute order r.pivot r.domain initial r.depth).value
      r.gap.1 r.gap.2).magnitude.length ≤ w) :
    (read order r initial).tape.length ≤
      (∑ t ∈ Finset.range r.depth, (live r.pivot r.domain (t+1)).card^2)*schurBudget w+
        (2+14*w) := by
  let table := execute order r.pivot r.domain initial r.depth
  let a := table.value r.baseline.1 r.baseline.2
  let b := negate (table.value r.gap.1 r.gap.2)
  let out := SignedBitArithmetic.add a b.value
  have he := execute_cost order r.pivot r.domain initial r.depth w nodup covers widths
  have hb : b.value.magnitude.length ≤ w := width₁
  have ha : a.magnitude.length ≤ w := width₀
  have ht := (SignedBitArithmetic.add_cost a b.value).2
  have ho : out.tape.length ≤ 1+14*w := ht.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (max_le ha hb)) 1)
  change (table.tape++b.tape++out.tape).length ≤ _
  rw [List.length_append,List.length_append]
  change table.tape.length+1+out.tape.length ≤ _
  exact (Nat.add_le_add (Nat.add_le_add_right he 1) ho).trans_eq (by omega)

open SegmentInitialization

/-- Initial public matrix and boundary/load labels of the actual record.
    The encoded words are the payload subsequently used by the bit replay. -/
def initializedRecord {I R : Type*}
    (operator : Entries I) (loads observe : R → I → ℝ) (offset : Entries R)
    (bits depth : ℕ) (pivot : ℕ → I ⊕ R) (domain : Finset (I ⊕ R)) (interior : Finset I)
    (initial : (I ⊕ R) → (I ⊕ R) → Word) (baseline gap : R × R) : ReadoutRecord (I ⊕ R) where
  bits := bits
  depth := depth
  pivot := pivot
  domain := domain
  interior := pivotDomain interior
  initial := augmented operator loads observe offset
  encoded := fun i j => evaluate (initial i j)
  baseline := (.inr baseline.1,.inr baseline.2)
  gap := (.inr gap.1,.inr gap.2)

/-- Ordinary matrix equations initialize the two exact readout values. Their
    relation to the augmented record is proved by expanding the cells. -/
noncomputable def initialized_equations {I R : Type*}
    (operator : Entries I) (loads observe : R → I → ℝ) (offset : Entries R)
    (bits depth : ℕ) (pivot : ℕ → I ⊕ R) (domain : Finset (I ⊕ R)) (interior : Finset I)
    (initial : (I ⊕ R) → (I ⊕ R) → Word) (baseline gap : R × R)
    (x₀ x₁ : I → ℝ) (J₀ J₁ : ℝ)
    (solve₀ : ∀ i ∈ interior, (∑ j ∈ interior, operator i j*x₀ j) = loads baseline.2 i)
    (solve₁ : ∀ i ∈ interior, (∑ j ∈ interior, operator i j*x₁ j) = loads gap.2 i)
    (observe₀ : offset baseline.1 baseline.2 + (∑ j ∈ interior, observe baseline.1 j*x₀ j) = J₀)
    (observe₁ : offset gap.1 gap.2 + (∑ j ∈ interior, observe gap.1 j*x₁ j) = J₀-J₁) :
    GridEndToEnd.ReadoutEquations
      (initializedRecord operator loads observe offset bits depth pivot domain interior initial baseline gap)
      J₀ J₁ where
  baseSolution := extend x₀
  gapSolution := extend x₁
  solve₀ := augmented_equation operator loads observe offset interior baseline.2 x₀ solve₀
  solve₁ := augmented_equation operator loads observe offset interior gap.2 x₁ solve₁
  baseline := (augmented_observation operator loads observe offset interior baseline.1 baseline.2 x₀).trans observe₀
  gap := (augmented_observation operator loads observe offset interior gap.1 gap.2 x₁).trans observe₁

end QuantumScientificComputing.WetDryQuantumInverseScale.BitReadout
