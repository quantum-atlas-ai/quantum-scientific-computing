module

public import QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The actual periodic strip, its four changed edges, and the reversible XOR access
used by both the classical decision tree and the quantum search.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle

open scoped BigOperators
open Real

/-- Modular coordinates on the physical two-dimensional mesh. -/
abbrev Vertex (n : ℕ) := ZMod n × ZMod n

/-- One oriented positive horizontal or vertical edge per site. -/
abbrev Edge (n : ℕ) := Bool × Vertex n

/-- The head of a positively oriented edge on the periodic mesh. -/
def head {n : ℕ} (e : Edge n) : Vertex n :=
  if e.1 then (e.2.1, e.2.2 + 1) else (e.2.1 + 1, e.2.2)

/-- The two core strips sit on opposite sides of the frozen center column. -/
def publicHeight {n : ℕ} (p : Vertex n) : Bool :=
  decide ((2 ≤ p.1.val ∧ p.1.val < n/4) ∨ (2 ≤ (-p.1).val ∧ (-p.1).val < n/4))

/-- The marked height is the public height with the selected center site raised. -/
def height {n : ℕ} (mark : Option (ZMod n)) (p : Vertex n) : Bool :=
  publicHeight p || decide (mark = some p.2 ∧ p.1 = 0)

/-- Reflection in the center column does not change any height, for any promised input. -/
theorem reflection_height {n : ℕ} (mark : Option (ZMod n)) (p : Vertex n) :
    height mark (-p.1,p.2) = height mark p := by
  simp [height, publicHeight, or_comm]

/-- The center column is dry in the public strip. -/
theorem public_center {n : ℕ} (y : ZMod n) : publicHeight (0,y) = false := by
  simp [publicHeight]

/-- Both adjacent columns are dry; only the exposed star changes on a singleton. -/
theorem public_adjacent {n : ℕ} (hn : 32 ≤ n) (y : ZMod n) :
    publicHeight (1,y) = false ∧ publicHeight (-1,y) = false := by
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have h2 : (-1 : ZMod n).val = n-1 := by
    cases n with
    | zero => omega
    | succ n => exact ZMod.val_neg_one n
  have hh : ¬ n-1 < n/4 := by omega
  simp [publicHeight, h1, h2, hh]

/-- A four-bit unsigned mobility numerator, with a fixed denominator eight. -/
abbrev Word := Fin 4 → Bool

/-- The register bits give numerators zero, one and eight for the three cubic values. -/
def encodeMobility (a b : Bool) : Word :=
  fun bit => if bit = 0 then a ^^ b else if bit = 3 then a && b else false

/-- The supplied raw XOR call returns the exact mobility word on the addressed grid edge. -/
def rawWord {n : ℕ} (mark : Option (ZMod n)) (e : Edge n) : Word :=
  encodeMobility (height mark e.2) (height mark (head e))

noncomputable section

/-- Decode the exact raw mobility as a real coefficient. -/
def decode (word : Word) : ℝ :=
  (if word 0 then 1/8 else 0) + (if word 3 then 1 else 0)

/-- The encoded and physical cubic mobility coincide on every pair of grid heights. -/
theorem decode_cubic (a b : Bool) :
    decode (encodeMobility a b) =
      cubicMobility (if a then 1 else 0) (if b then 1 else 0) := by
  cases a <;> cases b <;> norm_num [decode, encodeMobility, cubicMobility]

end

/-- One query changes the data word by bitwise XOR with the physical mobility word. -/
def xorCall {n : ℕ} (mark : Option (ZMod n)) (e : Edge n) (word : Word) : Word :=
  fun bit => word bit ^^ rawWord mark e bit

/-- The same raw gate implements its inverse on all data words. -/
theorem xorCall_involutive {n : ℕ} (mark : Option (ZMod n)) (e : Edge n) :
    Function.Involutive (xorCall mark e) := by
  intro w
  funext i
  unfold xorCall
  cases w i <;> cases rawWord mark e i <;> rfl

/-- The horizontal edge through the center at a given search row. -/
def candidate {n : ℕ} (y : ZMod n) : Edge n := (false,0,y)

/-- A closest horizontal query returns exactly the corresponding hidden row bit,
    including the empty input. Its other endpoint has public height zero. -/
theorem candidate_bit {n : ℕ} (hn : 32 ≤ n) (mark : Option (ZMod n)) (y : ZMod n) :
    rawWord mark (candidate y) 0 = decide (mark = some y) := by
  have hne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    simp [ZMod.val_one'' (show n ≠ 1 by omega)] at hv
  simp [rawWord, candidate, head, encodeMobility, height, public_center,
    (public_adjacent hn y).1, hne]

/-- The finite set of marked rows that can affect the selected raw grid edge. -/
def exposedRows {n : ℕ} (e : Edge n) : Finset (ZMod n) :=
  (if e.2.1 = 0 then {e.2.2} else ∅) ∪
    (if (head e).1 = 0 then {(head e).2} else ∅)

/-- A row changes the raw query only if one endpoint is on that row of the center column. -/
theorem rawWord_of_not_exposed {n : ℕ} (e : Edge n) (m : ZMod n)
    (h : m ∉ exposedRows e) :
    rawWord (some m) e = rawWord none e := by
  have contra (p : Vertex n) (hp : p = e.2 ∨ p = head e) :
      ¬ (m = p.2 ∧ p.1 = 0) := by
    rintro ⟨rfl, hx⟩
    apply h
    unfold exposedRows
    rcases hp with rfl | rfl
    · exact Finset.mem_union_left _ (by simp [hx])
    · exact Finset.mem_union_right _ (by simp [hx])
  simp [rawWord, height, contra e.2 (Or.inl rfl), contra (head e) (Or.inr rfl)]

/-- Each point query can touch at most two distinct candidate marks. -/
theorem exposedRows_card {n : ℕ} (e : Edge n) : (exposedRows e).card ≤ 2 := by
  unfold exposedRows
  split <;> split
  · calc
      _ ≤ ({(head e).2} : Finset (ZMod n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  · simp
  · simp
  · simp

/-- The adaptive lower bound on the explicit grid, measured in calls to raw edges. -/
theorem grid_classical_lower {n : ℕ} [NeZero n] {S : Type} [Fintype S]
    (trees : S → QueryTree (Edge n)) (weight : S → ℝ) (q : ℕ)
    (depth : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ m, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some m)) :
    n ≤ 4 * q := by
  have h := QueryTree.sharp_randomized_lower_bound exposedRows trees weight 2 q
    exposedRows_card depth nonneg total empty hit
  rw [ZMod.card] at h
  omega

noncomputable section

/-- The exact bilinear grid energy uses the decoded mobility of the same raw oracle. -/
def bilinear {n : ℕ} [NeZero n] (mark : Option (ZMod n))
    (u v : Vertex n → ℝ) : ℝ :=
  ∑ e : Edge n, decode (rawWord mark e) *
    ((n : ℝ) * (u e.2 - u (head e))) * ((n : ℝ) * (v e.2 - v (head e)))

/-- Odd potentials across the center of the physical strip. -/
def Odd {n : ℕ} (u : Vertex n → ℝ) : Prop :=
  ∀ p, u (-p.1,p.2) = -u p

/-- Reflection makes the full central column vanish. -/
theorem odd_center {n : ℕ} {u : Vertex n → ℝ} (hu : Odd u) (y : ZMod n) :
    u (0,y) = 0 := by
  have h := hu (0,y)
  simp only [neg_zero] at h
  linarith

/-- The physical contact is the gradient from one side of the central strip to the other. -/
def contactGradient {n : ℕ} (m : ZMod n) (u : Vertex n → ℝ) : ℝ :=
  (n : ℝ) * (u (-1,m) - u (1,m))

/-- The four actual positive-orientation addresses incident to the marked cell. -/
def star {n : ℕ} (m : ZMod n) : Finset (Edge n) :=
  {(false,0,m), (false,-1,m), (true,0,m), (true,0,m-1)}

/-- Characterize visibility exactly in the addressed periodic edge list. -/
theorem exposed_iff_star {n : ℕ} (e : Edge n) (m : ZMod n) :
    m ∈ exposedRows e ↔ e ∈ star m := by
  rcases e with ⟨b,x,y⟩
  cases b
  · simp only [exposedRows, head, Bool.false_eq_true, Finset.mem_union,
      star, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and, false_and,
      or_false]
    have h₀ : m ∈ (if x = 0 then {y} else ∅ : Finset (ZMod n)) ↔ x = 0 ∧ y = m := by
      split <;> simp_all [eq_comm]
    have h₁ : m ∈ (if x + 1 = 0 then {y} else ∅ : Finset (ZMod n)) ↔ x = -1 ∧ y = m := by
      have heq : x + 1 = 0 ↔ x = -1 := eq_neg_iff_add_eq_zero.symm
      by_cases hh : x + 1 = 0
      · simp [heq.mp hh, eq_comm]
      · have hne : x ≠ -1 := fun h => hh (heq.mpr h)
        simp [hh, hne]
    simp [h₀,h₁]
  · simp only [exposedRows, head, ite_true, Finset.mem_union, star, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, true_and]
    have h₀ : m ∈ (if x = 0 then {y} else ∅ : Finset (ZMod n)) ↔ x = 0 ∧ y = m := by
      split <;> simp_all [eq_comm]
    have h₁ : m ∈ (if x = 0 then {y+1} else ∅ : Finset (ZMod n)) ↔ x = 0 ∧ y = m-1 := by
      split
      · simp only [Finset.mem_singleton, true_and, *]
        exact eq_comm.trans eq_sub_iff_add_eq.symm
      · simp_all
    simp [h₀,h₁]

/-- The period separates neighboring sites in the admissible growth family. -/
theorem one_ne_zero_on_grid {n : ℕ} (hn : 32 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hc := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hc
  omega

/-- Every exposed endpoint produces the same changed word, so a classical raw
    edge query is equivalent to the actual two-outcome branch in the tree. -/
theorem rawWord_of_exposed {n : ℕ} (hn : 32 ≤ n) (e : Edge n) (m : ZMod n)
    (hm : m ∈ exposedRows e) : rawWord (some m) e = encodeMobility true false := by
  have hnz := one_ne_zero_on_grid hn
  have hneg : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr hnz
  have hprev : m - 1 ≠ m := fun h => hnz (sub_eq_self.mp h)
  have hnext : m + 1 ≠ m := by
    intro h
    apply hnz
    linear_combination h
  have hnext' : m ≠ m+1 := Ne.symm hnext
  have hprev' : m ≠ m-1 := Ne.symm hprev
  have hM := (exposed_iff_star e m).1 hm
  simp only [star, Finset.mem_insert, Finset.mem_singleton] at hM
  have hu : encodeMobility false true = encodeMobility true false := by
    funext i
    simp [encodeMobility]
  have hl := (public_adjacent hn m).2
  have hr := (public_adjacent hn m).1
  rcases hM with rfl | rfl | rfl | rfl
  · simp [rawWord, head, height, public_center, hr, hnz]
  · simp [rawWord, head, height, public_center, hl, hneg, hu]
  · simp [rawWord, head, height, public_center, hnext']
  · simp [rawWord, head, height, public_center, hprev', hu]

/-- The coarsened reply on this entire promised class determines the full exact
    mobility word using only the public unmarked value and the common change word. -/
theorem rawWord_reply {n : ℕ} (hn : 32 ≤ n) (e : Edge n) (m : ZMod n) :
    rawWord (some m) e =
      if m ∈ exposedRows e then encodeMobility true false else rawWord none e := by
  split
  · exact rawWord_of_exposed hn e m ‹_›
  · exact rawWord_of_not_exposed e m ‹_›

/-- Raising the marked site is exactly a four-edge rank-one perturbation on odd
    potentials, obtained by summing the original raw cubic edge energies. -/
theorem bilinear_contact {n : ℕ} [NeZero n] (hn : 32 ≤ n) (m : ZMod n)
    (u v : Vertex n → ℝ) (hu : Odd u) (hv : Odd v) :
    bilinear (some m) u v - bilinear none u v =
      (1/16 : ℝ) * contactGradient m u * contactGradient m v := by
  have hnz := one_ne_zero_on_grid hn
  have hneg : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr hnz
  have hprev : m - 1 ≠ m := fun h => hnz (sub_eq_self.mp h)
  have hnext : m + 1 ≠ m := by
    intro h
    apply hnz
    linear_combination h
  have hnext' : m ≠ m+1 := Ne.symm hnext
  have hprev' : m ≠ m-1 := Ne.symm hprev
  have hs₀ : publicHeight (0,m) = false := public_center m
  have hs₁ : publicHeight (1,m) = false := (public_adjacent hn m).1
  have hs₂ : publicHeight (-1,m) = false := (public_adjacent hn m).2
  let contribution (e : Edge n) :=
    decode (rawWord (some m) e) * ((n : ℝ) * (u e.2-u (head e))) *
      ((n : ℝ) * (v e.2-v (head e))) -
    decode (rawWord none e) * ((n : ℝ) * (u e.2-u (head e))) *
      ((n : ℝ) * (v e.2-v (head e)))
  have hsum : (∑ e : Edge n, contribution e) = ∑ e ∈ star m, contribution e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
    have hw := rawWord_of_not_exposed e m (fun h => hnot ((exposed_iff_star e m).1 h))
    dsimp only [contribution]
    rw [hw, sub_self]
  unfold bilinear
  rw [← Finset.sum_sub_distrib]
  change (∑ e : Edge n, contribution e) = _
  rw [hsum]
  unfold star
  rw [Finset.sum_insert (by simp [hnz]), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [hprev']), Finset.sum_singleton]
  have hpu := hu (1,m)
  have hpv := hv (1,m)
  have hu₀ : u (0,m) = 0 := odd_center hu m
  have hv₀ : v (0,m) = 0 := odd_center hv m
  have hu₁ : u (0,m+1) = 0 := odd_center hu (m+1)
  have hv₁ : v (0,m+1) = 0 := odd_center hv (m+1)
  have hu₂ : u (0,m-1) = 0 := odd_center hu (m-1)
  have hv₂ : v (0,m-1) = 0 := odd_center hv (m-1)
  simp [contribution, head, rawWord, height, encodeMobility, decode,
    hs₀, hs₁, hs₂, public_center, hnz, hneg, hnext', hprev',
    hu₀, hv₀, hu₁, hv₁, hu₂, hv₂, contactGradient]
  change u (-1,m) = -u (1,m) at hpu
  change v (-1,m) = -v (1,m) at hpv
  rw [hpu,hpv]
  ring

/-- Both endpoints of the queried candidate are dry in the unmarked instance. -/
theorem candidate_empty_decode {n : ℕ} (hn : 32 ≤ n) (m : ZMod n) :
    decode (rawWord none (candidate m)) = 0 := by
  simp [decode, rawWord, candidate, head, encodeMobility, height, public_center,
    (public_adjacent hn m).1]

/-- Identity of the changed row and its clean scratch after computing the raw
    mobility, applying a sign on bit zero and uncomputing. -/
theorem phase_compute_uncompute {n : ℕ} (hn : 32 ≤ n) (mark : Option (ZMod n))
    (y : ZMod n) (a : ℝ) :
    let input : Word := fun _ => false
    let computed := xorCall mark (candidate y) input
    (if computed 0 then -a else a, xorCall mark (candidate y) computed) =
      (if mark = some y then -a else a, input) := by
  dsimp only
  rw [xorCall_involutive mark (candidate y)]
  simp [xorCall, candidate_bit hn]

/-- A conservative allocation of concrete circuit primitives by logical operation.
    Each single-mark round issues two raw calls and the final verifier one. -/
inductive Gate
  | rawXor
  | bitPhase
  | hadamard
  | zeroPhase
  | measureRow
  deriving DecidableEq

/-- One search round computes the raw predicate, applies its sign, restores the
    work register, then performs the Hadamard conjugation of the zero phase. -/
def roundTrace (bits : ℕ) : List Gate :=
  [.rawXor, .bitPhase, .rawXor] ++ List.replicate bits .hadamard ++
    [.zeroPhase] ++ List.replicate bits .hadamard

/-- Preparation and final verification occur once for the whole search. -/
def searchTrace (bits rounds : ℕ) : List Gate :=
  List.replicate bits .hadamard ++ (List.replicate rounds (roundTrace bits)).flatten ++
    [.measureRow, .rawXor]

/-- The number of calls follows from counting actual raw XOR instructions. -/
theorem searchTrace_raw_count (bits rounds : ℕ) :
    (searchTrace bits rounds).count .rawXor = 2*rounds+1 := by
  have h (r : ℕ) :
      ((List.replicate r (roundTrace bits)).flatten).count .rawXor = 2*r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
      simp [roundTrace, List.count_append, List.count_replicate]
      omega
  unfold searchTrace
  rw [List.count_append, List.count_append, h]
  simp [List.count_replicate]

/-- All logical instructions are charged, including preparation, reflection and readout. -/
theorem searchTrace_length (bits rounds : ℕ) :
    (searchTrace bits rounds).length = bits + rounds*(4+2*bits) + 2 := by
  have h₀ : (roundTrace bits).length = 4+2*bits := by
    simp [roundTrace]
    omega
  have h (r : ℕ) :
      ((List.replicate r (roundTrace bits)).flatten).length = r*(4+2*bits) := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, h₀]
      exact Nat.add_comm _ _
  unfold searchTrace
  rw [List.length_append, List.length_append, h]
  simp only [List.length_replicate, List.length_cons, List.length_nil]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle
