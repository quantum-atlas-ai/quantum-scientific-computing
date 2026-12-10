module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

Disjoint segment interiors may be eliminated independently. The corrections
to the retained rows add, and renaming a segment preserves its record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks

open scoped BigOperators
open SchurTrace RoundedSearch

noncomputable section

/-- The exact sequence of scalar pivots in a segment. -/
def eliminate {I : Type*} (pivots : List I) (record : Entries I) : Entries I :=
  pivots.foldl (fun a p => step p a) record

theorem eliminate_cons {I : Type*} (p : I) (ps : List I) (a : Entries I) :
    eliminate (p::ps) a = eliminate ps (step p a) := rfl

theorem eliminate_append {I : Type*} (a b : List I) (record : Entries I) :
    eliminate (a++b) record = eliminate b (eliminate a record) := List.foldl_append

/-- Every step uses only the pivot row, its column, and the old cell. -/
theorem step_keeps_cross_zero {I : Type*} (p i j : I) (record : Entries I)
    (off : record i p = 0 ∨ record p j = 0) :
    step p record i j = record i j := by
  rcases off with h | h <;> simp [step,schurEntry,h]

/-- A disjoint segment may share retained boundary cells with another
    segment. Its interior rows are unaffected if the interiors have no
    direct coupling in either direction. -/
theorem interiors_unchanged {I : Type*} (a b : List I) (record : Entries I)
    (noCross : ∀ p ∈ a, ∀ q ∈ b, record p q = 0 ∧ record q p = 0) :
    ∀ i j, i ∈ b ∨ j ∈ b → eliminate a record i j = record i j := by
  induction a generalizing record with
  | nil => intro i j _; rfl
  | cons p a ih =>
    have hs (i j : I) (hm : i ∈ b ∨ j ∈ b) : step p record i j = record i j := by
      apply step_keeps_cross_zero
      rcases hm with h | h
      · exact Or.inl (noCross p (List.mem_cons_self) i h).2
      · exact Or.inr (noCross p (List.mem_cons_self) j h).1
    have hn : ∀ p' ∈ a, ∀ q ∈ b, step p record p' q = 0 ∧ step p record q p' = 0 := by
      intro p' hp' q hq
      obtain ⟨h₀,h₁⟩ := noCross p' (List.mem_cons_of_mem _ hp') q hq
      exact ⟨(hs _ _ (.inr hq)).trans h₀, (hs _ _ (.inl hq)).trans h₁⟩
    intro i j hm
    rw [eliminate_cons, ih _ hn _ _ hm, hs _ _ hm]

/-- The correction to a retained cell depends only on data touching the
    eliminated interior. A disjoint block need not recompute it. -/
theorem correction_same {I : Type*} (ps : List I) (first second : Entries I)
    (agree : ∀ i j, i ∈ ps ∨ j ∈ ps → first i j = second i j) :
    ∀ i j, eliminate ps first i j-first i j = eliminate ps second i j-second i j := by
  induction ps generalizing first second with
  | nil => intro i j; simp [eliminate]
  | cons p ps ih =>
    have hcorr (i j : I) : step p first i j-first i j = step p second i j-second i j := by
      unfold step schurEntry
      rw [agree i p (.inr (List.mem_cons_self)), agree p j (.inl (List.mem_cons_self)),
        agree p p (.inr (List.mem_cons_self))]
      ring
    have ha (i j : I) (h : i ∈ ps ∨ j ∈ ps) : step p first i j = step p second i j := by
      rw [show step p first i j = first i j+(step p first i j-first i j) by ring,
        hcorr]
      have hm : i ∈ p::ps ∨ j ∈ p::ps := h.imp
        (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      rw [agree _ _ hm]
      ring
    intro i j
    have h := ih _ _ ha i j
    rw [eliminate_cons, eliminate_cons]
    calc
      _ = (eliminate ps (step p first) i j-step p first i j)+(step p first i j-first i j) := by ring
      _ = _ := by rw [h,hcorr]; ring

/-- Merge two independent interior records by adding the two corrections to
    the retained data. Each correction has the exact sequential semantics. -/
theorem segment_merge {I : Type*} (a b : List I) (record : Entries I) (i j : I)
    (noCross : ∀ p ∈ a, ∀ q ∈ b, record p q = 0 ∧ record q p = 0) :
    eliminate (a++b) record i j =
      eliminate a record i j + eliminate b record i j-record i j := by
  have he := correction_same b (eliminate a record) record
    (interiors_unchanged a b record noCross) i j
  rw [eliminate_append]
  calc
    _ = eliminate a record i j+(eliminate b (eliminate a record) i j-eliminate a record i j) := by ring
    _ = _ := by rw [he]; ring

/-- Relabel a repeated segment without changing the elimination recurrence. -/
def relabel {I J : Type*} (e : I ≃ J) (a : Entries I) : Entries J :=
  fun i j => a (e.symm i) (e.symm j)

theorem relabel_step {I J : Type*} (e : I ≃ J) (p : I) (a : Entries I) :
    step (e p) (relabel e a) = relabel e (step p a) := by
  funext i j
  simp only [step,relabel,Equiv.symm_apply_apply]

theorem relabel_segment {I J : Type*} (e : I ≃ J) (ps : List I) (a : Entries I) :
    eliminate (ps.map e) (relabel e a) = relabel e (eliminate ps a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,eliminate_cons,eliminate_cons,relabel_step,ih]

/-- Quadratic form evaluated only on the live physical interior. -/
def quadratic {I : Type*} (a : Entries I) (domain : Finset I) (x : I → ℝ) : ℝ :=
  ∑ i ∈ domain, ∑ j ∈ domain, a i j*x i*x j

/-- The diagonal inequality follows by testing the coordinate vector at
    the actual pivot. -/
theorem diagonal_of_coercive {I : Type*} [DecidableEq I] (a : Entries I) (domain : Finset I)
    (p : I) (hp : p ∈ domain)
    (coercive : ∀ x, (∑ i ∈ domain, (x i)^2) ≤ quadratic a domain x) :
    1 ≤ a p p := by
  have h := coercive (fun i => if i = p then (1 : ℝ) else 0)
  simpa [quadratic, apply_ite (fun z : ℝ => z^2), mul_ite, ite_mul, hp] using h

/-- Eliminating one physical pivot preserves the same lower bound. The
    trial lifted to the old active set attains the exact Schur quadratic. -/
theorem step_coercive {I : Type*} [DecidableEq I] (a : Entries I) (domain : Finset I)
    (p : I) (hp : p ∈ domain)
    (symmetric : ∀ i j, i ∈ domain → j ∈ domain → a i j = a j i)
    (coercive : ∀ x, (∑ i ∈ domain, (x i)^2) ≤ quadratic a domain x) :
    (∀ i j, i ∈ domain.erase p → j ∈ domain.erase p → step p a i j = step p a j i) ∧
    ∀ x, (∑ i ∈ domain.erase p, (x i)^2) ≤ quadratic (step p a) (domain.erase p) x := by
  have hdiag := diagonal_of_coercive a domain p hp coercive
  have hpos : 0 < a p p := by linarith
  let rest := domain.erase p
  have sub (i : I) (hi : i ∈ rest) : i ∈ domain := (Finset.mem_erase.mp hi).2
  constructor
  · intro i j hi hj
    unfold step schurEntry
    rw [symmetric i j (sub _ hi) (sub _ hj), symmetric i p (sub _ hi) hp,
      symmetric p j hp (sub _ hj)]
    ring
  · intro x
    let b := ∑ i ∈ rest, a p i*x i
    let t := -b/a p p
    let y := Function.update x p t
    have hy (i : I) (hi : i ∈ rest) : y i = x i :=
      Function.update_of_ne (Finset.mem_erase.mp hi).1 ..
    have hyp : y p = t := Function.update_self ..
    have pre : quadratic a domain y = quadratic a rest x+2*t*b+a p p*t^2 := by
      unfold quadratic
      rw [← Finset.sum_erase_add _ _ hp]
      have row (i : I) (hi : i ∈ rest) :
          (∑ j ∈ domain, a i j*y i*y j) =
            (∑ j ∈ rest, a i j*x i*x j)+t*(a p i*x i) := by
        rw [← Finset.sum_erase_add _ _ hp, hy _ hi, hyp, symmetric i p (sub _ hi) hp]
        have hr : (∑ j ∈ rest, a i j*x i*y j) = ∑ j ∈ rest, a i j*x i*x j :=
          Finset.sum_congr rfl fun j hj => by rw [hy _ hj]
        rw [hr]
        ring
      have rp : (∑ j ∈ domain, a p j*y p*y j) = t*b+a p p*t^2 := by
        rw [← Finset.sum_erase_add _ _ hp, hyp]
        have hr : (∑ j ∈ rest, a p j*t*y j) = t*b := by
          dsimp only [b]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => by rw [hy _ hj]; ring
        rw [hr]
        ring
      rw [rp, Finset.sum_congr rfl row, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp only [b]
      ring
    have post : quadratic (step p a) rest x = quadratic a rest x-b^2/(a p p) := by
      unfold quadratic
      simp only [step,schurEntry,sub_mul,Finset.sum_sub_distrib]
      have hc (i j : I) (hi : i ∈ rest) :
          a i p*a p j/(a p p)*x i*x j = (a p i*x i)/(a p p)*(a p j*x j) := by
        rw [symmetric i p (sub _ hi) hp]
        ring
      have hc₂ (i : I) (hi : i ∈ rest) :
          (∑ j ∈ rest, a i p*a p j/(a p p)*x i*x j) = (a p i*x i)/(a p p)*b := by
        dsimp only [b]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hc i j hi
      rw [Finset.sum_congr rfl hc₂, ← Finset.sum_mul, ← Finset.sum_div]
      dsimp only [b]
      ring
    have he : quadratic a domain y = quadratic (step p a) rest x := by
      rw [pre,post]
      dsimp only [t]
      field_simp
      ring
    have hs :
        (∑ i ∈ domain, (y i)^2) = (∑ i ∈ rest, (x i)^2)+t^2 := by
      rw [← Finset.sum_erase_add _ _ hp,hyp]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hy _ hi]
    have hx := coercive y
    rw [hs,he] at hx
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hx

/-- The entire active sequence inherits unit lower bounds directly from
    the initialized interior quadratic. -/
theorem trace_coercive {I : Type*} [DecidableEq I] (a : Entries I) (domain : Finset I)
    (pivot : ℕ → I) (depth : ℕ)
    (visits : ∀ t < depth, pivot t ∈ live pivot domain t)
    (symmetric : ∀ i j, i ∈ domain → j ∈ domain → a i j = a j i)
    (coercive : ∀ x, (∑ i ∈ domain, (x i)^2) ≤ quadratic a domain x) :
    ∀ t < depth, 1 ≤ exactTrace pivot a t (pivot t) (pivot t) := by
  have induct (t : ℕ) (ht : t ≤ depth) :
      (∀ i j, i ∈ live pivot domain t → j ∈ live pivot domain t →
        exactTrace pivot a t i j = exactTrace pivot a t j i) ∧
      ∀ x, (∑ i ∈ live pivot domain t, (x i)^2) ≤
        quadratic (exactTrace pivot a t) (live pivot domain t) x := by
    induction t with
    | zero => exact ⟨symmetric,coercive⟩
    | succ t ih =>
      obtain ⟨hs,hc⟩ := ih (by omega)
      exact step_coercive _ _ _ (visits t (by omega)) hs hc
  intro t ht
  exact diagonal_of_coercive _ _ _ (visits t ht) (induct t ht.le).2

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks
