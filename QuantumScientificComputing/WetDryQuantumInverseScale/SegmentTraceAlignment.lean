module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentMergeStability
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!

Exact alignment between the full Schur trace and its compact retained
coordinates. A seam may attach to either child boundary. It has no
coefficient on the previously eliminated rows or columns.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentTraceAlignment

open SchurTrace
open SchurBlocks (eliminate eliminate_cons eliminate_append)
open RoundedSearch (schurEntry)
open SegmentMergeStability (joinExact liftEntry view)
open SegmentGenerator (leftPort rightPort outside)

noncomputable section

/-- Restriction uses the same address for the row and column of a slot. -/
def restrictTo {I J : Type*} (a : Entries I) (addr : J → I) : Entries J :=
  fun i j => a (addr i) (addr j)

/-- A principal update commutes with restriction to the addresses
    that contain the pivot. This also works with unused slots. -/
theorem restrict_step {I J : Type*} (a : Entries I) (addr : J → I) (p : J) :
    restrictTo (step (addr p) a) addr = step p (restrictTo a addr) := rfl

/-- A compact trace equals the global trace on retained addresses
    whenever its pivot sequence maps to the global pivot sequence. -/
theorem restrict_eliminate {I J : Type*} (a : Entries I) (addr : J → I) (ps : List J) :
    restrictTo (eliminate (ps.map addr) a) addr = eliminate ps (restrictTo a addr) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,eliminate_cons,eliminate_cons,ih,restrict_step]

/-- A passive addition has zero coefficients touching all eliminated
    rows and columns. Its retained coefficients pass through exactly. -/
theorem eliminate_add_passive {I : Type*} (active passive : Entries I) (ps : List I)
    (h : ∀ i j, i ∈ ps ∨ j ∈ ps → passive i j = 0) :
    eliminate ps (active+passive) = eliminate ps active+passive := by
  have he := SchurBlocks.correction_same ps (active+passive) active (fun i j hm => by
    change active i j+passive i j = active i j
    rw [h i j hm,add_zero])
  funext i j
  have ha := he i j
  change eliminate ps (active+passive) i j-(active i j+passive i j) =
    eliminate ps active i j-active i j at ha
  change eliminate ps (active+passive) i j = eliminate ps active i j+passive i j
  linarith only [ha]

/-- A child update cannot create coefficients in rows or columns
    that were identically zero on that child. -/
theorem eliminate_preserves_zero {I : Type*} (a : Entries I) (ps : List I) (x : I)
    (h : ∀ y, a x y=0 ∧ a y x=0) :
    ∀ y, eliminate ps a x y=0 ∧ eliminate ps a y x=0 := by
  induction ps generalizing a with
  | nil => exact h
  | cons p ps ih =>
    rw [eliminate_cons]
    apply ih
    intro y
    exact ⟨by simp [step,schurEntry,(h y).1,(h p).1],
      by simp [step,schurEntry,(h y).2,(h p).2]⟩

/-- Eliminating the two child interiors in the full record adds their
    independent exact reductions and the still-active seam. -/
theorem disjoint_children {I : Type*} (l r seam : Entries I) (lp rp : List I)
    (hr : ∀ p ∈ lp, ∀ x, r p x=0 ∧ r x p=0)
    (hl : ∀ p ∈ rp, ∀ x, l p x=0 ∧ l x p=0)
    (hs : ∀ p ∈ lp++rp, ∀ x, seam p x=0 ∧ seam x p=0) :
    eliminate (lp++rp) (l+r+seam) = eliminate lp l+eliminate rp r+seam := by
  have hleft : ∀ i j, i ∈ lp ∨ j ∈ lp → (r+seam) i j=0 := by
    intro i j h
    change r i j+seam i j=0
    rcases h with h | h
    · rw [(hr i h j).1,(hs i (List.mem_append_left _ h) j).1,add_zero]
    · rw [(hr j h i).2,(hs j (List.mem_append_left _ h) i).2,add_zero]
  have hright : ∀ i j, i ∈ rp ∨ j ∈ rp → (eliminate lp l+seam) i j=0 := by
    intro i j h
    change eliminate lp l i j+seam i j=0
    rcases h with h | h
    · rw [(eliminate_preserves_zero l lp i (hl i h) j).1,
        (hs i (List.mem_append_right _ h) j).1,add_zero]
    · rw [(eliminate_preserves_zero l lp j (hl j h) i).2,
        (hs j (List.mem_append_right _ h) i).2,add_zero]
  rw [eliminate_append,add_assoc,eliminate_add_passive l (r+seam) lp hleft]
  rw [show eliminate lp l+(r+seam) = r+(eliminate lp l+seam) by abel]
  rw [eliminate_add_passive r _ rp hright]
  abel

/-- The actual six interface pivots see the same trace as a single
    global elimination that first processes both child interiors. -/
theorem compact_merge {I : Type*} (addr : Fin 15 → I) (l r seam : Entries I)
    (lp rp : List I) (left right : Entries (Fin 9))
    (hr : ∀ p ∈ lp, ∀ x, r p x=0 ∧ r x p=0)
    (hl : ∀ p ∈ rp, ∀ x, l p x=0 ∧ l x p=0)
    (hs : ∀ p ∈ lp++rp, ∀ x, seam p x=0 ∧ seam x p=0)
    (hleft : restrictTo (eliminate lp l) addr = liftEntry leftPort left)
    (hright : restrictTo (eliminate rp r) addr = liftEntry rightPort right) :
    restrictTo (eliminate ((lp++rp)++([3,4,5,6,7,8] : List (Fin 15)).map addr)
        (l+r+seam)) (addr ∘ outside) =
      view (eliminate [3,4,5,6,7,8] (joinExact left right (restrictTo seam addr))) outside := by
  have hjoined : restrictTo (eliminate lp l + eliminate rp r + seam) addr =
      joinExact left right (restrictTo seam addr) := by
    funext i j
    change restrictTo (eliminate lp l) addr i j + restrictTo (eliminate rp r) addr i j +
      restrictTo seam addr i j = _
    rw [hleft,hright]
    rfl
  rw [eliminate_append,disjoint_children l r seam lp rp hr hl hs]
  have hr := restrict_eliminate (eliminate lp l + eliminate rp r + seam) addr [3,4,5,6,7,8]
  rw [hjoined] at hr
  exact congrArg (fun a => view a outside) hr


/-- Pull back a global record to a table with explicitly unoccupied
    slots. No fallback physical address enters an empty slot. -/
def restrictOptional {I J : Type*} (a : Entries I) (addr : J → Option I) : Entries J :=
  fun i j => match addr i,addr j with
    | some x,some y => a x y
    | _,_ => 0

/-- Exact restriction commutes with physical pivots even when the
    compact table has padding between its addressed slots. -/
theorem restrictOptional_eliminate {I J : Type*} (a : Entries I)
    (addr : J → Option I) (pivotAddr : J → I) (ps : List J)
    (h : ∀ p ∈ ps, addr p=some (pivotAddr p)) :
    restrictOptional (eliminate (ps.map pivotAddr) a) addr =
      eliminate ps (restrictOptional a addr) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,eliminate_cons,eliminate_cons,ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    congr 1
    funext i j
    have hp := h p List.mem_cons_self
    cases hi : addr i <;> cases hj : addr j <;>
      simp [restrictOptional,hi,hj,step,schurEntry,hp]


/-- List elimination on the explicit public address order is the
    original physical trace used by the modal solve. -/
theorem eliminate_trace {I : Type*} (p : ℕ → I) (a : Entries I) (t : ℕ) :
    eliminate ((List.range t).map p) a = exactTrace p a t := by
  induction t with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ,List.map_append,eliminate_append,ih]
    rfl

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentTraceAlignment
