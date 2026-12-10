module

public import QuantumScientificComputing.WetDryQuantumInverseScale.BoundedSchurWord
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurReplay
import Mathlib.Tactic.NormNum

/-!

A bandwidth-three record keeps three cells at each end and three
observation slots. To double a homogeneous segment, assemble two copies
in a fifteen-slot table, insert the joining stencil and eliminate the
six adjoining boundary variables. A completed table is stored once
and reused as both operands of the next doubling.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentGenerator

open BoundedSchurWord (Slot zero)
open MeteredBitRuntime (Run)
open SizedSignedRuntime (evaluate)

abbrev Table (w d : ℕ) := Vector (Vector (Slot w) d) d

def blank (w d : ℕ) : Table w d := Vector.replicate d (Vector.replicate d (zero w))

def look {w d : ℕ} (a : Table w d) (i j : Fin d) : Slot w := a[i.val][j.val]

def put {w d : ℕ} (a : Table w d) (i j : Fin d) (x : Slot w) : Table w d :=
  a.set i.val (a[i.val].set j.val x)

theorem look_put_same {w d : ℕ} (a : Table w d) (i j : Fin d) (x : Slot w) :
    look (put a i j x) i j = x := by simp [look,put]

def cells (d : ℕ) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap fun i => (List.finRange d).map fun j => (i,j)

theorem cells_length (d : ℕ) : (cells d).length = d*d := by
  unfold cells
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  have h : ∀ l : List (Fin d), (l.map (fun _ => d)).sum = l.length*d := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  rw [h,List.length_finRange]

def addSlots {w : ℕ} (a b : Slot w) : Run (Option (Slot w)) :=
  let sum := MeteredBitRuntime.Signed.add a.code b.code
  let out := BoundedSchurWord.pack w sum.value
  ⟨out.value,sum.work+out.work⟩

theorem addSlots_bounded {w : ℕ} (a b : Slot w) :
    (addSlots a b).work ≤ 48*(w+1) := by
  obtain ⟨h₀,h₁⟩ :=
    MeteredBitRuntime.Signed.add_bounded a.code b.code w a.bounded b.bounded
  dsimp only [addSlots]
  rw [BoundedSchurWord.pack_cost]
  omega

/-- Charge enumeration and allocation as well as the cell evaluator.
    A failed resize propagates immediately. -/
def fill {w d : ℕ} (f : Fin d → Fin d → Run (Option (Slot w))) :
    List (Fin d × Fin d) → Table w d → Run (Option (Table w d))
  | [], a => ⟨some a,1⟩
  | (i,j)::rest, a =>
    let cell := f i j
    match cell.value with
    | none => ⟨none,cell.work+8⟩
    | some digit =>
      let out := fill f rest (put a i j digit)
      ⟨out.value,cell.work+out.work+4*d+8⟩

theorem fill_bounded {w d B : ℕ} (f : Fin d → Fin d → Run (Option (Slot w)))
    (hf : ∀ i j, (f i j).work ≤ B) (todo : List (Fin d × Fin d)) (a : Table w d) :
    (fill f todo a).work ≤ 1+todo.length*(B+4*d+8) := by
  induction todo generalizing a with
  | nil => simp [fill]
  | cons cell rest ih =>
    obtain ⟨i,j⟩ := cell
    have hb := hf i j
    dsimp only [fill,List.length_cons]
    rw [Nat.add_mul,one_mul]
    split
    · dsimp only []
      omega
    · rename_i digit h
      have hh := ih (put a i j digit)
      dsimp only []
      omega

/-- Independent reads of the old record implement a simultaneous Schur
    pivot. Each updated cell goes to a separate table. -/
def pivot {w : ℕ} (p : Fin 15) (a : Table w 15) : Run (Option (Table w 15)) :=
  let out := fill (fun i j => BoundedSchurWord.update (look a i j) (look a i p)
      (look a p j) (look a p p)) (cells 15) (blank w 15)
  ⟨out.value,out.work+512⟩

theorem pivot_bounded {w : ℕ} (p : Fin 15) (a : Table w 15) :
    (pivot p a).work ≤ 1+225*(BoundedSchurWord.cellBound w+68)+512 := by
  have h := fill_bounded _ (fun i j => BoundedSchurWord.update_bounded
    (look a i j) (look a i p) (look a p j) (look a p p)) (cells 15) (blank w 15)
  rw [cells_length] at h
  change _+512 ≤ _
  omega

/-- On rows belonging to the left segment, use the left port index.
    The three augmentation slots are shared. -/
def leftPort (i : Fin 15) : Option (Fin 9) :=
  if h : i.val < 6 then some ⟨i.val,by omega⟩
  else if h' : 12 ≤ i.val then some ⟨i.val-6,by omega⟩ else none

def rightPort (i : Fin 15) : Option (Fin 9) :=
  if h : 6 ≤ i.val then some ⟨i.val-6,by omega⟩ else none

def embed {w : ℕ} (port : Fin 15 → Option (Fin 9)) (a : Table w 9)
    (i j : Fin 15) : Slot w :=
  match port i, port j with
  | some i', some j' => look a i' j'
  | _, _ => zero w

/-- Assemble the augmented table of two disjoint segments. The joining
    stencil is an explicit fixed-size table of boundary contributions. -/
def assembleCell {w : ℕ} (a b : Table w 9) (seam : Table w 15)
    (i j : Fin 15) : Run (Option (Slot w)) :=
  let included := addSlots (embed leftPort a i j) (embed rightPort b i j)
  match included.value with
  | none => ⟨none,included.work+32⟩
  | some cell =>
    let combined := addSlots cell (look seam i j)
    ⟨combined.value,included.work+combined.work+32⟩

theorem assembleCell_bounded {w : ℕ} (a b : Table w 9) (seam : Table w 15) (i j : Fin 15) :
    (assembleCell a b seam i j).work ≤ 128*(w+1) := by
  have h := addSlots_bounded (embed leftPort a i j) (embed rightPort b i j)
  dsimp only [assembleCell]
  split
  · dsimp only []
    omega
  · rename_i cell hc
    have h' := addSlots_bounded cell (look seam i j)
    dsimp only []
    omega


/-- Check the sign and the actual mantissa before running a division.
    The test visits at most the cached number of digits. -/
def positivePivot {w : ℕ} (p : Fin 15) (a : Table w 15) : Bool :=
  let x := (look a p p).code
  !x.negative && SizedSignedRuntime.nonzero x.magnitude.bits

def checkedPivot {w : ℕ} (p : Fin 15) (a : Table w 15) : Run (Option (Table w 15)) :=
  let testWork := (look a p p).code.magnitude.width+4
  if positivePivot p a then
    let out := pivot p a
    ⟨out.value, out.work+testWork⟩
  else ⟨none,testWork⟩

theorem checkedPivot_bounded {w : ℕ} (p : Fin 15) (a : Table w 15) :
    (checkedPivot p a).work ≤ 1+225*(BoundedSchurWord.cellBound w+68)+512+w+4 := by
  have hr := pivot_bounded p a
  have h := (look a p p).bounded
  dsimp only [checkedPivot]
  split
  · dsimp only []
    omega
  · dsimp only []
    omega

def eliminate {w : ℕ} : List (Fin 15) → Table w 15 → Run (Option (Table w 15))
  | [], a => ⟨some a,1⟩
  | p::rest, a =>
    let step := checkedPivot p a
    match step.value with
    | none => ⟨none,step.work+1⟩
    | some table =>
      let out := eliminate rest table
      ⟨out.value,step.work+out.work+1⟩

theorem eliminate_bounded {w : ℕ} (ps : List (Fin 15)) (a : Table w 15) :
    (eliminate ps a).work ≤ 1+ps.length*(2+225*(BoundedSchurWord.cellBound w+68)+512+w+4) := by
  induction ps generalizing a with
  | nil => simp [eliminate]
  | cons p rest ih =>
    have h := checkedPivot_bounded p a
    dsimp only [eliminate,List.length_cons]
    rw [Nat.add_mul,one_mul]
    split
    · dsimp only []
      omega
    · rename_i tab ht
      have hh := ih tab
      dsimp only []
      omega

def outside (i : Fin 9) : Fin 15 := ⟨if i.val < 3 then i.val else i.val+6,by split <;> omega⟩

def restrict {w : ℕ} (a : Table w 15) : Table w 9 :=
  Vector.ofFn fun i => Vector.ofFn fun j => look a (outside i) (outside j)

def merge {w : ℕ} (a b : Table w 9) (seam : Table w 15) : Run (Option (Table w 9)) :=
  let merged := fill (assembleCell a b seam) (cells 15) (blank w 15)
  match merged.value with
  | none => ⟨none,merged.work+512⟩
  | some joined =>
    let reduced := eliminate [3,4,5,6,7,8] joined
    ⟨reduced.value.map restrict,merged.work+reduced.work+1024⟩

def mergeBound (w : ℕ) : ℕ := 4096*(BoundedSchurWord.cellBound w+512*(w+1))

theorem merge_bounded {w : ℕ} (a b : Table w 9) (seam : Table w 15) :
    (merge a b seam).work ≤ mergeBound w := by
  have h := fill_bounded _ (assembleCell_bounded a b seam) (cells 15) (blank w 15)
  rw [cells_length] at h
  dsimp only [merge]
  unfold mergeBound
  split
  · dsimp only []
    omega
  · rename_i joined hj
    have he := eliminate_bounded [3,4,5,6,7,8] joined
    change (eliminate [3,4,5,6,7,8] joined).work ≤ 1+6*_ at he
    dsimp only []
    omega

/-- Doubling reuses a single computed operand, with no traversal of its
    virtual cells. Interfaces and word widths are common to the segment. -/
def grow {w : ℕ} (seam : Table w 15) : ℕ → Table w 9 → Run (Option (Table w 9))
  | 0, a => ⟨some a,1⟩
  | k+1, a =>
    let doubled := merge a a seam
    match doubled.value with
    | none => ⟨none,doubled.work+1⟩
    | some table =>
      let out := grow seam k table
      ⟨out.value,doubled.work+out.work+1⟩

theorem grow_bounded {w : ℕ} (seam : Table w 15) (fuel : ℕ) (a : Table w 9) :
    (grow seam fuel a).work ≤ 1+fuel*(mergeBound w+1) := by
  induction fuel generalizing a with
  | zero => simp [grow]
  | succ k ih =>
    have h := merge_bounded a a seam
    dsimp only [grow]
    rw [Nat.succ_mul]
    split
    · dsimp only []
      omega
    · rename_i table ht
      have hb := ih table
      dsimp only []
      omega


theorem look_put_ne {w d : ℕ} (a : Table w d) (p q i j : Fin d) (x : Slot w)
    (h : (i,j) ≠ (p,q)) :
    look (put a p q x) i j = look a i j := by
  by_cases hi : p.val = i.val
  · have heq : p = i := Fin.ext hi
    subst p
    have hj : q.val ≠ j.val := fun he => h (by rw [Fin.ext he])
    simp only [look,put,Vector.getElem_set_self,Vector.getElem_set,ite_eq_right hj]
  · simp only [look,put,Vector.getElem_set,ite_eq_right hi]

theorem mem_cells (d : ℕ) (i j : Fin d) : (i,j) ∈ cells d := by
  unfold cells
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem fill_preserves {w d : ℕ} (f : Fin d → Fin d → Run (Option (Slot w)))
    (todo : List (Fin d × Fin d)) (a out : Table w d) (i j : Fin d)
    (h : (fill f todo a).value = some out) (hn : (i,j) ∉ todo) :
    look out i j = look a i j := by
  induction todo generalizing a with
  | nil =>
    have ha : a = out := Option.some.inj h
    rw [← ha]
  | cons cell rest ih =>
    obtain ⟨p,q⟩ := cell
    have hne : (i,j) ≠ (p,q) := fun he => hn (List.mem_cons.mpr (Or.inl he))
    have hnr : (i,j) ∉ rest := fun hm => hn (List.mem_cons.mpr (Or.inr hm))
    dsimp only [fill] at h
    split at h
    · contradiction
    · rename_i digit hd
      rw [ih (put a p q digit) h hnr,look_put_ne _ _ _ _ _ _ hne]

theorem fill_spec {w d : ℕ} (f : Fin d → Fin d → Run (Option (Slot w)))
    (todo : List (Fin d × Fin d)) (a out : Table w d) (i j : Fin d)
    (h : (fill f todo a).value = some out) (hm : (i,j) ∈ todo) :
    (f i j).value = some (look out i j) := by
  induction todo generalizing a with
  | nil => simp at hm
  | cons cell rest ih =>
    obtain ⟨p,q⟩ := cell
    dsimp only [fill] at h
    split at h
    · contradiction
    · rename_i digit hd
      by_cases hrest : (i,j) ∈ rest
      · exact ih (put a p q digit) h hrest
      · have he : (i,j) = (p,q) := (List.mem_cons.mp hm).resolve_right hrest
        have hip := (Prod.mk.inj he).1
        have hjq := (Prod.mk.inj he).2
        subst p
        subst q
        rw [fill_preserves f rest (put a i j digit) out i j h hrest,look_put_same]
        exact hd

def payload {w d : ℕ} (a : Table w d) (i j : Fin d) : ℤ := evaluate (look a i j).code

theorem pivot_correct {w : ℕ} (p : Fin 15) (a out : Table w 15)
    (h : (pivot p a).value = some out) (hp : 0 < payload a p p) :
    payload out = SchurTrace.integerStep p (payload a) := by
  funext i j
  have he := fill_spec _ (cells 15) (blank w 15) out i j h (mem_cells 15 i j)
  exact BoundedSchurWord.update_correct _ _ _ _ _ hp he

theorem addSlots_correct {w : ℕ} (a b out : Slot w)
    (h : (addSlots a b).value = some out) :
    evaluate out.code = evaluate a.code + evaluate b.code := by
  rw [BoundedSchurWord.pack_correct _ _ _ h, MeteredBitRuntime.Signed.add_result,
    SizedSignedRuntime.add_correct]

theorem assembleCell_correct {w : ℕ} (a b : Table w 9) (seam : Table w 15)
    (i j : Fin 15) (out : Slot w) (h : (assembleCell a b seam i j).value = some out) :
    evaluate out.code = evaluate (embed leftPort a i j).code+
      evaluate (embed rightPort b i j).code+payload seam i j := by
  dsimp only [assembleCell] at h
  split at h
  · contradiction
  · rename_i cell hc
    rw [addSlots_correct cell _ out h,addSlots_correct _ _ cell hc]
    rfl


/-- At the root, the last open boundary is included before the six
    physical variables still in the record are eliminated. -/
def close {w : ℕ} (a : Table w 9) (wrap : Table w 15) :
    Run (Option (Table w 15)) :=
  let assembled := fill (assembleCell a (blank w 9) wrap) (cells 15) (blank w 15)
  match assembled.value with
  | none => ⟨none,assembled.work+512⟩
  | some joined =>
    let out := eliminate [0,1,2,3,4,5] joined
    ⟨out.value,assembled.work+out.work+1024⟩

theorem close_bounded {w : ℕ} (a : Table w 9) (wrap : Table w 15) :
    (close a wrap).work ≤ mergeBound w := by
  have h := fill_bounded _ (assembleCell_bounded a (blank w 9) wrap) (cells 15) (blank w 15)
  rw [cells_length] at h
  dsimp only [close]
  unfold mergeBound
  split
  · dsimp only []
    omega
  · rename_i joined hj
    have he := eliminate_bounded [0,1,2,3,4,5] joined
    change (eliminate [0,1,2,3,4,5] joined).work ≤ 1+6*_ at he
    dsimp only []
    omega

/-- Each entry in the proof list is the pivot of the very same
    integer Schur state produced by the preceding stages. -/
def PositivePivots : List (Fin 15) → (Fin 15 → Fin 15 → ℤ) → Prop
  | [], _ => True
  | p::ps, a => 0 < a p p ∧ PositivePivots ps (SchurTrace.integerStep p a)

def replay : List (Fin 15) → (Fin 15 → Fin 15 → ℤ) → Fin 15 → Fin 15 → ℤ
  | [], a => a
  | p::ps, a => replay ps (SchurTrace.integerStep p a)

theorem eliminate_correct {w : ℕ} (ps : List (Fin 15)) (a out : Table w 15)
    (h : (eliminate ps a).value = some out) (hp : PositivePivots ps (payload a)) :
    payload out = replay ps (payload a) := by
  induction ps generalizing a with
  | nil =>
    have h' : a = out := Option.some.inj h
    simp [h',replay]
  | cons p ps ih =>
    dsimp only [eliminate] at h
    split at h
    · contradiction
    · rename_i table hstep
      have hh : (pivot p a).value = some table := by
        dsimp only [checkedPivot] at hstep
        split at hstep
        · exact hstep
        · contradiction
      have he := pivot_correct p a table hh hp.1
      rw [replay,← he]
      exact ih table h (by rw [he]; exact hp.2)


/-- Success certifies positivity of the decoded pivot, and the returned
    table is exactly the table from the same Schur operation. -/
theorem checkedPivot_some {w : ℕ} (p : Fin 15) (a out : Table w 15)
    (h : (checkedPivot p a).value = some out) :
    (pivot p a).value = some out ∧ 0 < payload a p p := by
  dsimp only [checkedPivot] at h
  split at h
  · rename_i ht
    refine ⟨h,?_⟩
    dsimp only [positivePivot] at ht
    obtain ⟨hs,hn⟩ := Bool.and_eq_true_iff.mp ht
    have hb : (look a p p).code.negative = false := by
      cases hsg : (look a p p).code.negative
      · rfl
      · simp [hsg] at hs
    dsimp only [payload,SizedSignedRuntime.evaluate]
    rw [ite_eq_right (by simp [hb])]
    exact_mod_cast (SizedSignedRuntime.nonzero_correct _).1 hn
  · contradiction

/-- A successful replay checks every pivot in the integer state reached
    at that step, so no separate positivity witness is supplied. -/
theorem eliminate_checked {w : ℕ} (ps : List (Fin 15)) (a out : Table w 15)
    (h : (eliminate ps a).value = some out) :
    PositivePivots ps (payload a) ∧ payload out = replay ps (payload a) := by
  induction ps generalizing a with
  | nil =>
    have h' : a = out := Option.some.inj h
    simp [h',replay,PositivePivots]
  | cons p ps ih =>
    dsimp only [eliminate] at h
    split at h
    · contradiction
    · rename_i tab ht
      obtain ⟨hp,hn⟩ := checkedPivot_some p a tab ht
      have he := pivot_correct p a tab hp hn
      obtain ⟨hpos,hout⟩ := ih tab h
      rw [he] at hpos hout
      exact ⟨⟨hn,hpos⟩,hout⟩

/-- Decode the join directly as the sum of both embedded boundary tables
    and the explicit public cross-stencil at their seam. -/
def joinedEntries {w : ℕ} (a b : Table w 9) (seam : Table w 15)
    (i j : Fin 15) : ℤ :=
  evaluate (embed leftPort a i j).code+evaluate (embed rightPort b i j).code+payload seam i j

theorem filled_join {w : ℕ} (a b : Table w 9) (seam inTable : Table w 15)
    (h : (fill (assembleCell a b seam) (cells 15) (blank w 15)).value = some inTable) :
    payload inTable = joinedEntries a b seam := by
  funext i j
  have he := fill_spec _ (cells 15) (blank w 15) inTable i j h (mem_cells 15 i j)
  exact assembleCell_correct a b seam i j (look inTable i j) he

/-- The merged table is the restriction of the precise integer replay
    with the six seam coordinates eliminated. -/
theorem merge_checked {w : ℕ} (a b : Table w 9) (seam : Table w 15) (out : Table w 9)
    (h : (merge a b seam).value = some out) :
    PositivePivots [3,4,5,6,7,8] (joinedEntries a b seam) ∧
    ∀ i j, payload out i j =
      replay [3,4,5,6,7,8] (joinedEntries a b seam) (outside i) (outside j) := by
  dsimp only [merge] at h
  split at h
  · contradiction
  · rename_i joined hj
    cases he : (eliminate [3,4,5,6,7,8] joined).value with
    | none => simp [he] at h
    | some reduced =>
      have hout : restrict reduced = out := by simpa only [he,Option.map_some,Option.some.injEq] using h
      have hf := filled_join a b seam joined hj
      obtain ⟨hp,hr⟩ := eliminate_checked _ _ reduced he
      rw [hf] at hp hr
      refine ⟨hp,fun i j => ?_⟩
      rw [← hout,payload,look,restrict]
      simp only [Vector.getElem_ofFn]
      exact congrFun (congrFun hr (outside i)) (outside j)

/-- The root table first adds the periodic seam, and then closes its
    six remaining physical ports in checked integer replay. -/
theorem close_checked {w : ℕ} (a : Table w 9) (wrap out : Table w 15)
    (h : (close a wrap).value = some out) :
    PositivePivots [0,1,2,3,4,5] (joinedEntries a (blank w 9) wrap) ∧
      payload out = replay [0,1,2,3,4,5] (joinedEntries a (blank w 9) wrap) := by
  dsimp only [close] at h
  split at h
  · contradiction
  · rename_i joined hj
    have he := filled_join a (blank w 9) wrap joined hj
    have hc := eliminate_checked [0,1,2,3,4,5] joined out h
    simpa only [he] using hc

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentGenerator
