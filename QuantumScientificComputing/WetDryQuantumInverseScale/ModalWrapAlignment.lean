module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentAddressRecord

/-!

The stored open interval becomes the original cyclic grid when the
last wrap seam is added. It is passive throughout the preceding
interior elimination and is present for the six final physical pivots.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalWrapAlignment

open SchurTrace (Entries)
open SchurBlocks (eliminate eliminate_append)
open ModalCoercivity (matrix)
open SegmentInitialization (augmented)
open ModalIntervalRecord (openMatrix block interval openMatrix_eq_of_not_wrap)
open SegmentAddressRecord (Address boundary InteriorOrder)
open SegmentGenerator (leftPort rightPort)
open SegmentTraceAlignment (restrictTo restrictOptional eliminate_add_passive restrictOptional_eliminate)
open SegmentMergeStability (joinExact liftEntry)

noncomputable section

/-- The wrap consists of the coefficients that were removed by the
    open-strip convention. It includes no load or observation cells. -/
def wrap {n : ℕ} [NeZero n] (j : ZMod n) : Entries (Address n)
  | .inl x, .inl y => matrix j x y-openMatrix j x y
  | _,_ => 0

/-- The open root together with the wrap is the original cyclic
    gauged operator with the same loads and tests. -/
theorem cyclic_record {n : ℕ} [NeZero n] (j : ZMod n)
    (load obs : Fin 3 → ZMod n → ℝ) :
    augmented (matrix j) load obs 0 = block j load obs 0 n+wrap j := by
  funext i h
  cases i with
  | inl x =>
    have hx := ZMod.val_lt x
    cases h with
    | inl y =>
      have hy := ZMod.val_lt y
      simp [augmented,block,interval,wrap,hx,hy,add_sub_cancel]
    | inr y => simp [augmented,block,interval,wrap,hx]
  | inr x =>
    cases h with
    | inl y =>
      have hy := ZMod.val_lt y
      simp [augmented,block,interval,wrap,hy]
    | inr y => simp [augmented,block,interval,wrap]

private theorem wrap_zero {n : ℕ} [NeZero n] (j x : ZMod n) (h₀ : 3 ≤ x.val)
    (h₁ : x.val+3 < n) (y : Address n) :
    wrap j (.inl x) y=0 ∧ wrap j y (.inl x)=0 := by
  cases y with
  | inr y => exact ⟨rfl,rfl⟩
  | inl y =>
    simp only [wrap,openMatrix_eq_of_not_wrap j x y (by omega),
      openMatrix_eq_of_not_wrap j y x (by omega),sub_self,and_self]

/-- The padded root table uses the same address map as the left operand
    of the packed assembly, with no dummy column passed to the stencil. -/
def rootAddress (n : ℕ) (i : Fin 15) : Option (Address n) :=
  (leftPort i).map (boundary n 0 n)

private theorem pull_root {n : ℕ} (A : Entries (Address n)) :
    restrictOptional A (rootAddress n) = liftEntry leftPort (restrictTo A (boundary n 0 n)) := by
  funext i j
  unfold restrictOptional rootAddress liftEntry
  cases leftPort i <;> cases leftPort j <;> rfl

/-- The six checked closing pivots extend the interior order on the
    full cyclic modal record. This is the exact reference of the
    metered closing operation, including its padded slots. -/
theorem exact_close {n : ℕ} [NeZero n] (j : ZMod n) (load obs : Fin 3 → ZMod n → ℝ)
    (ps : List (Address n)) (hp : InteriorOrder 0 n ps) :
    let addr := rootAddress n
    let piv := fun i : Fin 15 => (addr i).getD (.inr 0)
    let root := restrictTo (eliminate ps (block j load obs 0 n)) (boundary n 0 n)
    let loop := restrictOptional (wrap j) addr
    eliminate [0,1,2,3,4,5] (joinExact root (fun _ _ => 0) loop) =
      restrictOptional (eliminate (ps++([0,1,2,3,4,5] : List (Fin 15)).map piv)
        (augmented (matrix j) load obs 0)) addr := by
  dsimp only
  let addr := rootAddress n
  let piv := fun i : Fin 15 => (addr i).getD (.inr 0)
  have hpivot (p : Fin 15) (h : p ∈ ([0,1,2,3,4,5] : List (Fin 15))) :
      addr p=some (piv p) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hpas (i k : Address n) (hm : i ∈ ps ∨ k ∈ ps) : wrap j i k=0 := by
    rcases hm with hi | hk
    · obtain ⟨x,rfl,h₀,h₁⟩ := hp i hi
      exact (wrap_zero j x (by omega) h₁ k).1
    · obtain ⟨x,rfl,h₀,h₁⟩ := hp k hk
      exact (wrap_zero j x (by omega) h₁ i).2
  rw [cyclic_record j load obs,eliminate_append,eliminate_add_passive _ _ _ hpas,
    restrictOptional_eliminate _ addr piv _ hpivot]
  congr 1
  rw [pull_root]
  funext i k
  have hz : liftEntry rightPort (fun _ _ => 0) i k=0 := by
    unfold liftEntry
    cases rightPort i <;> cases rightPort k <;> rfl
  have hsum : restrictTo (eliminate ps (block j load obs 0 n)+wrap j) (boundary n 0 n) =
      restrictTo (eliminate ps (block j load obs 0 n)) (boundary n 0 n)+
        restrictTo (wrap j) (boundary n 0 n) := rfl
  have hh := pull_root (eliminate ps (block j load obs 0 n)+wrap j)
  change restrictOptional (eliminate ps (block j load obs 0 n)+wrap j) addr = _ at hh
  rw [hh,hsum]
  unfold joinExact
  rw [hz,add_zero]
  unfold liftEntry
  cases leftPort i <;> cases leftPort k <;> simp [Pi.add_apply]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalWrapAlignment
