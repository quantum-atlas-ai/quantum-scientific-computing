module

public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalIntervalRecord
import Mathlib.Tactic.Linarith

/-!

The finite record format keeps exactly six physical boundary addresses
and three shared auxiliary labels. Its merge slots embed the children
and retain the exterior slots in the same order as the public runtime.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentAddressRecord

open SchurTrace (Entries)
open SchurBlocks (eliminate)
open SegmentGenerator (leftPort rightPort outside)
open SegmentTraceAlignment (restrictTo eliminate_preserves_zero compact_merge)
open SegmentMergeStability (liftEntry joinExact view)
open ModalIntervalRecord (block seam interval split_interval)

noncomputable section

abbrev Address (n : ℕ) := ZMod n ⊕ Fin 3

/-- The retained six physical addresses and three load/test labels. -/
def boundary (n first last : ℕ) (i : Fin 9) : Address n :=
  if i.val < 3 then .inl ((first+i.val : ℕ) : ZMod n)
  else if i.val < 6 then .inl ((last-6+i.val : ℕ) : ZMod n)
  else .inr ⟨i.val-6,by omega⟩

/-- Coordinates of the fifteen-slot merge table from left to right. -/
def mergeAddress (n first cut last : ℕ) (i : Fin 15) : Address n :=
  if i.val < 3 then .inl ((first+i.val : ℕ) : ZMod n)
  else if i.val < 6 then .inl ((cut-6+i.val : ℕ) : ZMod n)
  else if i.val < 9 then .inl ((cut+(i.val-6) : ℕ) : ZMod n)
  else if i.val < 12 then .inl ((last-12+i.val : ℕ) : ZMod n)
  else .inr ⟨i.val-12,by omega⟩

/-- The actual left lift maps each inhabited slot to the same column. -/
theorem left_address (n first cut last : ℕ) (i : Fin 15) (p : Fin 9)
    (hp : leftPort i = some p) :
    mergeAddress n first cut last i = boundary n first cut p := by
  unfold leftPort at hp
  split at hp
  · rename_i hi
    have hp' := congrArg Fin.val (Option.some.inj hp)
    dsimp only at hp'
    simp [mergeAddress,boundary,hi,← hp']
  · rename_i hi
    split at hp
    · rename_i ht
      have hp' := congrArg Fin.val (Option.some.inj hp)
      dsimp only at hp'
      simp only [mergeAddress,boundary,← hp']
      have h₀ : ¬ i.val < 3 := by omega
      have h₁ : ¬ i.val < 9 := by omega
      have h₂ : ¬ i.val < 12 := by omega
      have h₃ : ¬ i.val-6 < 3 := by omega
      have h₄ : ¬ i.val-6 < 6 := by omega
      simp only [ite_eq_right h₀,ite_eq_right hi,ite_eq_right h₁,ite_eq_right h₂,
        ite_eq_right h₃,ite_eq_right h₄]
      congr 2
    · contradiction

/-- The actual right lift maps each inhabited slot to the same column. -/
theorem right_address (n first cut last : ℕ) (i : Fin 15) (p : Fin 9)
    (hl : 12 ≤ last) (hp : rightPort i = some p) :
    mergeAddress n first cut last i = boundary n cut last p := by
  unfold rightPort at hp
  split at hp
  · rename_i hi
    have hp' := congrArg Fin.val (Option.some.inj hp)
    dsimp only at hp'
    have h0 : ¬ i.val < 3 := by omega
    have h1 : ¬ i.val < 6 := by omega
    simp only [mergeAddress,boundary,← hp',ite_eq_right h0,ite_eq_right h1]
    by_cases h9 : i.val < 9
    · have hsmall : i.val-6 < 3 := by omega
      simp only [ite_eq_left h9,ite_eq_left hsmall]
    · have hnot : ¬ i.val-6 < 3 := by omega
      simp only [ite_eq_right h9,ite_eq_right hnot]
      by_cases h12 : i.val < 12
      · have hsmall : i.val-6 < 6 := by omega
        rw [ite_eq_left h12,ite_eq_left hsmall]
        congr 2
        omega
      · have hsmall : ¬ i.val-6 < 6 := by omega
        rw [ite_eq_right h12,ite_eq_right hsmall]
        congr 2
  · contradiction

/-- Boundary restriction after eliminating the middle slots preserves
    the actual endpoint addresses, including the shared channels. -/
theorem exterior_address (n first cut last : ℕ) (i : Fin 9) (hl : 12 ≤ last) :
    mergeAddress n first cut last (outside i) = boundary n first last i := by
  by_cases h : i.val<3
  · simp [outside,mergeAddress,boundary,h]
  · by_cases h6 : i.val<6
    · have h₀ : ¬ i.val+6<3 := by omega
      have h₁ : ¬ i.val+6<6 := by omega
      have h₂ : ¬ i.val+6<9 := by omega
      have h₃ : i.val+6<12 := by omega
      simp only [outside,ite_eq_right h,mergeAddress,boundary,ite_eq_right h₀,ite_eq_right h₁,
        ite_eq_right h₂,ite_eq_left h₃,ite_eq_left h6]
      congr 2
      omega
    · have h₀ : ¬ i.val+6<3 := by omega
      have h₁ : ¬ i.val+6<6 := by omega
      have h₂ : ¬ i.val+6<9 := by omega
      have h₃ : ¬ i.val+6<12 := by omega
      simp only [outside,ite_eq_right h,mergeAddress,boundary,ite_eq_right h₀,ite_eq_right h₁,
        ite_eq_right h₂,ite_eq_right h₃,ite_eq_right h6]
      congr 2

/-- A padded child record is zero at unoccupied merge slots. -/
theorem lift_restrict {I : Type*} (a : Entries I) (i : Fin 15 → I) (b : Fin 9 → I)
    (port : Fin 15 → Option (Fin 9))
    (coord : ∀ p q, port p=some q → i p=b q)
    (zero : ∀ p, port p=none → ∀ q, a (i p) q=0 ∧ a q (i p)=0) :
    restrictTo a i = liftEntry port (restrictTo a b) := by
  funext p q
  cases hp : port p with
  | none =>
    simpa only [liftEntry,hp,restrictTo] using (zero p hp (i q)).1
  | some p' =>
    cases hq : port q with
    | none =>
      simpa only [liftEntry,hp,hq,restrictTo] using (zero q hq (i p)).2
    | some q' =>
      simp only [restrictTo,liftEntry,hp,hq,coord p p' hp,coord q q' hq]


private theorem block_zero {n : ℕ} [NeZero n] (j x : ZMod n)
    (load obs : Fin 3 → ZMod n → ℝ) (first last : ℕ)
    (h : ¬ (first ≤ x.val ∧ x.val < last)) :
    ∀ y : Address n, block j load obs first last (.inl x) y=0 ∧
      block j load obs first last y (.inl x)=0 := by
  intro y
  simp [block,interval,h]

private theorem left_empty {n : ℕ} [NeZero n] (j : ZMod n) (load obs : Fin 3 → ZMod n → ℝ)
    (first cut last : ℕ) (hcut : first+6 ≤ cut) (hlast : cut+6 ≤ last) (hn : last ≤ n)
    (i : Fin 15) (hi : leftPort i=none) :
    ∀ q, block j load obs first cut (mergeAddress n first cut last i) q=0 ∧
      block j load obs first cut q (mergeAddress n first cut last i)=0 := by
  have hs : 6 ≤ i.val ∧ i.val < 12 := by
    unfold leftPort at hi
    split at hi
    · contradiction
    · rename_i h
      split at hi
      · contradiction
      · omega
  have h₀ : ¬ i.val < 3 := by omega
  have h₁ : ¬ i.val < 6 := by omega
  simp only [mergeAddress,ite_eq_right h₀,ite_eq_right h₁]
  by_cases h9 : i.val < 9
  · rw [ite_eq_left h9]
    apply block_zero
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · rw [ite_eq_right h9,ite_eq_left hs.2]
    apply block_zero
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

private theorem right_empty {n : ℕ} [NeZero n] (j : ZMod n) (load obs : Fin 3 → ZMod n → ℝ)
    (first cut last : ℕ) (hcut : first+6 ≤ cut) (hcutlast : cut ≤ last) (hn : last ≤ n)
    (i : Fin 15) (hi : rightPort i=none) :
    ∀ q, block j load obs cut last (mergeAddress n first cut last i) q=0 ∧
      block j load obs cut last q (mergeAddress n first cut last i)=0 := by
  have hs : i.val < 6 := by
    unfold rightPort at hi
    split at hi
    · contradiction
    · omega
  by_cases h3 : i.val < 3
  · rw [mergeAddress,ite_eq_left h3]
    apply block_zero
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  · rw [mergeAddress,ite_eq_right h3,ite_eq_left hs]
    apply block_zero
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Each interior pivot is an actual column separated from the two
    endpoint port triples. -/
def InteriorOrder {n : ℕ} (first last : ℕ) (ps : List (Address n)) : Prop :=
  ∀ p ∈ ps, ∃ x : ZMod n, p=.inl x ∧ first+3 ≤ x.val ∧ x.val+3 < last

private theorem seam_passive {n : ℕ} [NeZero n] (j : ZMod n) (first cut last : ℕ)
    (pivotsL pivotsR : List (Address n))
    (hl : InteriorOrder first cut pivotsL) (hr : InteriorOrder cut last pivotsR) :
    ∀ p ∈ pivotsL++pivotsR, ∀ q, seam j first cut last p q=0 ∧ seam j first cut last q p=0 := by
  intro p hp q
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨x,rfl,hx,hx'⟩ := hl p hp
    cases q with
    | inr a => exact ⟨rfl,rfl⟩
    | inl y =>
      rw [ModalIntervalRecord.seam_of_ports,ModalIntervalRecord.seam_of_ports]
      exact ⟨ite_eq_right (by omega),ite_eq_right (by omega)⟩
  · obtain ⟨x,rfl,hx,hx'⟩ := hr p hp
    cases q with
    | inr a => exact ⟨rfl,rfl⟩
    | inl y =>
      rw [ModalIntervalRecord.seam_of_ports,ModalIntervalRecord.seam_of_ports]
      exact ⟨ite_eq_right (by omega),ite_eq_right (by omega)⟩

/-- The exact packed merge returns the corresponding global interval
    trace. Its only pivot sequence is both child orders followed by the
    same six interface slots that the metered command eliminates. -/
theorem addressed_merge {n : ℕ} [NeZero n] (j : ZMod n) (load obs : Fin 3 → ZMod n → ℝ)
    (first cut last : ℕ) (hcut : first+6 ≤ cut) (hlast : cut+6 ≤ last) (hn : last ≤ n)
    (lp rp : List (Address n)) (hl : InteriorOrder first cut lp) (hr : InteriorOrder cut last rp) :
    let addr := mergeAddress n first cut last
    let l := restrictTo (eliminate lp (block j load obs first cut)) (boundary n first cut)
    let r := restrictTo (eliminate rp (block j load obs cut last)) (boundary n cut last)
    let s := restrictTo (seam j first cut last) addr
    let pivots := (lp++rp)++([3,4,5,6,7,8] : List (Fin 15)).map addr
    view (eliminate [3,4,5,6,7,8] (joinExact l r s)) outside =
      restrictTo (eliminate pivots (block j load obs first last)) (boundary n first last) := by
  dsimp only
  let a := mergeAddress n first cut last
  let l := block j load obs first cut
  let r := block j load obs cut last
  let s : Entries (Address n) := seam j first cut last
  have hll : ∀ p ∈ rp, ∀ x, l p x=0 ∧ l x p=0 := by
    intro p hp
    obtain ⟨x,rfl,hx,hx'⟩ := hr p hp
    exact block_zero j x load obs first cut (by omega)
  have hrr : ∀ p ∈ lp, ∀ x, r p x=0 ∧ r x p=0 := by
    intro p hp
    obtain ⟨x,rfl,hx,hx'⟩ := hl p hp
    exact block_zero j x load obs cut last (by omega)
  have hleft := lift_restrict (eliminate lp l) a (boundary n first cut) leftPort
    (left_address n first cut last) (fun i hi =>
      eliminate_preserves_zero l lp (a i) (left_empty j load obs first cut last hcut hlast hn i hi))
  have hright := lift_restrict (eliminate rp r) a (boundary n cut last) rightPort
    (fun i p => right_address n first cut last i p (by omega)) (fun i hi =>
      eliminate_preserves_zero r rp (a i)
        (right_empty j load obs first cut last hcut (by omega) hn i hi))
  rw [split_interval j load obs first cut last (by omega) (by omega)]
  have hm := compact_merge a l r s lp rp _ _ hrr hll (seam_passive j first cut last lp rp hl hr) hleft hright
  have heta : a ∘ outside = boundary n first last := by
    funext i
    exact exterior_address n first cut last i (by omega)
  rw [heta] at hm
  exact hm.symm


/-- The six interface pivots are exactly the adjacent three sites on
    either side of the cut. -/
theorem seam_pivot_addresses {n : ℕ} (first cut last : ℕ)
    (hcut : 6 ≤ cut) :
    ([3,4,5,6,7,8] : List (Fin 15)).map (mergeAddress n first cut last) =
      ([cut-3,cut-2,cut-1,cut,cut+1,cut+2] : List ℕ).map
        (fun t => (Sum.inl (t : ZMod n) : Address n)) := by
  have h₁ : cut-6+3=cut-3 := by omega
  have h₂ : cut-6+4=cut-2 := by omega
  have h₃ : cut-6+5=cut-1 := by omega
  norm_num [mergeAddress,h₁,h₂,h₃]

/-- Appending the actual interface pivot sequence keeps all pivots
    inside the parent's open interior. -/
theorem joined_interior {n : ℕ} (first cut last : ℕ)
    (hcut : first+6 ≤ cut) (hlast : cut+6 ≤ last) (hn : last ≤ n)
    (lp rp : List (Address n)) (hl : InteriorOrder first cut lp) (hr : InteriorOrder cut last rp) :
    InteriorOrder first last ((lp++rp)++([3,4,5,6,7,8] : List (Fin 15)).map
      (mergeAddress n first cut last)) := by
  intro p hp
  rw [List.mem_append,List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨x,hx,hy,hz⟩ := hl p hp
    exact ⟨x,hx,hy,by omega⟩
  · obtain ⟨x,hx,hy,hz⟩ := hr p hp
    exact ⟨x,hx,by omega,hz⟩
  · rw [seam_pivot_addresses first cut last (by omega)] at hp
    obtain ⟨s,hs,rfl⟩ := (List.mem_map.mp hp : ∃ s : ℕ,
      s ∈ [cut-3,cut-2,cut-1,cut,cut+1,cut+2] ∧ (Sum.inl (s : ZMod n) : Address n)=p)
    have hh : cut-3 ≤ s ∧ s < cut+3 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      omega
    refine ⟨(s : ZMod n),rfl,?_,?_⟩ <;> rw [ZMod.val_natCast_of_lt (by omega)] <;> omega


/-- The eight-column initializer pads four slots between its physical
    rows and the three shared auxiliary labels. -/
def leafAddress (n first : ℕ) (i : Fin 15) : Option (Address n) :=
  if i.val < 8 then some (Sum.inl ((first+i.val : ℕ) : ZMod n))
  else if h : 12 ≤ i.val then some (Sum.inr (⟨i.val-12,by omega⟩ : Fin 3))
  else none

/-- The leaf compaction saves the same endpoint addresses as every
    later merge. -/
theorem leaf_address (n first : ℕ) (i : Fin 9) :
    leafAddress n first (PublicSegmentSeed.leafPort i) = some (boundary n first (first+8) i) := by
  have hp : (PublicSegmentSeed.leafPort i).val =
      (if i.val<3 then i.val else if i.val<6 then i.val+2 else i.val+6) := rfl
  by_cases h₀ : i.val<3
  · have h₁ : i.val<8 := by omega
    simp only [leafAddress,boundary,hp,ite_eq_left h₀,ite_eq_left h₁]
  · by_cases h₁ : i.val<6
    · have h₂ : i.val+2<8 := by omega
      simp only [leafAddress,boundary,hp,ite_eq_right h₀,ite_eq_left h₁,ite_eq_left h₂]
      have hs : first+(i.val+2)=first+8-6+i.val := by omega
      rw [hs]
    · have h₂ : ¬ i.val+6<8 := by omega
      have h₃ : 12 ≤ i.val+6 := by omega
      simp only [leafAddress,boundary,hp,ite_eq_right h₀,ite_eq_right h₁,ite_eq_right h₂, dite_eq_left h₃]
      congr 2

/-- The two pivots in the actual leaf format eliminate exactly the
    middle columns of the eight-column global interval. -/
theorem addressed_leaf {n : ℕ} [NeZero n] (first : ℕ) (j : ZMod n)
    (load obs : Fin 3 → ZMod n → ℝ) :
    let A := block j load obs first (first+8)
    let pivots : List (Address n) := [.inl ((first+3 : ℕ) : ZMod n),.inl ((first+4 : ℕ) : ZMod n)]
    view (eliminate [3,4] (SegmentTraceAlignment.restrictOptional A (leafAddress n first)))
      PublicSegmentSeed.leafPort =
      restrictTo (eliminate pivots A) (boundary n first (first+8)) := by
  dsimp only
  let A := block j load obs first (first+8)
  let p := fun i : Fin 15 => (Sum.inl ((first+i.val : ℕ) : ZMod n) : Address n)
  have hp (i : Fin 15) (hi : i ∈ ([3,4] : List (Fin 15))) :
      leafAddress n first i=some (p i) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  rw [← SegmentTraceAlignment.restrictOptional_eliminate A _ p _ hp]
  funext i k
  simp only [view,SegmentTraceAlignment.restrictOptional,restrictTo,leaf_address]
  rfl

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentAddressRecord
