module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CheckedSchurStability
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalFinalStability
public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicStripGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

A seam keeps the forward-error contracts of its two children separate
until their boundary tables are added. The main merge lemma certifies
the actual assembly, checked pivots, and restriction of the emitted rows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentMergeStability

open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)
open SchurTrace SegmentGenerator CheckedSchurStability
open ModalFinalStability (add_fits chain_eq)
open MeteredBitRuntime (Run)

noncomputable section

def agrees {w d : ℕ} (bits : ℕ) (a : Table w d) (r : Entries (Fin d)) (ε : ℝ) : Prop :=
  ∀ i j, |fromInteger bits (payload a) i j-r i j| ≤ ε

def liftEntry (port : Fin 15 → Option (Fin 9)) (r : Entries (Fin 9)) (i j : Fin 15) : ℝ :=
  match port i, port j with
  | some i',some j' => r i' j'
  | _,_ => 0

def joinExact (l r : Entries (Fin 9)) (s : Entries (Fin 15)) : Entries (Fin 15) :=
  fun i j => liftEntry leftPort l i j+liftEntry rightPort r i j+s i j

theorem embed_stable {w : ℕ} (bits : ℕ) (port : Fin 15 → Option (Fin 9))
    (a : Table w 9) (r : Entries (Fin 9)) (ε : ℝ) (hε : 0 ≤ ε) (h : agrees bits a r ε)
    (i j : Fin 15) :
    |(evaluate (embed port a i j).code : ℝ)/(2 : ℝ)^bits-liftEntry port r i j| ≤ ε := by
  have hz : evaluate (BoundedSchurWord.zero w).code = 0 := rfl
  unfold embed liftEntry
  cases hi : port i <;> cases hj : port j
  · simpa only [hz,Int.cast_zero,zero_div,sub_zero,abs_zero] using hε
  · simpa only [hz,Int.cast_zero,zero_div,sub_zero,abs_zero] using hε
  · simpa only [hz,Int.cast_zero,zero_div,sub_zero,abs_zero] using hε
  · exact h _ _

private theorem normalized_sub_add (x y : ℤ) (b : ℕ) (u v : ℝ) :
    ((x+y : ℤ) : ℝ)/(2 : ℝ)^b-(u+v) =
      ((x : ℝ)/(2 : ℝ)^b-u)+((y : ℝ)/(2 : ℝ)^b-v) := by
  rw [Int.cast_add,add_div]
  ring

/-- Both additions performed on a seam cell succeed given headroom
    for the two-child intermediate and the final seam value. -/
theorem assembleCell_stable {w : ℕ} (bits : ℕ) (a b : Table w 9) (s : Table w 15)
    (l r : Entries (Fin 9)) (seam : Entries (Fin 15))
    (α β γ M : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : agrees bits a l α) (hb : agrees bits b r β) (hs : agrees bits s seam γ)
    (hpart : ∀ i j, |liftEntry leftPort l i j+liftEntry rightPort r i j| ≤ M)
    (hwhole : ∀ i j, |joinExact l r seam i j| ≤ M)
    (hcap₁ : (M+(α+β))*(2 : ℝ)^bits < (2 : ℝ)^w)
    (hcap₂ : (M+(α+β+γ))*(2 : ℝ)^bits < (2 : ℝ)^w) (i j : Fin 15) :
    ∃ out, (assembleCell a b s i j).value = some out ∧
      |(evaluate out.code : ℝ)/(2 : ℝ)^bits-joinExact l r seam i j| ≤ α+β+γ := by
  let A := embed leftPort a i j
  let B := embed rightPort b i j
  let C := look s i j
  let x := liftEntry leftPort l i j
  let y := liftEntry rightPort r i j
  let z := seam i j
  have he₁ : |((evaluate A.code+evaluate B.code : ℤ) : ℝ)/(2 : ℝ)^bits-(x+y)| ≤ α+β := by
    rw [normalized_sub_add]
    exact (abs_add_le _ _).trans (add_le_add
      (embed_stable bits leftPort a l α hα ha i j) (embed_stable bits rightPort b r β hβ hb i j))
  obtain ⟨p,hp,pv⟩ := add_fits A B (fits_of_decoded _ M _ _ (hpart i j) he₁ hcap₁)
  have he₂ : |((evaluate p.code+evaluate C.code : ℤ) : ℝ)/(2 : ℝ)^bits-(x+y+z)| ≤ α+β+γ := by
    rw [normalized_sub_add,pv]
    exact (abs_add_le _ _).trans (add_le_add he₁ (hs i j))
  obtain ⟨out,ho,hv⟩ := add_fits p C (fits_of_decoded _ M _ _ (hwhole i j) he₂ hcap₂)
  refine ⟨out,?_,?_⟩
  · dsimp only [assembleCell]
    dsimp only [A,B,C] at hp ho
    rw [hp]
    exact ho
  · rw [hv]
    exact he₂

/-- Apply the scalar seam proof to the table produced by the actual fill. -/
theorem filled_stable {w : ℕ} (bits : ℕ) (a b : Table w 9) (s : Table w 15)
    (l r : Entries (Fin 9)) (seam : Entries (Fin 15))
    (α β γ M : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : agrees bits a l α) (hb : agrees bits b r β) (hs : agrees bits s seam γ)
    (hpart : ∀ i j, |liftEntry leftPort l i j+liftEntry rightPort r i j| ≤ M)
    (hwhole : ∀ i j, |joinExact l r seam i j| ≤ M)
    (hcap₁ : (M+(α+β))*(2 : ℝ)^bits < (2 : ℝ)^w)
    (hcap₂ : (M+(α+β+γ))*(2 : ℝ)^bits < (2 : ℝ)^w) :
    ∃ out, (fill (assembleCell a b s) (cells 15) (blank w 15)).value = some out ∧
      agrees bits out (joinExact l r seam) (α+β+γ) := by
  have hc i j := assembleCell_stable bits a b s l r seam α β γ M hα hβ ha hb hs
    hpart hwhole hcap₁ hcap₂ i j
  obtain ⟨out,hout⟩ := fill_exists _ (cells 15) (blank w 15) (fun i j _ => by
    obtain ⟨v,hv,_⟩ := hc i j
    exact ⟨v,hv⟩)
  refine ⟨out,hout,fun i j => ?_⟩
  obtain ⟨v,hv,hnum⟩ := hc i j
  have hq := fill_spec _ (cells 15) _ out i j hout (mem_cells 15 i j)
  rw [hv] at hq
  rw [Option.some.inj hq] at hnum
  exact hnum

/-- The actual fifteen-slot merge succeeds and preserves the exact
    affine boundary trace within its accumulated error. -/
theorem merge_stable {w : ℕ} (bits : ℕ) (a b : Table w 9) (s : Table w 15)
    (l r : Entries (Fin 9)) (seam : Entries (Fin 15))
    (α β γ M : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ha : agrees bits a l α) (hb : agrees bits b r β) (hs : agrees bits s seam γ)
    (hM : 1 ≤ M)
    (hpart : ∀ i j, |liftEntry leftPort l i j+liftEntry rightPort r i j| ≤ M)
    (hwhole : ∀ i j, |joinExact l r seam i j| ≤ M)
    (trace : BoundedTrace M (joinExact l r seam) [3,4,5,6,7,8])
    (small : Margin bits M (α+β+γ) 6 ≤ 1/2)
    (capacity : (M+1)*(2 : ℝ)^bits < (2 : ℝ)^w) :
    ∃ out, (merge a b s).value = some out ∧
      agrees bits out (fun i j => exactRun (joinExact l r seam) [3,4,5,6,7,8]
        (outside i) (outside j)) (Margin bits M (α+β+γ) 6) := by
  have hnon : 0 ≤ α+β+γ := by positivity
  have hhalf : α+β+γ ≤ 1/2 := by
    refine (le_trans ?_ small)
    unfold Margin
    have hg : 1 ≤ growth M := by unfold growth; nlinarith only [hM,sq_nonneg (M+1)]
    have hu : 0 ≤ (1 : ℝ)/(2 : ℝ)^bits := by positivity
    exact (le_add_of_nonneg_right hu).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hg))
  have hcap (e : ℝ) (he : e ≤ 1) : (M+e)*(2 : ℝ)^bits < (2 : ℝ)^w :=
    (mul_le_mul_of_nonneg_right (by linarith : M+e ≤ M+1) (by positivity)).trans_lt capacity
  obtain ⟨joined,hj,hclose⟩ := filled_stable bits a b s l r seam α β γ M hα hβ ha hb hs
    hpart hwhole (hcap _ (by linarith)) (hcap _ (by linarith))
  obtain ⟨out,ho,he⟩ := eliminate_stable bits joined _ [3,4,5,6,7,8] M _ hM hnon trace
    hclose small capacity
  refine ⟨restrict out,?_,fun i j => ?_⟩
  · simp only [merge,hj,ho,Option.map_some]
  · unfold fromInteger payload look restrict
    simp only [Vector.getElem_ofFn]
    exact he (outside i) (outside j)


open PublicSegmentSeed (Mode leaf leafCell leafPort)
open PublicStripGenerator (Build Segment leafSegment connect seamCell uniform double translate)
open PublicSegmentSchedule (width)

def view (r : Entries (Fin 15)) (p : Fin 9 → Fin 15) : Entries (Fin 9) :=
  fun i j => r (p i) (p j)

/-- An initialized leaf and its two actual pivots suffice for a
    successful first boundary reduction. -/
theorem leaf_stable (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (bits : ℕ)
    (r : Entries (Fin 15)) (M ε : ℝ) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (entries : ∀ i j, ∃ out, (leafCell k m x i j).value = some out ∧
      |(evaluate out.code : ℝ)/(2 : ℝ)^bits-r i j| ≤ ε)
    (trace : BoundedTrace M r [3,4])
    (small : Margin bits M ε 2 ≤ 1/2)
    (cap : (M+1)*(2 : ℝ)^bits < (2 : ℝ)^(width k)) :
    ∃ out, (leaf k m x).value = some out ∧
      agrees bits out (view (exactRun r [3,4]) leafPort) (Margin bits M ε 2) := by
  obtain ⟨a,ha⟩ := fill_exists (leafCell k m x) (cells 15) (blank (width k) 15) (fun i j _ => by
    obtain ⟨out,ho,_⟩ := entries i j
    exact ⟨out,ho⟩)
  have hentry : closeTo bits a r ε := by
    intro i j
    obtain ⟨slot,hs,hq⟩ := entries i j
    have hfilled := fill_spec _ (cells 15) _ a i j ha (mem_cells 15 i j)
    rw [hs] at hfilled
    rw [Option.some.inj hfilled] at hq
    exact hq
  obtain ⟨b,hb,he⟩ := eliminate_stable bits a r [3,4] M ε hM hε trace hentry small cap
  let out : Table (width k) 9 := Vector.ofFn fun i => Vector.ofFn fun j => look b (leafPort i) (leafPort j)
  refine ⟨out,?_,fun i j => ?_⟩
  · unfold leaf
    rw [chain_eq _ _ _ ha]
    simp only [hb,Option.map_some,out]
  · dsimp only [view,fromInteger,payload,look,out]
    simp only [Vector.getElem_ofFn]
    exact he (leafPort i) (leafPort j)

/-- The concrete seam initializer and the certified merge are consumed
    by the very same connect command used by the public recursion. -/
theorem connect_stable (k : ℕ) (m : Mode k) (a b : Segment k) (bits : ℕ)
    (l r : Entries (Fin 9)) (seam : Entries (Fin 15)) (α β γ M : ℝ)
    (ha : agrees bits a.table l α) (hb : agrees bits b.table r β)
    (ha₀ : 0 ≤ α) (hb₀ : 0 ≤ β) (hγ : 0 ≤ γ) (hM : 1 ≤ M)
    (cells_valid : ∀ i j, ∃ cell, (seamCell k m a b i j).value = some cell ∧
      |(evaluate cell.code : ℝ)/(2 : ℝ)^bits-seam i j| ≤ γ)
    (partial_bound : ∀ i j, |liftEntry leftPort l i j+liftEntry rightPort r i j| ≤ M)
    (full_bound : ∀ i j, |joinExact l r seam i j| ≤ M)
    (trace : BoundedTrace M (joinExact l r seam) [3,4,5,6,7,8])
    (small : Margin bits M (α+β+γ) 6 ≤ 1/2)
    (capacity : (M+1)*(2 : ℝ)^bits < (2 : ℝ)^(width k)) :
    ∃ out, (connect k m a b).value = some out ∧
      out.first = a.first ∧ out.length = a.length+b.length ∧
      agrees bits out.table (view (exactRun (joinExact l r seam) [3,4,5,6,7,8]) outside)
        (Margin bits M (α+β+γ) 6) := by
  obtain ⟨s,hs⟩ := fill_exists (seamCell k m a b) (cells 15) (blank _ _) (fun i j _ => by
    obtain ⟨c,hc,_⟩ := cells_valid i j
    exact ⟨c,hc⟩)
  have hc : agrees bits s seam γ := by
    intro i j
    obtain ⟨c,hc,h⟩ := cells_valid i j
    have hf := fill_spec _ (cells 15) _ s i j hs (mem_cells 15 i j)
    rw [hc] at hf
    rw [Option.some.inj hf] at h
    exact h
  obtain ⟨tab,ht,hv⟩ := merge_stable bits a.table b.table s l r seam α β γ M ha₀ hb₀ hγ ha hb hc hM
    partial_bound full_bound trace small capacity
  refine ⟨⟨a.first,a.length+b.length,tab⟩,?_,rfl,rfl,hv⟩
  unfold connect
  rw [chain_eq _ _ _ hs]
  simp only [ht,Option.map_some]


/-- The six final physical ports are eliminated by the actual closing
    command. The bound includes the wrap seam and all final pivots. -/
theorem close_stable {w : ℕ} (bits : ℕ) (a : Table w 9) (s : Table w 15)
    (l : Entries (Fin 9)) (seam : Entries (Fin 15)) (α γ M : ℝ)
    (ha : agrees bits a l α) (hs : agrees bits s seam γ)
    (ha₀ : 0 ≤ α) (hγ : 0 ≤ γ) (hM : 1 ≤ M)
    (partial_bound : ∀ i j, |liftEntry leftPort l i j| ≤ M)
    (full_bound : ∀ i j, |joinExact l (fun _ _ => 0) seam i j| ≤ M)
    (trace : BoundedTrace M (joinExact l (fun _ _ => 0) seam) [0,1,2,3,4,5])
    (small : Margin bits M (α+γ) 6 ≤ 1/2)
    (capacity : (M+1)*(2 : ℝ)^bits < (2 : ℝ)^w) :
    ∃ out, (close a s).value = some out ∧
      agrees bits out (exactRun (joinExact l (fun _ _ => 0) seam) [0,1,2,3,4,5])
        (Margin bits M (α+γ) 6) := by
  have hzero {p : Fin 15 → Option (Fin 9)} (i j : Fin 15) :
      liftEntry p (fun _ _ => 0) i j = 0 := by
    unfold liftEntry
    cases p i <;> cases p j <;> rfl
  have hblank : agrees bits (blank w 9) (fun _ _ => 0) 0 := by
    intro i j
    rw [show fromInteger bits (payload (blank w 9)) i j=0 by
      unfold fromInteger payload look blank
      simp only [Vector.getElem_replicate]
      have hz : evaluate (BoundedSchurWord.zero w).code=0 := rfl
      rw [hz,Int.cast_zero,zero_div],sub_self,abs_zero]
  have hpart (i j : Fin 15) : |liftEntry leftPort l i j+liftEntry rightPort (fun _ _ => 0) i j| ≤ M := by
    simpa only [hzero,add_zero] using partial_bound i j
  have hgrowth : 1 ≤ growth M := by unfold growth; nlinarith only [hM,sq_nonneg (M+1)]
  have herr : α+γ ≤ 1/2 := by
    apply le_trans _ small
    unfold Margin
    have hu : 0 ≤ (1 : ℝ)/(2 : ℝ)^bits := by positivity
    exact (le_add_of_nonneg_right hu).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hgrowth))
  have hcap (e : ℝ) (he : e ≤ 1) : (M+e)*(2 : ℝ)^bits < (2 : ℝ)^w :=
    (mul_le_mul_of_nonneg_right (by linarith : M+e ≤ M+1) (by positivity)).trans_lt capacity
  obtain ⟨joined,hj,hclose⟩ := filled_stable bits a (blank w 9) s l (fun _ _ => 0) seam α 0 γ M
    ha₀ le_rfl ha hblank hs hpart full_bound (hcap _ (by linarith)) (hcap _ (by linarith))
  have hclose' : closeTo bits joined (joinExact l (fun _ _ => 0) seam) (α+γ) := by
    simpa only [agrees,closeTo,add_zero] using hclose
  obtain ⟨out,ho,he⟩ := eliminate_stable bits joined _ [0,1,2,3,4,5] M (α+γ) hM
    (add_nonneg ha₀ hγ) trace hclose' small capacity
  exact ⟨out,by simp only [close,hj,ho],he⟩


/-- A successful wrap initialization followed by the six checked
    closing pivots produces the actual exact-endpoint approximation. -/
theorem wrap_stable (k : ℕ) (m : Mode k) (a : Segment k) (bits : ℕ)
    (l : Entries (Fin 9)) (seam : Entries (Fin 15)) (α γ M : ℝ)
    (ha : agrees bits a.table l α) (ha₀ : 0 ≤ α) (hγ : 0 ≤ γ) (hM : 1 ≤ M)
    (cells_valid : ∀ i j, ∃ cell, (PublicStripGenerator.wrapCell k m a i j).value = some cell ∧
      |(evaluate cell.code : ℝ)/(2 : ℝ)^bits-seam i j| ≤ γ)
    (partial_bound : ∀ i j, |liftEntry leftPort l i j| ≤ M)
    (full_bound : ∀ i j, |joinExact l (fun _ _ => 0) seam i j| ≤ M)
    (trace : BoundedTrace M (joinExact l (fun _ _ => 0) seam) [0,1,2,3,4,5])
    (small : Margin bits M (α+γ) 6 ≤ 1/2)
    (capacity : (M+1)*(2 : ℝ)^bits < (2 : ℝ)^(width k)) :
    ∃ s out, (fill (PublicStripGenerator.wrapCell k m a) (cells 15) (blank (width k) 15)).value =
      some s ∧ (close a.table s).value = some out ∧
      agrees bits out (exactRun (joinExact l (fun _ _ => 0) seam) [0,1,2,3,4,5])
        (Margin bits M (α+γ) 6) := by
  obtain ⟨s,hs⟩ := fill_exists (PublicStripGenerator.wrapCell k m a) (cells 15) (blank _ _)
    (fun i j _ => by obtain ⟨c,hc,_⟩ := cells_valid i j; exact ⟨c,hc⟩)
  have hc : agrees bits s seam γ := by
    intro i j
    obtain ⟨c,hc,h⟩ := cells_valid i j
    have hf := fill_spec _ (cells 15) _ s i j hs (mem_cells 15 i j)
    rw [hc] at hf
    rw [Option.some.inj hf] at h
    exact h
  obtain ⟨out,ho,hout⟩ := close_stable bits a.table s l seam α γ M ha hc ha₀ hγ hM
    partial_bound full_bound trace small capacity
  exact ⟨s,out,hs,ho,hout⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentMergeStability
