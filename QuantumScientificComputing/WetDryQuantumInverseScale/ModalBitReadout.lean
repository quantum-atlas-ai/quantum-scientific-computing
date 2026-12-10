module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicSegmentSchedule
import Mathlib.Tactic.Ring

/-!

The rounded outputs are read from the executed tables. The accumulator
charges both the bin multiplier and the addition into the contact sum.
It reads a single list node per mode and detects a failed block.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalBitReadout

open SegmentGenerator FrequencyBlocks PublicSegmentSchedule
open MeteredBitRuntime (Run)
open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)

def natDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | width+1, a => (a%2 == 1)::natDigits width (a/2)

theorem natDigits_length (w a : ℕ) : (natDigits w a).length = w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp only [natDigits,List.length_cons,ih]

theorem natDigits_correct (w a : ℕ) (h : a < 2^w) :
    BitArithmetic.decode (natDigits w a) = a := by
  induction w generalizing a with
  | zero => simp [natDigits,BitArithmetic.decode] at *; omega
  | succ w ih =>
    have h₀ : a/2 < 2^w :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa only [pow_succ] using h)
    simp only [natDigits,BitArithmetic.decode,ih _ h₀]
    unfold BitArithmetic.bit
    have hm : a%2 < 2 := Nat.mod_lt _ (by decide)
    have he := Nat.div_add_mod a 2
    by_cases h' : a%2 = 1
    · simp only [h',beq_self_eq_true,ite_true]
      omega
    · have hz : a%2 = 0 := by omega
      simp only [hz,show ((0 : ℕ) == 1) = false by decide, Bool.false_eq_true,ite_false]
      omega

def natural (w a : ℕ) : Slot w :=
  ⟨⟨false,⟨natDigits w a,w,natDigits_length w a⟩⟩,le_rfl⟩

theorem natural_correct (w a : ℕ) (h : a < 2^w) :
    evaluate (natural w a).code = a := by
  change ((BitArithmetic.decode (natDigits w a) : ℕ) : ℤ) = a
  rw [natDigits_correct w a h]

def multiplySlots {w : ℕ} (a b : Slot w) : Run (Option (Slot w)) :=
  let product := MeteredBitRuntime.Signed.multiply a.code b.code
  let out := BoundedSchurWord.pack w product.value
  ⟨out.value,product.work+out.work⟩

theorem multiplySlots_correct {w : ℕ} (a b out : Slot w)
    (h : (multiplySlots a b).value = some out) :
    evaluate out.code = evaluate a.code*evaluate b.code := by
  rw [BoundedSchurWord.pack_correct _ _ _ h, MeteredBitRuntime.Signed.multiply_result,
    SizedSignedRuntime.multiply_correct]

theorem multiplySlots_bounded {w : ℕ} (a b : Slot w) :
    (multiplySlots a b).work ≤ 128*(w+1)^2 := by
  obtain ⟨h₀,h₁⟩ :=
    MeteredBitRuntime.Signed.multiply_bounded a.code b.code w a.bounded b.bounded
  dsimp only [multiplySlots]
  rw [BoundedSchurWord.pack_cost]
  nlinarith

structure Output (w : ℕ) where
  drive : Slot w
  mixed : Slot w
  contactSum : Slot w

def Output.zero (w : ℕ) : Output w :=
  ⟨BoundedSchurWord.zero w,BoundedSchurWord.zero w,BoundedSchurWord.zero w⟩

/-- Fold both members of a positive-frequency pair, with a single charge
    for each of the exceptional modes. -/
def multiplicity (nyquist : ℕ) (mode : Bin) : ℕ :=
  if mode.first = 0 ∨ mode.first = nyquist then 1 else 2*mode.width

def addMode {w : ℕ} (nyquist : ℕ) (mode : Bin) (table : Table w 15) (acc : Output w) :
    Run (Option (Output w)) :=
  let count := natural w (multiplicity nyquist mode)
  let term := multiplySlots count (look table 13 13)
  let overhead := 16*(w+1)^2
  match term.value with
  | none => ⟨none,term.work+overhead⟩
  | some value =>
    let out := addSlots acc.contactSum value
    let result := out.value.map fun next =>
      if mode.first = 0 then ⟨look table 12 12,look table 14 13,next⟩
      else {acc with contactSum := next}
    ⟨result,term.work+out.work+overhead⟩

def additionBound (w : ℕ) : ℕ := 256*(w+1)^2

theorem addMode_bounded {w : ℕ} (nyquist : ℕ) (mode : Bin) (table : Table w 15)
    (acc : Output w) : (addMode nyquist mode table acc).work ≤ additionBound w := by
  have h := multiplySlots_bounded (natural w (multiplicity nyquist mode)) (look table 13 13)
  dsimp only [addMode]
  unfold additionBound
  split
  · dsimp only []
    omega
  · rename_i value hv
    have he := addSlots_bounded acc.contactSum value
    dsimp only []
    nlinarith

theorem addMode_correct {w : ℕ} (nyquist : ℕ) (mode : Bin) (table : Table w 15)
    (acc out : Output w) (h : (addMode nyquist mode table acc).value = some out)
    (fits : multiplicity nyquist mode < 2^w) :
    evaluate out.contactSum.code = evaluate acc.contactSum.code+
      (multiplicity nyquist mode : ℤ)*payload table 13 13 := by
  dsimp only [addMode] at h
  split at h
  · contradiction
  · rename_i value hv
    cases he : (addSlots acc.contactSum value).value with
    | none => simp [he] at h
    | some next =>
      have hp := multiplySlots_correct _ _ value hv
      rw [natural_correct w _ fits] at hp
      have hs := addSlots_correct acc.contactSum value next he
      simp only [he,Option.map_some] at h
      have ho := Option.some.inj h
      rw [← ho]
      split <;> exact hs.trans (congrArg (evaluate acc.contactSum.code+ ·) hp)

def collect {w : ℕ} (nyquist : ℕ) :
    List (Bin × Option (Table w 15)) → Output w → Run (Option (Output w))
  | [], acc => ⟨some acc,1⟩
  | (_,none)::_, _ => ⟨none,1⟩
  | (mode,some table)::rest, acc =>
    let out := addMode nyquist mode table acc
    match out.value with
    | none => ⟨none,out.work+2⟩
    | some next =>
      let tail := collect nyquist rest next
      ⟨tail.value,out.work+tail.work+2⟩

theorem collect_bounded {w : ℕ} (nyquist : ℕ)
    (input : List (Bin × Option (Table w 15))) (acc : Output w) :
    (collect nyquist input acc).work ≤ 1+input.length*(additionBound w+2) := by
  induction input generalizing acc with
  | nil => simp [collect]
  | cons pair rest ih =>
    obtain ⟨mode,table⟩ := pair
    cases table with
    | none => simp [collect]
    | some table =>
      have h := addMode_bounded nyquist mode table acc
      dsimp only [collect,List.length_cons]
      rw [Nat.add_mul,one_mul]
      split
      · dsimp only []
        omega
      · rename_i next hn
        have ht := ih next
        dsimp only []
        omega


/-- The bin pass computes the multiplicity-weighted Gram sum of the
    returned tables with exact integer arithmetic after each resize. -/
theorem collect_correct {w : ℕ} (nyquist : ℕ) (input : List (Bin × Option (Table w 15)))
    (acc out : Output w) (h : (collect nyquist input acc).value = some out)
    (fits : ∀ mode table, (mode,table) ∈ input → multiplicity nyquist mode < 2^w) :
    evaluate out.contactSum.code = evaluate acc.contactSum.code+
      (input.map (fun pair => (pair.2.map fun table =>
        (multiplicity nyquist pair.1 : ℤ)*payload table 13 13).getD 0)).sum := by
  induction input generalizing acc with
  | nil =>
    have he : acc = out := Option.some.inj h
    rw [← he]
    simp
  | cons pair rest ih =>
    obtain ⟨mode,tab⟩ := pair
    cases tab with
    | none => contradiction
    | some table =>
      dsimp only [collect] at h
      split at h
      · contradiction
      · rename_i next hn
        have hf := fits mode (some table) (List.mem_cons_self)
        have hs := addMode_correct nyquist mode table acc next hn hf
        have ht := ih next h (fun b t hm => fits b t (List.mem_cons_of_mem _ hm))
        rw [ht,hs]
        simp only [List.map_cons,List.sum_cons,Option.map_some,Option.getD_some,add_assoc]

theorem visit_length {w : ℕ} (k : ℕ) (b : Bin) (s : Stream w) :
    (visit k b s).completed.length = s.completed.length+1 := by
  cases s with
  | mk pending ready work => cases pending <;> rfl

theorem band_length {w : ℕ} (k n t fuel offset : ℕ) (s : Stream w) :
    (foldBins (visit k) n t fuel offset s).completed.length = s.completed.length+fuel := by
  induction fuel generalizing offset s with
  | zero => exact (Nat.add_zero _).symm
  | succ fuel ih => rw [foldBins,ih,visit_length]; omega

theorem levels_length {w : ℕ} (k d fuel q : ℕ) (hd : 0 < d) (s : Stream w) :
    (foldLevels d (visit k) fuel q s).completed.length ≤ s.completed.length+fuel*(2*d) := by
  induction fuel generalizing q s with
  | zero => simp [foldLevels]
  | succ fuel ih =>
    rw [foldLevels,foldLevel,Nat.succ_mul]
    have hh := ih (q+1) (foldBins (visit k) (span q) (stride d q) (count d q) 0 s)
    rw [band_length] at hh
    have h := count_le d q hd
    omega

theorem run_length (k : ℕ) (input : List (Layout (width k))) :
    (PublicSegmentSchedule.run k input).completed.length ≤ 2+k*(2*scale k) := by
  have hd : 0 < scale k := by unfold scale; positivity
  unfold PublicSegmentSchedule.run
  have h := levels_length k (scale k) (k-1) 0 hd
    (visit k ⟨2^(k-1),1⟩ (visit k ⟨0,1⟩ (⟨input,[],0⟩ : Stream (width k))))
  rw [visit_length,visit_length] at h
  have hm := Nat.mul_le_mul_right (2*scale k) (Nat.sub_le k 1)
  change (foldLevels (scale k) (visit k) (k-1) 0
    (visit k ⟨2^(k-1),1⟩ (visit k ⟨0,1⟩ ⟨input,[],0⟩))).completed.length ≤ 0+1+1+_ at h
  exact h.trans (Nat.add_le_add_left hm 2)

/-- Run the scheduler once and charge the actual pass that consumes its
    outputs. The value consumed by callers comes from the same pass. -/
def run (k : ℕ) (input : List (Layout (width k))) : Run (Option (Output (width k))) :=
  let generated := PublicSegmentSchedule.run k input
  let result := collect (2^(k-1)) generated.completed (Output.zero (width k))
  ⟨result.value,generated.work+result.work⟩

def totalBound (k : ℕ) : ℕ :=
  batchBound k+1+(2+k*(2*scale k))*(additionBound (width k)+2)

theorem run_bounded (k : ℕ) (input : List (Layout (width k))) :
    (run k input).work ≤ totalBound k := by
  have h := PublicSegmentSchedule.run_bounded k input
  have hl := run_length k input
  have hb := collect_bounded (2^(k-1)) (PublicSegmentSchedule.run k input).completed (Output.zero (width k))
  have hm := Nat.mul_le_mul_right (additionBound (width k)+2) hl
  dsimp only [run,totalBound]
  omega

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalBitReadout
