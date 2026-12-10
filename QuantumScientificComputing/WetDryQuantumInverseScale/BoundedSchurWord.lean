module

public import QuantumScientificComputing.WetDryQuantumInverseScale.MeteredBitRuntime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!

Bounded word slots for a reusable Schur record. Every resize explicitly
visits the requested digits and checks the excess. A successful slot
write preserves the integer result exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.BoundedSchurWord

open BitArithmetic (decode bit)
open SizedBitRuntime (Word low high)
open MeteredBitRuntime (Run)
open SizedSignedRuntime (evaluate nonzero)

def splitDigits : ℕ → List Bool → List Bool × List Bool
  | 0, a => ([], a)
  | w+1, a =>
    let out := splitDigits w (high a)
    (low a::out.1,out.2)

theorem split_width (w : ℕ) (a : List Bool) : (splitDigits w a).1.length = w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp only [splitDigits,List.length_cons,ih]

theorem split_tail (w : ℕ) (a : List Bool) : (splitDigits w a).2.length ≤ a.length := by
  induction w generalizing a with
  | zero => exact le_rfl
  | succ w ih =>
    change (splitDigits w (high a)).2.length ≤ a.length
    refine (ih _).trans ?_
    cases a <;> simp [high]

theorem split_decode (w : ℕ) (a : List Bool) :
    decode a = decode (splitDigits w a).1+2^w*decode (splitDigits w a).2 := by
  induction w generalizing a with
  | zero => simp [splitDigits,decode]
  | succ w ih =>
    conv_lhs => rw [SizedBitRuntime.decode_split a,ih (high a)]
    simp only [splitDigits,decode,pow_succ]
    ring

structure Slot (w : ℕ) where
  code : SizedSignedRuntime.Word
  bounded : code.magnitude.width ≤ w

def zero (w : ℕ) : Slot w := ⟨⟨false,SizedBitRuntime.zero⟩,Nat.zero_le _⟩

def pack (w : ℕ) (x : SizedSignedRuntime.Word) : Run (Option (Slot w)) :=
  let parts := splitDigits w x.magnitude.bits
  let code : Word := ⟨parts.1,w,split_width w x.magnitude.bits⟩
  let result := if nonzero parts.2 then none else some ⟨⟨x.negative,code⟩,le_rfl⟩
  ⟨result,8*(w+1)+x.magnitude.width+2⟩

theorem pack_cost (w : ℕ) (x : SizedSignedRuntime.Word) :
    (pack w x).work = 8*(w+1)+x.magnitude.width+2 := rfl

private theorem nonzero_iff (x : List Bool) : nonzero x = true ↔ 0 < decode x :=
  SizedSignedRuntime.nonzero_correct ⟨x,x.length,rfl⟩

theorem pack_correct (w : ℕ) (x : SizedSignedRuntime.Word) (out : Slot w)
    (h : (pack w x).value = some out) : evaluate out.code = evaluate x := by
  dsimp only [pack] at h
  split at h
  · contradiction
  · rename_i no
    have hz : decode (splitDigits w x.magnitude.bits).2 = 0 := by
      by_contra! hp
      exact no ((nonzero_iff _).2 (Nat.pos_of_ne_zero hp))
    injection h with hs
    rw [← hs]
    have hh := split_decode w x.magnitude.bits
    rw [hz,Nat.mul_zero,Nat.add_zero] at hh
    dsimp only [evaluate,SizedBitRuntime.value]
    rw [hh]

/-- Any signed number whose magnitude fits the fixed width succeeds
    independently of the amount of leading padding in its source. -/
theorem pack_exists (w : ℕ) (x : SizedSignedRuntime.Word)
    (h : SizedBitRuntime.value x.magnitude < 2^w) :
    ∃ out : Slot w, (pack w x).value = some out := by
  dsimp only [pack]
  split
  · rename_i nz
    have hp := (nonzero_iff _).1 nz
    have hb : 2^w ≤ 2^w*decode (splitDigits w x.magnitude.bits).2 :=
      Nat.le_mul_of_pos_right _ hp
    have hs := split_decode w x.magnitude.bits
    change decode x.magnitude.bits < 2^w at h
    omega
  · exact ⟨_,rfl⟩

def update {w : ℕ} (a b c x : Slot w) : Run (Option (Slot w)) :=
  let result := MeteredBitRuntime.Signed.schur a.code b.code c.code x.code
  let out := pack w result.value
  ⟨out.value,result.work+out.work⟩

theorem update_correct {w : ℕ} (a b c x out : Slot w) (hx : 0 < evaluate x.code)
    (h : (update a b c x).value = some out) :
    evaluate out.code = (evaluate a.code*evaluate x.code-evaluate b.code*evaluate c.code)/evaluate x.code := by
  rw [pack_correct _ _ _ h, MeteredBitRuntime.Signed.schur_correct _ _ _ _ hx]

def cellBound (w : ℕ) : ℕ := 2048*(w+1)^2

theorem update_bounded {w : ℕ} (a b c x : Slot w) : (update a b c x).work ≤ cellBound w := by
  let l := MeteredBitRuntime.Signed.multiply a.code x.code
  let r := MeteredBitRuntime.Signed.multiply b.code c.code
  let neg := MeteredBitRuntime.Signed.negate r.value
  let num := MeteredBitRuntime.Signed.add l.value neg.value
  let result := MeteredBitRuntime.Signed.divide num.value x.code
  have hl := MeteredBitRuntime.Signed.multiply_bounded a.code x.code w a.bounded x.bounded
  have hr := MeteredBitRuntime.Signed.multiply_bounded b.code c.code w b.bounded c.bounded
  have hneg : neg.value.magnitude.width ≤ 3*w := hr.1
  have hn := (MeteredBitRuntime.Signed.add_bounded l.value neg.value (3*w) hl.1 hneg).1
  have hx : x.code.magnitude.width ≤ 3*w+1 := by have h := x.bounded; omega
  have hwidth : result.value.magnitude.width ≤ 3*w+1+2 :=
    (MeteredBitRuntime.Signed.divide_bounded num.value x.code (3*w+1) hn hx).1
  have hw := MeteredBitRuntime.Signed.schur_bounded a.code b.code c.code x.code w
    a.bounded b.bounded c.bounded x.bounded
  have hsame : (MeteredBitRuntime.Signed.schur a.code b.code c.code x.code).value =
      result.value := rfl
  change (MeteredBitRuntime.Signed.schur a.code b.code c.code x.code).work+
    (pack w (MeteredBitRuntime.Signed.schur a.code b.code c.code x.code).value).work ≤ _
  rw [hsame,pack_cost]
  have hh : MeteredBitRuntime.Signed.cellBound w+8*(w+1)+(3*w+3)+2 ≤ cellBound w := by
    unfold MeteredBitRuntime.Signed.cellBound cellBound
    nlinarith
  omega

end QuantumScientificComputing.WetDryQuantumInverseScale.BoundedSchurWord
