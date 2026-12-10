module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SizedSignedRuntime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!

Work is charged on the same iterations that produce the result. The count
covers digit visits, Boolean gates, and the list cells read or emitted.
Widths are returned with the word. They are never recovered by a traversal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.MeteredBitRuntime

open SizedBitRuntime

structure Run (A : Type) where
  value : A
  work : ℕ

/-- Five gates per carry, room for both input digit accesses and the
    output cell, and constant entry and exit work. -/
def add (a b : Word) : Run Word :=
  ⟨SizedBitRuntime.add a b, 16*(max a.width b.width+1)⟩

/-- Seven gates per borrow and the same list accesses as addition. -/
def sub (a b : Word) : Run (Word × Bool) :=
  ⟨SizedBitRuntime.sub a b, 16*(max a.width b.width+1)⟩

theorem add_width (a b : Word) : (add a b).value.width = max a.width b.width+1 := rfl
theorem sub_width (a b : Word) : (sub a b).value.1.width = max a.width b.width := rfl

def multiplyRows (a : Word) : List Bool → Run Word
  | [] => ⟨zero,1⟩
  | digit::rest =>
    let prev := multiplyRows a rest
    let sum := add (shift false prev.value) (mask digit a)
    ⟨sum.value, prev.work+sum.work+4*(a.width+1)⟩

def multiply (a b : Word) : Run Word := multiplyRows a b.bits

theorem multiplyRows_result (a : Word) (b : List Bool) :
    (multiplyRows a b).value = SizedBitRuntime.multiplyRows a b := by
  induction b with
  | nil => rfl
  | cons b bs ih => simp only [multiplyRows, SizedBitRuntime.multiplyRows, add, ih]

theorem multiply_result (a b : Word) : (multiply a b).value = SizedBitRuntime.multiply a b :=
  multiplyRows_result a b.bits

theorem multiplyRows_width (a : Word) (b : List Bool) :
    (multiplyRows a b).value.width ≤ a.width+2*b.length := by
  induction b with
  | nil => simp [multiplyRows,zero]
  | cons hd tl ih =>
    change max ((multiplyRows a tl).value.width+1) a.width+1 ≤ a.width+2*(tl.length+1)
    omega

theorem multiply_bounded (a b : Word) (w : ℕ) (ha : a.width ≤ w) (hb : b.width ≤ w) :
    (multiply a b).value.width ≤ 3*w ∧
      (multiply a b).work ≤ 1+w*(64*(w+1)) := by
  have hw : ∀ bs : List Bool, bs.length ≤ w →
      (multiplyRows a bs).work ≤ 1+bs.length*(64*(w+1)) := by
    intro bs
    induction bs with
    | nil => simp [multiplyRows]
    | cons digit rest ih =>
      intro h
      have hl : rest.length ≤ w := by simp only [List.length_cons] at h; omega
      have hi := ih hl
      have heard := multiplyRows_width a rest
      have hm : max ((multiplyRows a rest).value.width+1) a.width ≤ 3*w+1 := by omega
      change (multiplyRows a rest).work+
        16*(max ((multiplyRows a rest).value.width+1) a.width+1)+4*(a.width+1) ≤
        1+(rest.length+1)*(64*(w+1))
      rw [Nat.add_mul, one_mul]
      omega
  have hbits : b.bits.length ≤ w := by rwa [b.width_eq]
  have hs := multiplyRows_width a b.bits
  refine ⟨by unfold multiply; omega, ?_⟩
  exact (hw b.bits hbits).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbits) _)

def divideStep (d r : Word) (b : Bool) : Run (Bool × Word) :=
  let next := shift b r
  let diff := sub next d
  let out := if diff.value.2 then (false,next) else (true,diff.value.1)
  ⟨out,diff.work+4⟩

theorem divideStep_result (d r : Word) (b : Bool) :
    (divideStep d r b).value = SizedBitRuntime.divideStep d r b := rfl

theorem divideStep_width (d r : Word) (b : Bool) :
    (divideStep d r b).value.2.width ≤ max (r.width+1) d.width := by
  dsimp only [divideStep]
  split
  · exact le_max_left _ _
  · exact le_rfl

def divideRows (d : Word) : List Bool → Word → Word → Run (Word × Word)
  | [], q, r => ⟨(q,r),1⟩
  | b::bs, q, r =>
    let s := divideStep d r b
    let tail := divideRows d bs (shift s.value.1 q) s.value.2
    ⟨tail.value,s.work+3+tail.work⟩

def divide (a d : Word) : Run (Word × Word) :=
  let out := divideRows d (reverseDigits a.bits []) zero zero
  ⟨out.value,out.work+2*(a.width+1)⟩

theorem divideRows_result (d : Word) (a : List Bool) (q r : Word) :
    (divideRows d a q r).value = SizedBitRuntime.divideRows d a q r := by
  induction a generalizing q r with
  | nil => rfl
  | cons b bs ih =>
    simp only [divideRows, SizedBitRuntime.divideRows, divideStep_result, ih]

theorem divide_result (a d : Word) : (divide a d).value = SizedBitRuntime.divide a d :=
  divideRows_result _ _ _ _

theorem divideRows_bounded (d : Word) (a : List Bool) (q r : Word) (w : ℕ)
    (hr : max r.width d.width+a.length ≤ w) :
    (divideRows d a q r).value.1.width = q.width+a.length ∧
    (divideRows d a q r).value.2.width ≤ w ∧
    (divideRows d a q r).work ≤ 1+a.length*(32*(w+1)) := by
  induction a generalizing q r with
  | nil =>
    have h : r.width ≤ w := (le_max_left r.width d.width).trans (by simpa using hr)
    simp [divideRows,h]
  | cons b bs ih =>
    have hm₀ : max (r.width+1) d.width ≤ max r.width d.width+1 := by
      have h₀ := le_max_left r.width d.width
      have h₁ := le_max_right r.width d.width
      omega
    have hwidth : max (divideStep d r b).value.2.width d.width+bs.length ≤ w := by
      have hs := (divideStep_width d r b).trans hm₀
      have hd' := le_max_right r.width d.width
      simp only [List.length_cons] at hr
      omega
    obtain ⟨h₀,h₁,h₂⟩ := ih (shift (divideStep d r b).value.1 q)
      (divideStep d r b).value.2 hwidth
    refine ⟨?_,h₁,?_⟩
    · change (divideRows d bs (shift (divideStep d r b).value.1 q)
        (divideStep d r b).value.2).value.1.width = q.width+(bs.length+1)
      rw [h₀]
      change q.width+1+bs.length = q.width+(bs.length+1)
      omega
    · have hm : max (r.width+1) d.width ≤ w := by
        simp only [List.length_cons] at hr
        omega
      change 16*(max (r.width+1) d.width+1)+4+3+
        (divideRows d bs (shift (divideStep d r b).value.1 q)
          (divideStep d r b).value.2).work ≤ 1+(bs.length+1)*(32*(w+1))
      rw [Nat.add_mul, one_mul]
      omega

theorem divide_bounded (a d : Word) (w : ℕ) (ha : a.width ≤ w) (hd : d.width ≤ w) :
    (divide a d).value.1.width = a.width ∧ (divide a d).value.2.width ≤ 2*w ∧
    (divide a d).work ≤ 1+w*(32*(2*w+1))+2*(w+1) := by
  let digits := reverseDigits a.bits []
  have hl : digits.length = a.width := by
    simp only [digits,reverseDigits_eq,List.append_nil,List.length_reverse,a.width_eq]
  have hw : max zero.width d.width+digits.length ≤ 2*w := by
    simp only [zero,Nat.zero_max,hl]
    omega
  obtain ⟨h₀,h₁,h₂⟩ := divideRows_bounded d digits zero zero (2*w) hw
  have hg : digits.length*(32*(2*w+1)) ≤ w*(32*(2*w+1)) :=
    Nat.mul_le_mul_right _ (hl.symm ▸ ha)
  exact ⟨by simpa only [divide,digits,zero,Nat.zero_add,hl] using h₀,h₁,by
    change (divideRows d digits zero zero).work+2*(a.width+1) ≤ _
    omega⟩


namespace Signed

open SizedSignedRuntime (evaluate)

def negate (a : SizedSignedRuntime.Word) : Run SizedSignedRuntime.Word :=
  ⟨SizedSignedRuntime.negate a,1⟩

def add (a b : SizedSignedRuntime.Word) : Run SizedSignedRuntime.Word :=
  if a.negative ^^ b.negative then
    let diff := MeteredBitRuntime.sub a.magnitude b.magnitude
    if diff.value.2 then
      let rev := MeteredBitRuntime.sub b.magnitude a.magnitude
      ⟨⟨b.negative,rev.value.1⟩,2+diff.work+rev.work⟩
    else ⟨⟨a.negative,diff.value.1⟩,2+diff.work⟩
  else
    let sum := MeteredBitRuntime.add a.magnitude b.magnitude
    ⟨⟨a.negative,sum.value⟩,2+sum.work⟩

theorem add_result (a b : SizedSignedRuntime.Word) : (add a b).value = SizedSignedRuntime.add a b := by
  dsimp only [add, SizedSignedRuntime.add, MeteredBitRuntime.add, MeteredBitRuntime.sub]
  split
  · split <;> rfl
  · rfl

theorem add_bounded (a b : SizedSignedRuntime.Word) (w : ℕ)
    (ha : a.magnitude.width ≤ w) (hb : b.magnitude.width ≤ w) :
    (add a b).value.magnitude.width ≤ w+1 ∧ (add a b).work ≤ 2+32*(w+1) := by
  have hab : max a.magnitude.width b.magnitude.width ≤ w := max_le ha hb
  have hba : max b.magnitude.width a.magnitude.width ≤ w := max_le hb ha
  dsimp only [add]
  split
  · split <;> simp only [MeteredBitRuntime.sub, SizedBitRuntime.sub] <;> omega
  · simp only [MeteredBitRuntime.add,SizedBitRuntime.add]
    omega

def multiply (a b : SizedSignedRuntime.Word) : Run SizedSignedRuntime.Word :=
  let out := MeteredBitRuntime.multiply a.magnitude b.magnitude
  ⟨⟨a.negative ^^ b.negative,out.value⟩,out.work+1⟩

theorem multiply_result (a b : SizedSignedRuntime.Word) : (multiply a b).value = SizedSignedRuntime.multiply a b := by
  simp only [multiply,SizedSignedRuntime.multiply,MeteredBitRuntime.multiply_result]

theorem multiply_bounded (a b : SizedSignedRuntime.Word) (w : ℕ)
    (ha : a.magnitude.width ≤ w) (hb : b.magnitude.width ≤ w) :
    (multiply a b).value.magnitude.width ≤ 3*w ∧
      (multiply a b).work ≤ 2+w*(64*(w+1)) := by
  have h := MeteredBitRuntime.multiply_bounded a.magnitude b.magnitude w ha hb
  exact ⟨h.1,by dsimp only [multiply]; omega⟩

def divide (a d : SizedSignedRuntime.Word) : Run SizedSignedRuntime.Word :=
  let dr := MeteredBitRuntime.divide a.magnitude d.magnitude
  let cost := dr.work+dr.value.2.width+2
  if a.negative && SizedSignedRuntime.nonzero dr.value.2.bits then
    let bump := MeteredBitRuntime.add dr.value.1 one
    ⟨⟨true,bump.value⟩,cost+bump.work⟩
  else ⟨⟨a.negative,dr.value.1⟩,cost⟩

theorem divide_result (a d : SizedSignedRuntime.Word) : (divide a d).value = SizedSignedRuntime.divide a d := by
  dsimp only [divide, SizedSignedRuntime.divide]
  rw [MeteredBitRuntime.divide_result]
  split <;> rfl

theorem divide_bounded (a d : SizedSignedRuntime.Word) (w : ℕ)
    (ha : a.magnitude.width ≤ w) (hd : d.magnitude.width ≤ w) :
    (divide a d).value.magnitude.width ≤ w+2 ∧
      (divide a d).work ≤ 1+w*(32*(2*w+1))+20*w+36 := by
  obtain ⟨h₀,h₁,h₂⟩ := MeteredBitRuntime.divide_bounded a.magnitude d.magnitude w ha hd
  have hm : max (MeteredBitRuntime.divide a.magnitude d.magnitude).value.1.width one.width ≤ w+1 :=
    max_le (by omega) (by change 1 ≤ w+1; omega)
  dsimp only [divide]
  split
  · simp only [MeteredBitRuntime.add,SizedBitRuntime.add]
    omega
  · dsimp only []
    omega

def schur (a b c x : SizedSignedRuntime.Word) : Run SizedSignedRuntime.Word :=
  let left := multiply a x
  let right := multiply b c
  let negative := negate right.value
  let num := add left.value negative.value
  let out := divide num.value x
  ⟨out.value,left.work+right.work+negative.work+num.work+out.work⟩

theorem schur_result (a b c x : SizedSignedRuntime.Word) :
    (schur a b c x).value = SizedSignedRuntime.schur a b c x := by
  simp only [schur,SizedSignedRuntime.schur,divide_result, add_result,
    negate,multiply_result]

theorem schur_correct (a b c x : SizedSignedRuntime.Word) (hx : 0 < evaluate x) :
    evaluate (schur a b c x).value = (evaluate a*evaluate x-evaluate b*evaluate c)/evaluate x := by
  rw [schur_result, SizedSignedRuntime.schur_correct _ _ _ _ hx]

/-- One shared bound covers all actual signed gate, digit, and cell work
    before a fixed-point cell is written back to the record. -/
def cellBound (w : ℕ) : ℕ := 1024*(w+1)^2

theorem schur_bounded (a b c x : SizedSignedRuntime.Word) (w : ℕ)
    (ha : a.magnitude.width ≤ w) (hb : b.magnitude.width ≤ w)
    (hc : c.magnitude.width ≤ w) (hx : x.magnitude.width ≤ w) :
    (schur a b c x).work ≤ cellBound w := by
  let l := multiply a x
  let r := multiply b c
  let neg := negate r.value
  let num := add l.value neg.value
  let result := divide num.value x
  have hl := multiply_bounded a x w ha hx
  have hr := multiply_bounded b c w hb hc
  have hneg : neg.value.magnitude.width = r.value.magnitude.width := rfl
  have hnum := add_bounded l.value neg.value (3*w) hl.1 ((hneg.symm ▸ hr.1))
  have hx' : x.magnitude.width ≤ 3*w+1 := by omega
  have hout := divide_bounded num.value x (3*w+1) hnum.1 hx'
  have hnegWork : neg.work = 1 := rfl
  change l.work+r.work+neg.work+num.work+result.work ≤ cellBound w
  rw [hnegWork]
  have h : 2*(2+w*(64*(w+1)))+1+(2+32*(3*w+1))+
      (1+(3*w+1)*(32*(2*(3*w+1)+1))+20*(3*w+1)+36) ≤ cellBound w := by
    unfold cellBound
    nlinarith
  have h₀ : l.work ≤ 2+w*(64*(w+1)) := hl.2
  have h₁ : r.work ≤ 2+w*(64*(w+1)) := hr.2
  have h₂ : num.work ≤ 2+32*(3*w+1) := hnum.2
  have h₃ : result.work ≤ 1+(3*w+1)*(32*(2*(3*w+1)+1))+20*(3*w+1)+36 := hout.2
  omega

end Signed

end QuantumScientificComputing.WetDryQuantumInverseScale.MeteredBitRuntime
