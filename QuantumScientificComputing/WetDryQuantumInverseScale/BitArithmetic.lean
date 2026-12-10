module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Bit operations for public integer elimination. Every primitive instruction
acts on one or two Boolean wires. The cost is the size of the emitted tape.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.BitArithmetic

/-- Each instruction is one actual Boolean operation. -/
inductive Gate
  | xor
  | and
  | or
  | not
  deriving DecidableEq

def Gate.apply (g : Gate) (a b : Bool) : Bool :=
  match g with
  | .xor => a ^^ b
  | .and => a && b
  | .or => a || b
  | .not => !a

/-- An executed bit program and the value it returned. -/
structure Run (α : Type*) where
  value : α
  tape : List Gate

def empty {α : Type*} (value : α) : Run α := ⟨value,[]⟩

def bit (a : Bool) : ℕ := if a then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

/-- Bits are stored least significant first. Leading padding is permitted. -/
def decode : List Bool → ℕ
  | [] => 0
  | a::as => bit a+2*decode as

/-- This uses one shared XOR between the two output paths. -/
def adder (a b carry : Bool) : Run (Bool × Bool) :=
  let x := Gate.xor.apply a b
  let sum := Gate.xor.apply x carry
  let c₀ := Gate.and.apply a b
  let c₁ := Gate.and.apply x carry
  ⟨(sum, Gate.or.apply c₀ c₁), [.xor,.xor,.and,.and,.or]⟩

theorem adder_correct (a b c : Bool) :
    bit (adder a b c).value.1 + 2*bit (adder a b c).value.2 = bit a+bit b+bit c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A borrow bit accompanies the result of the one-bit subtraction. -/
def subtractor (a b borrow : Bool) : Run (Bool × Bool) :=
  let x := Gate.xor.apply a b
  let diff := Gate.xor.apply x borrow
  let c₀ := Gate.and.apply (Gate.not.apply a false) b
  let c₁ := Gate.and.apply (Gate.not.apply x false) borrow
  ⟨(diff, Gate.or.apply c₀ c₁), [.xor,.xor,.not,.and,.not,.and,.or]⟩

theorem subtractor_correct (a b c : Bool) :
    bit a+2*bit (subtractor a b c).value.2 =
      bit b+bit c+bit (subtractor a b c).value.1 := by
  cases a <;> cases b <;> cases c <;> decide

/-- Pad a word to a public width with zero bits. -/
def pad (w : ℕ) (a : List Bool) : List Bool := a ++ List.replicate (w-a.length) false

theorem decode_pad (w : ℕ) (a : List Bool) : decode (pad w a) = decode a := by
  have hzero (n : ℕ) : decode (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, decode, bit, ih]
  unfold pad
  generalize w-a.length = z
  induction a with
  | nil => exact hzero _
  | cons a rest ih => simp only [List.cons_append, decode, ih]

theorem pad_length (w : ℕ) (a : List Bool) (h : a.length ≤ w) :
    (pad w a).length = w := by simp [pad]; omega

/-- Process two equal-width words from low to high, keeping the final carry. -/
def addCarry : List Bool → List Bool → Bool → Run (List Bool)
  | a::as, b::bs, c =>
    let next := adder a b c
    let tail := addCarry as bs next.value.2
    ⟨next.value.1::tail.value,next.tape++tail.tape⟩
  | _, _, c => empty [c]

theorem addCarry_correct (a b : List Bool) (c : Bool) (hw : a.length = b.length) :
    decode (addCarry a b c).value = decode a+decode b+bit c := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [addCarry, empty, decode]
  | cons a as ih =>
    cases b with
    | nil => simp at hw
    | cons b bs =>
      have h : as.length = bs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hw
      simp only [addCarry, decode]
      rw [ih bs _ h]
      have hbit := adder_correct a b c
      omega

theorem addCarry_length (a b : List Bool) (c : Bool) (hw : a.length = b.length) :
    (addCarry a b c).value.length = a.length+1 ∧ (addCarry a b c).tape.length = 5*a.length := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [addCarry, empty]
  | cons a as ih =>
    cases b with
    | nil => simp at hw
    | cons b bs =>
      have h : as.length = bs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hw
      have ⟨h₀,h₁⟩ := ih bs (adder a b c).value.2 h
      constructor
      · change (addCarry as bs (adder a b c).value.2).value.length+1 = as.length+1+1
        rw [h₀]
      · change ((adder a b c).tape++(addCarry as bs (adder a b c).value.2).tape).length =
          5*(as.length+1)
        rw [List.length_append, h₁]
        change 5+5*as.length = 5*(as.length+1)
        omega

/-- Unsigned sum with enough room for its leading carry. -/
def add (a b : List Bool) : Run (List Bool) :=
  let width := max a.length b.length
  addCarry (pad width a) (pad width b) false

theorem add_correct (a b : List Bool) : decode (add a b).value = decode a+decode b := by
  unfold add
  rw [addCarry_correct _ _ _ (by rw [pad_length _ _ (le_max_left _ _), pad_length _ _ (le_max_right _ _)])]
  simp only [decode_pad, bit_false, Nat.add_zero]

theorem add_length (a b : List Bool) :
    (add a b).value.length = max a.length b.length+1 ∧
    (add a b).tape.length = 5*max a.length b.length := by
  unfold add
  obtain ⟨h₀,h₁⟩ := addCarry_length (pad (max a.length b.length) a)
    (pad (max a.length b.length) b) false
    (by rw [pad_length _ _ (le_max_left _ _), pad_length _ _ (le_max_right _ _)])
  simp only [pad_length _ _ (le_max_left _ _)] at h₀ h₁
  exact ⟨h₀,h₁⟩

/-- The low bits and the final borrow from unsigned subtraction. -/
def subBorrow : List Bool → List Bool → Bool → Run (List Bool × Bool)
  | a::as, b::bs, c =>
    let next := subtractor a b c
    let tail := subBorrow as bs next.value.2
    ⟨(next.value.1::tail.value.1,tail.value.2),next.tape++tail.tape⟩
  | _, _, c => empty ([],c)

theorem subBorrow_correct (a b : List Bool) (c : Bool) (hw : a.length = b.length) :
    decode a+2^a.length*bit (subBorrow a b c).value.2 =
      decode b+bit c+decode (subBorrow a b c).value.1 := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [subBorrow, empty, decode]
  | cons a as ih =>
    cases b with
    | nil => simp at hw
    | cons b bs =>
      have h : as.length = bs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hw
      have ht := ih bs (subtractor a b c).value.2 h
      simp only [subBorrow, decode, List.length_cons, pow_succ]
      rw [Nat.mul_right_comm (2^as.length) 2]
      have hbit := subtractor_correct a b c
      omega

theorem subBorrow_length (a b : List Bool) (c : Bool) (hw : a.length = b.length) :
    (subBorrow a b c).value.1.length = a.length ∧ (subBorrow a b c).tape.length = 7*a.length := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [subBorrow, empty]
  | cons a as ih =>
    cases b with
    | nil => simp at hw
    | cons b bs =>
      have h : as.length = bs.length := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hw
      have ⟨h₀,h₁⟩ := ih bs (subtractor a b c).value.2 h
      constructor
      · change (subBorrow as bs (subtractor a b c).value.2).value.1.length+1 = as.length+1
        rw [h₀]
      · change ((subtractor a b c).tape++(subBorrow as bs (subtractor a b c).value.2).tape).length =
          7*(as.length+1)
        rw [List.length_append, h₁]
        change 7+7*as.length = 7*(as.length+1)
        omega

theorem decode_lt (a : List Bool) : decode a < 2^a.length := by
  induction a with
  | nil => decide
  | cons a as ih =>
    cases a <;> simp only [decode, bit_false, bit_true, List.length_cons, pow_succ] <;> omega

/-- Subtraction both calculates the low bits and performs the comparison. -/
def subtract (a b : List Bool) : Run (List Bool × Bool) :=
  let width := max a.length b.length
  subBorrow (pad width a) (pad width b) false

theorem subtract_compare (a b : List Bool) : (subtract a b).value.2 = false ↔ decode b ≤ decode a := by
  let width := max a.length b.length
  have hl := pad_length width a (le_max_left _ _)
  have hr := pad_length width b (le_max_right _ _)
  have he := subBorrow_correct (pad width a) (pad width b) false (hl.trans hr.symm)
  rw [decode_pad, decode_pad, hl] at he
  have hk := (subBorrow_length (pad width a) (pad width b) false (hl.trans hr.symm)).1
  rw [hl] at hk
  have hd := decode_lt (subBorrow (pad width a) (pad width b) false).value.1
  rw [hk] at hd
  change (subBorrow (pad width a) (pad width b) false).value.2 = false ↔ _
  cases hb : (subBorrow (pad width a) (pad width b) false).value.2 <;>
    simp [hb] at he ⊢ <;> omega

theorem subtract_correct (a b : List Bool) (h : decode b ≤ decode a) :
    decode (subtract a b).value.1 = decode a-decode b := by
  let width := max a.length b.length
  have hl := pad_length width a (le_max_left _ _)
  have hr := pad_length width b (le_max_right _ _)
  have he := subBorrow_correct (pad width a) (pad width b) false (hl.trans hr.symm)
  have hz := (subtract_compare a b).2 h
  change (subBorrow (pad width a) (pad width b) false).value.2 = false at hz
  rw [decode_pad, decode_pad, hz] at he
  change decode (subBorrow (pad width a) (pad width b) false).value.1 = _
  simp only [bit_false, Nat.mul_zero] at he
  omega

theorem subtract_length (a b : List Bool) :
    (subtract a b).value.1.length = max a.length b.length ∧
    (subtract a b).tape.length = 7*max a.length b.length := by
  unfold subtract
  obtain ⟨h₀,h₁⟩ := subBorrow_length (pad (max a.length b.length) a)
    (pad (max a.length b.length) b) false
    (by rw [pad_length _ _ (le_max_left _ _), pad_length _ _ (le_max_right _ _)])
  simp only [pad_length _ _ (le_max_left _ _)] at h₀ h₁
  exact ⟨h₀,h₁⟩

/-- AND each multiplicand digit against the current multiplier bit. -/
def mask (b : Bool) (a : List Bool) : Run (List Bool) :=
  ⟨a.map (Gate.and.apply b), List.replicate a.length .and⟩

theorem mask_correct (b : Bool) (a : List Bool) : decode (mask b a).value = bit b*decode a := by
  induction a with
  | nil => simp [mask, decode]
  | cons x as ih =>
    cases b <;> simp_all [mask, decode, Gate.apply]

/-- Schoolbook multiplication on the actual Boolean digits. A shift is a
    change of wiring, and each mask/adder operation is counted. -/
def multiply (a : List Bool) : List Bool → Run (List Bool)
  | [] => empty []
  | b::bs =>
    let higher := multiply a bs
    let row := mask b a
    let sum := add (false::higher.value) row.value
    ⟨sum.value,higher.tape++row.tape++sum.tape⟩

theorem multiply_correct (a b : List Bool) :
    decode (multiply a b).value = decode a*decode b := by
  induction b with
  | nil => simp [multiply, decode, empty]
  | cons b bs ih =>
    simp only [multiply, add_correct, decode, mask_correct, bit_false, Nat.zero_add, ih]
    ring

theorem multiply_cost (a b : List Bool) :
    (multiply a b).value.length ≤ a.length+2*b.length ∧
    (multiply a b).tape.length ≤ (6*a.length+10*b.length+5)*b.length := by
  induction b with
  | nil => simp [multiply, empty]
  | cons b bs ih =>
    let hi := multiply a bs
    let m := a.length
    let k := bs.length
    have hm : (mask b a).value.length = m := by simp [mask, m]
    have ht : (mask b a).tape.length = m := List.length_replicate
    have hm' : max (false::hi.value).length (mask b a).value.length ≤ m+2*k+1 := by
      rw [hm, List.length_cons]
      exact max_le (by have := ih.1; dsimp only [m,k,hi] at *; omega) (by omega)
    have h := add_length (false::hi.value) (mask b a).value
    obtain ⟨h₀,h₁⟩ := ih
    change hi.value.length ≤ m+2*k at h₀
    change hi.tape.length ≤ (6*m+10*k+5)*k at h₁
    change (add (false::hi.value) (mask b a).value).value.length ≤ m+2*(k+1) ∧
      (hi.tape++(mask b a).tape++(add (false::hi.value) (mask b a).value).tape).length ≤
        (6*m+10*(k+1)+5)*(k+1)
    constructor
    · rw [h.1]; omega
    · rw [List.length_append,List.length_append,ht,h.2]
      have hx : 5*max (false::hi.value).length (mask b a).value.length ≤
          5*(m+2*k+1) := Nat.mul_le_mul_left 5 hm'
      calc
        _ ≤ (6*m+10*k+5)*k + m +5*(m+2*k+1) := by omega
        _ = (6*m+10*k+5)*(k+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Process the next numerator bit, comparing the shifted remainder to the
    divisor with the same subtractor that computes the new remainder. -/
def divideStep (d r : List Bool) (b : Bool) : Run (Bool × List Bool) :=
  let s := subtract (b::r) d
  let take := Gate.not.apply s.value.2 false
  ⟨(take, if take then s.value.1 else b::r),s.tape++[.not]⟩

theorem divideStep_correct (d r : List Bool) (b : Bool) (_hd : 0 < decode d)
    (hr : decode r < decode d) :
    decode (b::r) = bit (divideStep d r b).value.1*decode d +
      decode (divideStep d r b).value.2 ∧ decode (divideStep d r b).value.2 < decode d := by
  have hb : bit b ≤ 1 := by cases b <;> decide
  by_cases h : decode d ≤ decode (b::r)
  · have ht := (subtract_compare (b::r) d).2 h
    have hs := subtract_correct (b::r) d h
    simp only [divideStep, ht, Gate.apply, Bool.not_false, ite_true, bit_true, one_mul, hs]
    simp only [decode] at h ⊢
    omega
  · have hf : (subtract (b::r) d).value.2 = true := by
      cases hs : (subtract (b::r) d).value.2
      · exact (h ((subtract_compare _ _).1 hs)).elim
      · rfl
    simp only [divideStep, hf, Gate.apply, Bool.not_true, Bool.false_eq_true, ite_false,
      bit_false, zero_mul, zero_add, true_and]
    omega

theorem divideStep_cost (d r : List Bool) (b : Bool) :
    (divideStep d r b).value.2.length ≤ max r.length d.length+1 ∧
    (divideStep d r b).tape.length ≤ 8*(max r.length d.length+1) := by
  have h := subtract_length (b::r) d
  have hw : max (b::r).length d.length ≤ max r.length d.length+1 :=
    max_le (Nat.add_le_add_right (le_max_left _ _) 1)
      ((le_max_right _ _).trans (Nat.le_succ _))
  constructor
  · change (if Gate.not.apply (subtract (b::r) d).value.2 false then
      (subtract (b::r) d).value.1 else b::r).length ≤ _
    split
    · rw [h.1]
      exact hw
    · exact Nat.add_le_add_right (le_max_left _ _) 1
  · change ((subtract (b::r) d).tape++[Gate.not]).length ≤ _
    rw [List.length_append,h.2]
    change 7*max (b::r).length d.length+1 ≤ _
    omega

/-- Long division consumes numerator bits from high to low. Quotient and
    remainder words retain their original least-significant-first encoding. -/
def divisionLoop (d : List Bool) : List Bool → List Bool → List Bool →
    Run (List Bool × List Bool)
  | [], q, r => empty (q,r)
  | b::bs, q, r =>
    let s := divideStep d r b
    let out := divisionLoop d bs (s.value.1::q) s.value.2
    ⟨out.value, s.tape++out.tape⟩

def consume (a : List Bool) (v : ℕ) : ℕ :=
  a.foldl (fun q b => bit b+2*q) v

theorem divisionLoop_correct (d a q r : List Bool) (hd : 0 < decode d)
    (hr : decode r < decode d) :
    consume a (decode q*decode d+decode r) =
      decode (divisionLoop d a q r).value.1*decode d +
        decode (divisionLoop d a q r).value.2 ∧
    decode (divisionLoop d a q r).value.2 < decode d := by
  induction a generalizing q r with
  | nil => simp [consume,divisionLoop,empty,hr]
  | cons b a ih =>
    obtain ⟨hupdate, hremainder⟩ := divideStep_correct d r b hd hr
    unfold divisionLoop
    have he : bit b+2*(decode q*decode d+decode r) =
        decode ((divideStep d r b).value.1::q)*decode d +
          decode (divideStep d r b).value.2 := by
      simp only [decode] at hupdate ⊢
      rw [mul_add, add_mul, mul_assoc]
      omega
    simp only [consume,List.foldl_cons,he]
    exact ih _ _ hremainder

theorem divisionLoop_cost (d a q r : List Bool) :
    (divisionLoop d a q r).tape.length ≤ 8*a.length*(max r.length d.length+a.length) := by
  induction a generalizing q r with
  | nil => simp [divisionLoop,empty]
  | cons b a ih =>
    let s := divideStep d r b
    let w := max r.length d.length
    have hs := divideStep_cost d r b
    have hwidth : max s.value.2.length d.length ≤ w+1 :=
      max_le hs.1 (by have hw := le_max_right r.length d.length; dsimp only [w]; omega)
    have ht := ih (s.value.1::q) s.value.2
    change (s.tape++(divisionLoop d a (s.value.1::q) s.value.2).tape).length ≤
      8*(a.length+1)*(w+(a.length+1))
    rw [List.length_append]
    calc
      _ ≤ 8*(w+1)+8*a.length*(max s.value.2.length d.length+a.length) := add_le_add hs.2 ht
      _ ≤ 8*(w+1)+8*a.length*(w+1+a.length) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hwidth _)) _
      _ ≤ _ := by
        rw [show 8*(a.length+1)*(w+(a.length+1)) =
          8*a.length*(w+1+a.length)+8*(w+1+a.length) by ring]
        omega

theorem consume_reverse (a : List Bool) : consume a.reverse 0 = decode a := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [List.reverse_cons, consume, List.foldl_append]
    change bit b+2*consume a.reverse 0 = _
    rw [ih, decode]

/-- Unsigned long division, using the actual fixed list of numerator bits. -/
def divide (a d : List Bool) : Run (List Bool × List Bool) :=
  divisionLoop d a.reverse [] []

theorem divide_correct (a d : List Bool) (hd : 0 < decode d) :
    decode (divide a d).value.1 = decode a/decode d ∧
    decode (divide a d).value.2 = decode a%decode d := by
  have h := divisionLoop_correct d a.reverse [] [] hd (by simpa only [decode] using hd)
  simp only [decode, Nat.zero_mul, Nat.zero_add] at h
  rw [consume_reverse] at h
  obtain ⟨he, hr⟩ := h
  change decode a = decode (divide a d).value.1*decode d+decode (divide a d).value.2 at he
  change decode (divide a d).value.2 < decode d at hr
  constructor
  · rw [he, Nat.mul_comm (decode (divide a d).value.1), Nat.mul_add_div hd,
      Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [he, Nat.mul_comm (decode (divide a d).value.1), Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hr]

theorem divide_cost (a d : List Bool) :
    (divide a d).tape.length ≤ 8*a.length*(d.length+a.length) := by
  simpa only [divide, List.length_reverse, List.length_nil, zero_max] using
    divisionLoop_cost d a.reverse [] []

theorem divisionLoop_width (d a q r : List Bool) :
    (divisionLoop d a q r).value.1.length = q.length+a.length ∧
    (divisionLoop d a q r).value.2.length ≤ max r.length d.length+a.length := by
  induction a generalizing q r with
  | nil => simp [divisionLoop,empty]
  | cons b a ih =>
    let s := divideStep d r b
    have hwidth : max s.value.2.length d.length ≤ max r.length d.length+1 :=
      max_le (divideStep_cost d r b).1 ((le_max_right _ _).trans (Nat.le_succ _))
    have hi := ih (s.value.1::q) s.value.2
    change (divisionLoop d a (s.value.1::q) s.value.2).value.1.length = q.length+(a.length+1) ∧
      (divisionLoop d a (s.value.1::q) s.value.2).value.2.length ≤ max r.length d.length+(a.length+1)
    simp only [List.length_cons] at hi
    exact ⟨by omega, by omega⟩

theorem divide_width (a d : List Bool) :
    (divide a d).value.1.length = a.length ∧ (divide a d).value.2.length ≤ d.length+a.length := by
  simpa only [divide, List.length_reverse, List.length_nil, zero_max, zero_add] using
    divisionLoop_width d a.reverse [] []

end QuantumScientificComputing.WetDryQuantumInverseScale.BitArithmetic
