module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SignedBitArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Production arithmetic carries the word width as data. Ripple operations
take explicit fuel, and neither the bit payload nor a gate list is measured
by a hidden length traversal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SizedBitRuntime

open BitArithmetic

/-- A cached width and its erased agreement proof. -/
structure Word where
  bits : List Bool
  width : ℕ
  width_eq : bits.length = width

def zero : Word := ⟨[],0,rfl⟩
def one : Word := ⟨[true],1,rfl⟩

def value (a : Word) : ℕ := decode a.bits

/-- The leading digit and the tail of a padded word. -/
def low : List Bool → Bool
  | [] => false
  | b::_ => b

def high : List Bool → List Bool
  | [] => []
  | _::bs => bs

theorem decode_split (a : List Bool) : decode a = bit (low a)+2*decode (high a) := by
  cases a <;> simp [decode,low,high]

theorem high_lengths (a : List Bool) (w : ℕ) (h : a.length ≤ w+1) :
    (high a).length ≤ w := by
  cases a with
  | nil => simp [high]
  | cons b bs => simpa [high] using (Nat.le_of_succ_le_succ h)

/-- Pure Boolean adder. The tape used in the proof is never built here. -/
def addWire (a b carry : Bool) : Bool × Bool :=
  let x := a ^^ b
  (x ^^ carry,(a && b) || (x && carry))

theorem addWire_spec (a b c : Bool) : addWire a b c = (adder a b c).value := rfl

/-- Pure Boolean subtractor, including the outgoing borrow. -/
def subWire (a b borrow : Bool) : Bool × Bool :=
  let x := a ^^ b
  (x ^^ borrow,(!a && b) || (!x && borrow))

theorem subWire_spec (a b c : Bool) : subWire a b c = (subtractor a b c).value := rfl

/-- Every ripple iteration consumes one unit of the public word width. -/
def addLoop : ℕ → List Bool → List Bool → Bool → List Bool
  | 0, _, _, c => [c]
  | w+1, a, b, c =>
    let step := addWire (low a) (low b) c
    step.1 :: addLoop w (high a) (high b) step.2

def subLoop : ℕ → List Bool → List Bool → Bool → List Bool × Bool
  | 0, _, _, c => ([],c)
  | w+1, a, b, c =>
    let step := subWire (low a) (low b) c
    let tail := subLoop w (high a) (high b) step.2
    (step.1 :: tail.1,tail.2)

theorem addLoop_length (w : ℕ) (a b : List Bool) (c : Bool) :
    (addLoop w a b c).length = w+1 := by
  induction w generalizing a b c with
  | zero => rfl
  | succ w ih => simp only [addLoop,List.length_cons,ih]

theorem subLoop_length (w : ℕ) (a b : List Bool) (c : Bool) :
    (subLoop w a b c).1.length = w := by
  induction w generalizing a b c with
  | zero => rfl
  | succ w ih => simp only [subLoop,List.length_cons,ih]

theorem addLoop_correct (w : ℕ) (a b : List Bool) (c : Bool)
    (ha : a.length ≤ w) (hb : b.length ≤ w) :
    decode (addLoop w a b c) = decode a+decode b+bit c := by
  induction w generalizing a b c with
  | zero =>
    have he₀ : a = [] := List.length_eq_zero_iff.mp (by omega)
    have he₁ : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [addLoop,decode,he₀,he₁]
  | succ w ih =>
    simp only [addLoop,decode]
    rw [ih _ _ _ (high_lengths a w ha) (high_lengths b w hb)]
    have h : bit (addWire (low a) (low b) c).1 + 2*bit (addWire (low a) (low b) c).2 =
        bit (low a)+bit (low b)+bit c := by rw [addWire_spec]; exact adder_correct _ _ _
    have h₀ := decode_split a
    have h₁ := decode_split b
    omega

theorem subLoop_correct (w : ℕ) (a b : List Bool) (c : Bool)
    (ha : a.length ≤ w) (hb : b.length ≤ w) :
    decode a+2^w*bit (subLoop w a b c).2 =
      decode b+bit c+decode (subLoop w a b c).1 := by
  induction w generalizing a b c with
  | zero =>
    have he₀ : a = [] := List.length_eq_zero_iff.mp (by omega)
    have he₁ : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [subLoop,decode,he₀,he₁]
  | succ w ih =>
    simp only [subLoop,decode,pow_succ]
    rw [Nat.mul_right_comm (2^w) 2]
    have h := ih _ _ (subWire (low a) (low b) c).2 (high_lengths a w ha) (high_lengths b w hb)
    have hbit : bit (low a)+2*bit (subWire (low a) (low b) c).2 =
        bit (low b)+bit c+bit (subWire (low a) (low b) c).1 := by
      rw [subWire_spec]
      exact subtractor_correct _ _ _
    have h₀ := decode_split a
    have h₁ := decode_split b
    omega

def shift (b : Bool) (a : Word) : Word :=
  ⟨b::a.bits,a.width+1,by simp only [List.length_cons,a.width_eq]⟩

theorem shift_value (b : Bool) (a : Word) : value (shift b a) = bit b+2*value a := rfl

def add (a b : Word) : Word :=
  let w := max a.width b.width
  ⟨addLoop w a.bits b.bits false,w+1,addLoop_length _ _ _ _⟩

theorem add_value (a b : Word) : value (add a b) = value a+value b := by
  unfold add value
  rw [addLoop_correct _ _ _ _ (by rw [a.width_eq]; exact le_max_left _ _)
    (by rw [b.width_eq]; exact le_max_right _ _)]
  simp

def sub (a b : Word) : Word × Bool :=
  let w := max a.width b.width
  let out := subLoop w a.bits b.bits false
  (⟨out.1,w,subLoop_length _ _ _ _⟩, out.2)

theorem sub_borrow (a b : Word) : (sub a b).2 = false ↔ value b ≤ value a := by
  let w := max a.width b.width
  have h := subLoop_correct w a.bits b.bits false (by rw [a.width_eq]; exact le_max_left _ _)
    (by rw [b.width_eq]; exact le_max_right _ _)
  have hr := decode_lt (subLoop w a.bits b.bits false).1
  rw [subLoop_length] at hr
  change (subLoop w a.bits b.bits false).2 = false ↔ decode b.bits ≤ decode a.bits
  cases hB : (subLoop w a.bits b.bits false).2 <;> simp [hB] at h ⊢ <;> omega

theorem sub_value (a b : Word) (h : value b ≤ value a) : value (sub a b).1 = value a-value b := by
  let w := max a.width b.width
  have hB := (sub_borrow a b).2 h
  change (subLoop w a.bits b.bits false).2 = false at hB
  have he := subLoop_correct w a.bits b.bits false (by rw [a.width_eq]; exact le_max_left _ _)
    (by rw [b.width_eq]; exact le_max_right _ _)
  simp only [hB,bit_false,Nat.mul_zero,Nat.add_zero] at he
  change decode (subLoop w a.bits b.bits false).1 = _
  unfold value at *
  omega

def mask (s : Bool) (a : Word) : Word :=
  ⟨a.bits.map (fun b => s && b), a.width, by rw [List.length_map,a.width_eq]⟩

theorem mask_value (s : Bool) (a : Word) : value (mask s a) = bit s*value a := by
  change decode (a.bits.map (fun b => s && b)) = bit s*decode a.bits
  exact mask_correct s a.bits

/-- Reuse the already recorded output width at every multiplication row. -/
def multiplyRows (a : Word) : List Bool → Word
  | [] => zero
  | s::bs => add (shift false (multiplyRows a bs)) (mask s a)

def multiply (a b : Word) : Word := multiplyRows a b.bits

theorem multiplyRows_value (a : Word) (b : List Bool) :
    value (multiplyRows a b) = value a*decode b := by
  induction b with
  | nil => simp [multiplyRows,zero,value,decode]
  | cons b bs ih =>
    simp only [multiplyRows,add_value,shift_value,mask_value,bit_false,zero_add,decode,ih]
    ring

theorem multiply_value (a b : Word) : value (multiply a b) = value a*value b :=
  multiplyRows_value _ _

/-- Incoming remainder uses a structural comparison and no list operations
    that inspect a hidden length. The shift is one new digit. -/
def divideStep (d r : Word) (b : Bool) : Bool × Word :=
  let next := shift b r
  let out := sub next d
  if out.2 then (false,next) else (true,out.1)

theorem divideStep_value (d r : Word) (b : Bool) (hr : value r < value d) :
    value (shift b r) = bit (divideStep d r b).1*value d+value (divideStep d r b).2 ∧
      value (divideStep d r b).2 < value d := by
  have hbit : bit b ≤ 1 := by cases b <;> decide
  by_cases h : value d ≤ value (shift b r)
  · have hb := (sub_borrow (shift b r) d).2 h
    simp only [divideStep,hb,Bool.false_eq_true,ite_false,bit_true,one_mul,sub_value _ _ h]
    simp only [shift_value] at h ⊢
    omega
  · have hb : (sub (shift b r) d).2 = true := by
      cases hz : (sub (shift b r) d).2
      · exact (h ((sub_borrow _ _).1 hz)).elim
      · rfl
    simp only [divideStep,hb,ite_true,bit_false,zero_mul,zero_add,true_and]
    omega

/-- The most significant digit first. The pass is explicit and linear. -/
def reverseDigits : List Bool → List Bool → List Bool
  | [], acc => acc
  | b::bs, acc => reverseDigits bs (b::acc)

theorem reverseDigits_eq (a acc : List Bool) : reverseDigits a acc = a.reverse++acc := by
  induction a generalizing acc with
  | nil => rfl
  | cons b a ih =>
    rw [reverseDigits, ih, List.reverse_cons, List.append_assoc]
    rfl

def divideRows (d : Word) : List Bool → Word → Word → Word × Word
  | [], q, r => (q,r)
  | b::bs, q, r =>
    let s := divideStep d r b
    divideRows d bs (shift s.1 q) s.2

def divide (a d : Word) : Word × Word :=
  divideRows d (reverseDigits a.bits []) zero zero

theorem divideRows_value (d : Word) (a : List Bool) (q r : Word) (hr : value r < value d) :
    consume a (value q*value d+value r) =
        value (divideRows d a q r).1*value d+value (divideRows d a q r).2 ∧
      value (divideRows d a q r).2 < value d := by
  induction a generalizing q r with
  | nil => simp [divideRows,consume,hr]
  | cons b bs ih =>
    obtain ⟨h,hh⟩ := divideStep_value d r b hr
    rw [shift_value] at h
    have he : bit b+2*(value q*value d+value r) =
        value (shift (divideStep d r b).1 q)*value d+value (divideStep d r b).2 := by
      rw [shift_value,mul_add,add_mul,mul_assoc]
      omega
    simp only [divideRows,consume,List.foldl_cons,he]
    exact ih _ _ hh

theorem divide_value (a d : Word) (hd : 0 < value d) :
    value (divide a d).1 = value a/value d ∧ value (divide a d).2 = value a%value d := by
  have h := divideRows_value d (reverseDigits a.bits []) zero zero hd
  simp only [show value zero = 0 by rfl,zero_mul,zero_add,reverseDigits_eq,List.append_nil,
    consume_reverse] at h
  obtain ⟨he,hr⟩ := h
  change value a = value (divideRows d a.bits.reverse zero zero).1*value d+
    value (divideRows d a.bits.reverse zero zero).2 at he
  unfold divide
  rw [reverseDigits_eq,List.append_nil]
  constructor
  · rw [he, Nat.mul_comm (value (divideRows d a.bits.reverse zero zero).1),
      Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [he, Nat.mul_comm (value (divideRows d a.bits.reverse zero zero).1),
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]

end QuantumScientificComputing.WetDryQuantumInverseScale.SizedBitRuntime
