module

public import QuantumScientificComputing.WetDryQuantumInverseScale.MeteredBitRuntime
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!

The square root fixes one output digit per iteration. A trial prefix is
shifted to its public position, squared with the Boolean multiplier and
compared with the radicand by the Boolean borrow circuit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.MeteredSquareRoot

open SizedBitRuntime
open MeteredBitRuntime (Run)

def padLow : ℕ → Word → Word
  | 0, a => a
  | k+1, a => shift false (padLow k a)

/-- Left shift adds exactly the given number of low zero digits. -/
theorem padLow_width (k : ℕ) (a : Word) : (padLow k a).width = a.width+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (padLow k a).width+1 = a.width+(k+1)
    rw [ih, Nat.add_assoc]

/-- The added cells shift the decoded integer by the corresponding power. -/
theorem padLow_value (k : ℕ) (a : Word) : value (padLow k a) = 2^k*value a := by
  induction k with
  | zero => simp [padLow]
  | succ k ih =>
    rw [padLow,shift_value,ih,BitArithmetic.bit_false,zero_add,pow_succ]
    ring

def digit (x q : Word) (r : ℕ) : Run Word :=
  let candidate := padLow r (shift true q)
  let square := MeteredBitRuntime.multiply candidate candidate
  let compare := MeteredBitRuntime.sub x square.value
  ⟨shift (!compare.value.2) q, square.work+compare.work+4*(r+1)+8⟩

/-- The next output digit accepts exactly the feasible trial midpoint. -/
theorem digit_value (x q : Word) (r : ℕ) :
    value (digit x q r).value =
    if ((2*value q+1)*2^r)^2 ≤ value x then 2*value q+1 else 2*value q := by
  have hs : value (MeteredBitRuntime.multiply (padLow r (shift true q))
      (padLow r (shift true q))).value = ((2*value q+1)*2^r)^2 := by
    rw [MeteredBitRuntime.multiply_result,multiply_value,padLow_value,shift_value,
      BitArithmetic.bit_true]
    ring
  by_cases h : ((2*value q+1)*2^r)^2 ≤ value x
  · have hborrow := (sub_borrow x
      (MeteredBitRuntime.multiply (padLow r (shift true q)) (padLow r (shift true q))).value).2
      (hs.symm ▸ h)
    change value (shift (!(SizedBitRuntime.sub x
      (MeteredBitRuntime.multiply (padLow r (shift true q)) (padLow r (shift true q))).value).2) q) = _
    rw [hborrow,ite_eq_left h]
    simp only [Bool.not_false,shift_value,BitArithmetic.bit_true,Nat.add_comm]
  · have hborrow : (SizedBitRuntime.sub x
      (MeteredBitRuntime.multiply (padLow r (shift true q)) (padLow r (shift true q))).value).2 = true := by
      cases hb : (SizedBitRuntime.sub x
          (MeteredBitRuntime.multiply (padLow r (shift true q)) (padLow r (shift true q))).value).2
      · exact (h (hs ▸ (sub_borrow _ _).1 hb)).elim
      · rfl
    change value (shift (!(SizedBitRuntime.sub x
      (MeteredBitRuntime.multiply (padLow r (shift true q)) (padLow r (shift true q))).value).2) q) = _
    rw [hborrow,ite_eq_right h]
    simp only [Bool.not_true,shift_value,BitArithmetic.bit_false,zero_add]

/-- One trial decides one digit of the result, irrespective of its value. -/
theorem digit_width (x q : Word) (r : ℕ) : (digit x q r).value.width = q.width+1 := rfl

def digits (x : Word) : ℕ → Word → Run Word
  | 0, q => ⟨q,1⟩
  | r+1, q =>
    let h := digit x q r
    let out := digits x r h.value
    ⟨out.value,h.work+out.work+1⟩

def sqrt (x : Word) : Run Word := digits x x.width zero

/-- Both endpoints of the search interval are powers of the same public
    digit position, so the interval invariant passes to the next prefix. -/
theorem digits_correct (x : Word) (r : ℕ) (q : Word)
    (low : (value q*2^r)^2 ≤ value x) (high : value x < ((value q+1)*2^r)^2) :
    value (digits x r q).value = (value x).sqrt := by
  induction r generalizing q with
  | zero =>
    change value q = (value x).sqrt
    simp only [pow_zero,mul_one] at low high
    have hl : value q ≤ (value x).sqrt := (Nat.le_sqrt).2 (by simpa only [pow_two] using low)
    have hh : (value x).sqrt < value q+1 := (Nat.sqrt_lt).2 (by simpa only [pow_two] using high)
    omega
  | succ r ih =>
    change value (digits x r (digit x q r).value).value = (value x).sqrt
    have h₀ : value q*2^(r+1) = (2*value q)*2^r := by rw [pow_succ]; ring
    have h₁ : (value q+1)*2^(r+1) = (2*value q+1+1)*2^r := by rw [pow_succ]; ring
    rw [h₀] at low
    rw [h₁] at high
    apply ih
    · rw [digit_value]
      split
      · assumption
      · exact low
    · rw [digit_value]
      split
      · exact high
      · omega

/-- The value on the very same charged run is the floor of the square root. -/
theorem sqrt_correct (x : Word) : value (sqrt x).value = (value x).sqrt := by
  have h := BitArithmetic.decode_lt x.bits
  rw [x.width_eq] at h
  apply digits_correct
  · simp [value,zero,BitArithmetic.decode]
  · change value x < ((0+1)*2^x.width)^2
    have hp : 1 ≤ 2^x.width := Nat.one_le_two_pow
    have hs : 2^x.width ≤ (2^x.width)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt hp)
    rw [zero_add,one_mul]
    exact h.trans_le hs

/-- This bound includes the charged shifts, trial square, and comparison. -/
def digitBound (w : ℕ) : ℕ := 256*(w+1)^2

theorem digit_bounded (x q : Word) (r w : ℕ)
    (hx : x.width ≤ w) (hq : q.width+1+r ≤ w) : (digit x q r).work ≤ digitBound w := by
  let a := padLow r (shift true q)
  have ha : a.width ≤ w := by
    dsimp only [a]
    rw [padLow_width]
    exact hq
  obtain ⟨h₀,h₁⟩ := MeteredBitRuntime.multiply_bounded a a w ha ha
  have hc : max x.width (MeteredBitRuntime.multiply a a).value.width ≤ 3*w :=
    max_le (by omega) h₀
  change (MeteredBitRuntime.multiply a a).work+
    16*(max x.width (MeteredBitRuntime.multiply a a).value.width+1)+4*(r+1)+8 ≤ _
  unfold digitBound
  nlinarith

/-- Cached width and fuel charge all trials without traversing the input
    just to determine its size. -/
theorem digits_bounded (x : Word) (r : ℕ) (q : Word) (w : ℕ)
    (hx : x.width ≤ w) (hq : q.width+r ≤ w) :
    (digits x r q).work ≤ 1+r*(digitBound w+1) := by
  induction r generalizing q with
  | zero => simp [digits]
  | succ r ih =>
    have hp : q.width+1+r ≤ w := by omega
    have h₀ := digit_bounded x q r w hx hp
    have hq' : (digit x q r).value.width+r ≤ w := by rwa [digit_width]
    have h₁ := ih _ hq'
    change (digit x q r).work+(digits x r (digit x q r).value).work+1 ≤
      1+(r+1)*(digitBound w+1)
    rw [Nat.add_mul,one_mul]
    omega

theorem sqrt_bounded (x : Word) (w : ℕ) (hx : x.width ≤ w) :
    (sqrt x).work ≤ 1+w*(digitBound w+1) := by
  have h := digits_bounded x x.width zero w hx (by simpa [zero])
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx) _)

theorem digits_width (x : Word) (r : ℕ) (q : Word) :
    (digits x r q).value.width = q.width+r := by
  induction r generalizing q with
  | zero => simp [digits]
  | succ r ih =>
    change (digits x r (digit x q r).value).value.width = q.width+(r+1)
    rw [ih,digit_width]
    omega

theorem sqrt_width (x : Word) : (sqrt x).value.width = x.width := by
  simp only [sqrt,digits_width,zero,Nat.zero_add]

end QuantumScientificComputing.WetDryQuantumInverseScale.MeteredSquareRoot
