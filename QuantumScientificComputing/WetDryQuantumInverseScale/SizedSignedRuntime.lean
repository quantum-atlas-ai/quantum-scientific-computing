module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SizedBitRuntime
import Mathlib.Tactic.Ring

/-!

Signed, cached-width operands for the public Schur circuit. A width guard
charges only operations that can actually execute and reports overflow.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SizedSignedRuntime

open BitArithmetic
open SizedBitRuntime in
theorem value_one : value one = 1 := rfl

namespace Bits
export SizedBitRuntime (Word value zero one add sub multiply divide add_value sub_value
  sub_borrow multiply_value divide_value)
theorem one_value : value one = 1 := value_one
end Bits

structure Word where
  negative : Bool
  magnitude : Bits.Word

def evaluate (a : Word) : ℤ :=
  if a.negative then -(Bits.value a.magnitude : ℤ) else (Bits.value a.magnitude : ℤ)

def negate (a : Word) : Word := ⟨!a.negative,a.magnitude⟩

theorem negate_correct (a : Word) : evaluate (negate a) = -evaluate a := by
  rcases a with ⟨_|_,a⟩ <;> simp [negate,evaluate]

def multiply (a b : Word) : Word :=
  ⟨a.negative ^^ b.negative,Bits.multiply a.magnitude b.magnitude⟩

theorem multiply_correct (a b : Word) : evaluate (multiply a b) = evaluate a*evaluate b := by
  rcases a with ⟨_|_,a⟩ <;> rcases b with ⟨_|_,b⟩ <;>
    simp [multiply,evaluate,Bits.multiply_value]

def add (a b : Word) : Word :=
  if a.negative ^^ b.negative then
    let diff := Bits.sub a.magnitude b.magnitude
    if diff.2 then ⟨b.negative,(Bits.sub b.magnitude a.magnitude).1⟩
    else ⟨a.negative,diff.1⟩
  else
    ⟨a.negative,Bits.add a.magnitude b.magnitude⟩

private theorem borrow_true (a b : Bits.Word) :
    (Bits.sub a b).2 = true ↔ Bits.value a < Bits.value b := by
  rw [← not_le, ← Bits.sub_borrow]
  cases (Bits.sub a b).2 <;> simp

theorem add_correct (a b : Word) : evaluate (add a b) = evaluate a+evaluate b := by
  rcases a with ⟨a,A⟩
  rcases b with ⟨b,B⟩
  cases a <;> cases b
  · simp [add,evaluate,Bits.add_value]
  · by_cases hl : (Bits.sub A B).2 = true
    · have hc := ((borrow_true _ _).1 hl).le
      simp [add,evaluate,hl,Bits.sub_value _ _ hc,Int.ofNat_sub hc]
      ring
    · have hf := Bool.eq_false_iff.mpr hl
      have hc := (Bits.sub_borrow _ _).1 hf
      simp [add,evaluate,hf,Bits.sub_value _ _ hc,Int.ofNat_sub hc]
      ring
  · by_cases hl : (Bits.sub A B).2 = true
    · have hc := ((borrow_true _ _).1 hl).le
      simp [add,evaluate,hl,Bits.sub_value _ _ hc,Int.ofNat_sub hc]
      ring
    · have hf := Bool.eq_false_iff.mpr hl
      have hc := (Bits.sub_borrow _ _).1 hf
      simp [add,evaluate,hf,Bits.sub_value _ _ hc,Int.ofNat_sub hc]
      ring
  · simp [add,evaluate,Bits.add_value]
    ring

def nonzero : List Bool → Bool
  | [] => false
  | a::as => a || nonzero as

private theorem nonzero_bits (a : List Bool) : nonzero a = true ↔ 0 < decode a := by
  induction a with
  | nil => decide
  | cons a as ih => cases a <;> simp [nonzero,decode,ih]

theorem nonzero_correct (a : Bits.Word) : nonzero a.bits = true ↔ 0 < Bits.value a :=
  nonzero_bits a.bits

def divide (a d : Word) : Word :=
  let dr := Bits.divide a.magnitude d.magnitude
  if a.negative && nonzero dr.2.bits then ⟨true,Bits.add dr.1 Bits.one⟩
  else ⟨a.negative,dr.1⟩

theorem divide_correct (a d : Word) (hd : 0 < evaluate d) :
    evaluate (divide a d) = evaluate a/evaluate d := by
  have hsign : d.negative = false := by
    cases h : d.negative <;> simp [evaluate,h] at hd ⊢
    omega
  have hden : 0 < Bits.value d.magnitude := by
    simp [evaluate, hsign] at hd
    omega
  let D := Bits.value d.magnitude
  let A := Bits.value a.magnitude
  let dr := Bits.divide a.magnitude d.magnitude
  let q := Bits.value dr.1
  let r := Bits.value dr.2
  have ⟨hq,hr⟩ := Bits.divide_value a.magnitude d.magnitude hden
  have hsum : A = q*D+r := by
    have h := Nat.div_add_mod A D
    change q = A/D at hq
    change r = A%D at hr
    rw [hq,hr,Nat.mul_comm]
    exact h.symm
  have hrlt : r < D := by
    change r = A%D at hr
    rw [hr]
    exact Nat.mod_lt _ hden
  have hdZ : (0 : ℤ) < D := by exact_mod_cast hden
  have heval : evaluate d = (D : ℤ) := by simp [evaluate,hsign,D]
  have hnat : (A : ℤ) = (q : ℤ)*(D : ℤ)+r := by exact_mod_cast hsum
  have hrZ : (r : ℤ) < D := by exact_mod_cast hrlt
  by_cases ha : a.negative = true
  · have hneg : evaluate a = -(A : ℤ) := by simp [evaluate,ha,A]
    by_cases h0 : r = 0
    · have ht : nonzero dr.2.bits = false := by
        cases h : nonzero dr.2.bits
        · rfl
        · exact (Nat.ne_of_gt ((nonzero_correct dr.2).1 h) h0).elim
      have h : evaluate (divide a d) = -(q : ℤ) := by
        simp [divide, evaluate, ha, show nonzero (Bits.divide a.magnitude d.magnitude).2.bits = false from ht, q, dr]
      rw [h, heval, hneg]
      have hl : -(A : ℤ) = (-(q : ℤ))*(D : ℤ)+0 := by rw [hnat,h0]; ring
      rw [hl, Int.mul_add_ediv_right _ _ hdZ.ne', Int.zero_ediv, add_zero]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero h0
      have ht : nonzero dr.2.bits = true := (nonzero_correct dr.2).2 hrpos
      have h : evaluate (divide a d) = -((q : ℤ)+1) := by
        simp [divide, evaluate, ha, show nonzero (Bits.divide a.magnitude d.magnitude).2.bits = true from ht,
          q, dr, Bits.add_value, Bits.one_value]
      rw [h, heval, hneg]
      have hl : -(A : ℤ) = (-((q : ℤ)+1))*(D : ℤ)+(D-r) := by rw [hnat]; ring
      rw [hl, Int.mul_add_ediv_right _ _ hdZ.ne']
      rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  · have hf : a.negative = false := Bool.eq_false_iff.mpr ha
    have h : evaluate (divide a d) = (q : ℤ) := by
      simp [divide, evaluate, hf, q, dr]
    rw [h, heval, show evaluate a = (A : ℤ) by simp [evaluate,hf,A], hnat,
      Int.mul_add_ediv_right _ _ hdZ.ne']
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]

def schur (a b c x : Word) : Word :=
  divide (add (multiply a x) (negate (multiply b c))) x

theorem schur_correct (a b c x : Word) (hx : 0 < evaluate x) :
    evaluate (schur a b c x) =
      (evaluate a*evaluate x-evaluate b*evaluate c)/evaluate x := by
  unfold schur
  rw [divide_correct _ x hx, add_correct, negate_correct, multiply_correct, multiply_correct]
  rfl

end QuantumScientificComputing.WetDryQuantumInverseScale.SizedSignedRuntime
