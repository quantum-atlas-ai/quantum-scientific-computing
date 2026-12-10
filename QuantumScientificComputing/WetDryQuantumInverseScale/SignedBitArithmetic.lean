module

public import QuantumScientificComputing.WetDryQuantumInverseScale.BitArithmetic
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurReplay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Signed mantissas are executed by the Boolean arithmetic tape. Division has
Euclidean semantics, including a negative numerator in a Schur update.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SignedBitArithmetic

open BitArithmetic

/-- Signed magnitude for a finite, public integral payload. -/
structure Word where
  negative : Bool
  magnitude : List Bool

def evaluate (a : Word) : ℤ :=
  if a.negative then -(decode a.magnitude : ℤ) else (decode a.magnitude : ℤ)

def negate (a : Word) : Run Word :=
  ⟨⟨Gate.not.apply a.negative false,a.magnitude⟩,[.not]⟩

theorem negate_correct (a : Word) : evaluate (negate a).value = -evaluate a := by
  rcases a with ⟨_|_,m⟩ <;> simp [negate, evaluate, Gate.apply]

/-- A sign bit uses the same XOR primitive as the unsigned tape. -/
def multiply (a b : Word) : Run Word :=
  let m := BitArithmetic.multiply a.magnitude b.magnitude
  ⟨⟨Gate.xor.apply a.negative b.negative,m.value⟩,[.xor]++m.tape⟩

theorem multiply_correct (a b : Word) :
    evaluate (multiply a b).value = evaluate a*evaluate b := by
  rcases a with ⟨_|_,a⟩ <;> rcases b with ⟨_|_,b⟩ <;>
    simp [multiply, evaluate, Gate.apply, BitArithmetic.multiply_correct]

/-- Add magnitudes when signs agree. The opposite case uses the final
    borrow to retain the correct magnitude and sign. -/
def add (a b : Word) : Run Word :=
  if Gate.xor.apply a.negative b.negative then
    let diff := subtract a.magnitude b.magnitude
    if diff.value.2 then
      let rev := subtract b.magnitude a.magnitude
      ⟨⟨b.negative, rev.value.1⟩,[.xor]++diff.tape++rev.tape⟩
    else
      ⟨⟨a.negative, diff.value.1⟩,[.xor]++diff.tape⟩
  else
    let sum := BitArithmetic.add a.magnitude b.magnitude
    ⟨⟨a.negative, sum.value⟩,[.xor]++sum.tape⟩

private theorem borrow_true (a b : List Bool) :
    (subtract a b).value.2 = true ↔ decode a < decode b := by
  rw [← not_le, ← subtract_compare]
  cases (subtract a b).value.2 <;> simp

theorem add_correct (a b : Word) : evaluate (add a b).value = evaluate a+evaluate b := by
  rcases a with ⟨a,A⟩
  rcases b with ⟨b,B⟩
  cases a <;> cases b
  · simp [add, evaluate, Gate.apply, BitArithmetic.add_correct]
  · by_cases hl : (subtract A B).value.2 = true
    · have hc := ((borrow_true _ _).1 hl).le
      simp [add, evaluate, Gate.apply, hl, subtract_correct _ _ hc, Int.ofNat_sub hc]
      ring
    · have hf : (subtract A B).value.2 = false := Bool.eq_false_iff.mpr hl
      have hc := (subtract_compare _ _).1 hf
      simp [add, evaluate, Gate.apply, hf, subtract_correct _ _ hc, Int.ofNat_sub hc]
      ring
  · by_cases hl : (subtract A B).value.2 = true
    · have hc := ((borrow_true _ _).1 hl).le
      simp [add, evaluate, Gate.apply, hl, subtract_correct _ _ hc, Int.ofNat_sub hc]
      ring
    · have hf : (subtract A B).value.2 = false := Bool.eq_false_iff.mpr hl
      have hc := (subtract_compare _ _).1 hf
      simp [add, evaluate, Gate.apply, hf, subtract_correct _ _ hc, Int.ofNat_sub hc]
      ring
  · simp [add, evaluate, Gate.apply, BitArithmetic.add_correct]
    ring

/-- Test all remainder bits with an OR at each position. -/
def nonzero : List Bool → Run Bool
  | [] => empty false
  | a::as =>
    let r := nonzero as
    ⟨Gate.or.apply a r.value,.or::r.tape⟩

theorem nonzero_correct (a : List Bool) : (nonzero a).value = true ↔ 0 < decode a := by
  induction a with
  | nil => decide
  | cons a as ih =>
    cases a <;> simp [nonzero, Gate.apply, decode, ih]

/-- Euclidean division for a certified positive divisor. A negative
    numerator rounds down, using the actual remainder test. -/
def divide (a d : Word) : Run Word :=
  let dr := BitArithmetic.divide a.magnitude d.magnitude
  let test := nonzero dr.value.2
  let round := Gate.and.apply a.negative test.value
  if round then
    let bumped := BitArithmetic.add dr.value.1 [true]
    ⟨⟨true,bumped.value⟩,dr.tape++test.tape++[.and]++bumped.tape⟩
  else
    ⟨⟨a.negative,dr.value.1⟩,dr.tape++test.tape++[.and]⟩

theorem divide_correct (a d : Word) (hd : 0 < evaluate d) :
    evaluate (divide a d).value = evaluate a/evaluate d := by
  have hsign : d.negative = false := by
    cases h : d.negative <;> simp [evaluate,h] at hd ⊢
    omega
  have hden : 0 < decode d.magnitude := by
    simp [evaluate, hsign] at hd
    omega
  let D := decode d.magnitude
  let A := decode a.magnitude
  let dr := BitArithmetic.divide a.magnitude d.magnitude
  let q := decode dr.value.1
  let r := decode dr.value.2
  have ⟨hq,hr⟩ := BitArithmetic.divide_correct a.magnitude d.magnitude hden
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
    · have ht : (nonzero dr.value.2).value = false := by
        cases h : (nonzero dr.value.2).value
        · rfl
        · exact (Nat.ne_of_gt ((nonzero_correct _).1 h) h0).elim
      have h : evaluate (divide a d).value = -(q : ℤ) := by
        simp [divide, evaluate, Gate.apply, ha, show (nonzero
          (BitArithmetic.divide a.magnitude d.magnitude).value.2).value = false from ht, q, dr]
      rw [h, heval, hneg]
      have hl : -(A : ℤ) = (-(q : ℤ))*(D : ℤ)+0 := by rw [hnat,h0]; ring
      rw [hl, Int.mul_add_ediv_right _ _ hdZ.ne', Int.zero_ediv, add_zero]
    · have hrpos : 0 < r := Nat.pos_of_ne_zero h0
      have ht : (nonzero dr.value.2).value = true := (nonzero_correct _).2 hrpos
      have h : evaluate (divide a d).value = -((q : ℤ)+1) := by
        simp [divide, evaluate, Gate.apply, ha, show (nonzero
          (BitArithmetic.divide a.magnitude d.magnitude).value.2).value = true from ht,
          q, dr, BitArithmetic.add_correct, decode]
      rw [h, heval, hneg]
      have hl : -(A : ℤ) = (-((q : ℤ)+1))*(D : ℤ)+(D-r) := by rw [hnat]; ring
      rw [hl, Int.mul_add_ediv_right _ _ hdZ.ne']
      rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  · have hf : a.negative = false := Bool.eq_false_iff.mpr ha
    have h : evaluate (divide a d).value = (q : ℤ) := by
      simp [divide, evaluate, Gate.apply, hf, q, dr]
    rw [h, heval, show evaluate a = (A : ℤ) by simp [evaluate,hf,A], hnat,
      Int.mul_add_ediv_right _ _ hdZ.ne']
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]

/-- The actual four arithmetic stages of one dyadic Schur cell, now evaluated
    on the Boolean tape and with its gate count present in the result. -/
def schur (a b c x : Word) : Run Word :=
  let y₀ := multiply a x
  let y₁ := multiply b c
  let neg := negate y₁.value
  let num := add y₀.value neg.value
  let out := divide num.value x
  ⟨out.value, y₀.tape++y₁.tape++neg.tape++num.tape++out.tape⟩

theorem schur_correct (a b c x : Word) (hx : 0 < evaluate x) :
    evaluate (schur a b c x).value =
      (evaluate a*evaluate x-evaluate b*evaluate c)/evaluate x := by
  unfold schur
  rw [divide_correct _ x hx, add_correct, negate_correct, multiply_correct, multiply_correct]
  rfl

/-- Actual signed addition tapes have at most two magnitude subtractions. -/
theorem add_cost (a b : Word) :
    (add a b).value.magnitude.length ≤ max a.magnitude.length b.magnitude.length+1 ∧
    (add a b).tape.length ≤ 1+14*max a.magnitude.length b.magnitude.length := by
  have h₀ := subtract_length a.magnitude b.magnitude
  have h₁ := subtract_length b.magnitude a.magnitude
  have h₂ := BitArithmetic.add_length a.magnitude b.magnitude
  rw [max_comm] at h₁
  unfold add
  split
  · dsimp only
    split <;> simp only [List.length_append, List.length_cons, List.length_nil, h₀.1,
      h₀.2, h₁.1, h₁.2] <;> omega
  · simp only [List.length_append, List.length_cons, List.length_nil, h₂.1, h₂.2]
    omega

theorem nonzero_cost (a : List Bool) : (nonzero a).tape.length = a.length := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    simp only [nonzero, List.length_cons, ih]

theorem multiply_bounded (a b : Word) (w : ℕ)
    (ha : a.magnitude.length ≤ w) (hb : b.magnitude.length ≤ w) :
    (multiply a b).value.magnitude.length ≤ 3*w ∧
    (multiply a b).tape.length ≤ 1+(16*w+5)*w := by
  have h := multiply_cost a.magnitude b.magnitude
  constructor
  · exact h.1.trans (by omega)
  · have hc : (6*a.magnitude.length+10*b.magnitude.length+5)*b.magnitude.length ≤
        (16*w+5)*w := Nat.mul_le_mul (by omega) hb
    change (BitArithmetic.multiply a.magnitude b.magnitude).tape.length+1 ≤ _
    have hs := h.2.trans hc
    omega

/-- Positive-divisor division includes the entire remainder test and signed
    floor adjustment in its worst-case gate count. -/
theorem divide_bounded (a d : Word) (w : ℕ)
    (ha : a.magnitude.length ≤ w) (hd : d.magnitude.length ≤ w) :
    (divide a d).value.magnitude.length ≤ w+2 ∧
    (divide a d).tape.length ≤ 16*w*w+7*w+6 := by
  let dr := BitArithmetic.divide a.magnitude d.magnitude
  let test := nonzero dr.value.2
  have hl : dr.value.1.length = a.magnitude.length := (divide_width _ _).1
  have hr : dr.value.2.length ≤ d.magnitude.length+a.magnitude.length := (divide_width _ _).2
  have h₀ : dr.tape.length ≤ 16*w*w := calc
    _ ≤ 8*a.magnitude.length*(d.magnitude.length+a.magnitude.length) := divide_cost _ _
    _ ≤ 8*w*(w+w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.add_le_add hd ha)
    _ = _ := by ring
  have h₁ : test.tape.length ≤ 2*w := by
    dsimp only [test]
    rw [nonzero_cost]
    omega
  have h₂ := BitArithmetic.add_length dr.value.1 [true]
  have hm : max dr.value.1.length [true].length ≤ w+1 := by
    simp only [List.length_cons,List.length_nil,hl]
    exact max_le (ha.trans (Nat.le_succ _)) (by omega)
  by_cases flag : Gate.and.apply a.negative test.value = true
  · have h : divide a d =
        ⟨⟨true,(BitArithmetic.add dr.value.1 [true]).value⟩,
          dr.tape++test.tape++[.and]++(BitArithmetic.add dr.value.1 [true]).tape⟩ := by
      dsimp only [divide, dr, test] at flag ⊢
      rw [ite_eq_left flag]
    rw [h]
    constructor
    · change (BitArithmetic.add dr.value.1 [true]).value.length ≤ _
      rw [h₂.1]
      omega
    · simp only [List.length_append,List.length_cons,List.length_nil,h₂.2]
      omega
  · have h : divide a d = ⟨⟨a.negative,dr.value.1⟩,dr.tape++test.tape++[.and]⟩ := by
      dsimp only [divide, dr, test] at flag ⊢
      rw [ite_eq_right flag]
    rw [h]
    simp only [hl,List.length_append,List.length_cons,List.length_nil]
    omega

/-- A per-cell bound for the very same bit tape that evaluates the Schur
    update. The sole size parameter bounds the actual input word lengths. -/
def schurBudget (w : ℕ) : ℕ :=
  2*(1+(16*w+5)*w)+1+(1+42*w)+(16*(3*w+1)*(3*w+1)+7*(3*w+1)+6)

theorem schur_bounded (a b c x : Word) (w : ℕ)
    (ha : a.magnitude.length ≤ w) (hb : b.magnitude.length ≤ w)
    (hc : c.magnitude.length ≤ w) (hx : x.magnitude.length ≤ w) :
    (schur a b c x).tape.length ≤ schurBudget w := by
  let y₀ := multiply a x
  let y₁ := multiply b c
  let neg := negate y₁.value
  let num := add y₀.value neg.value
  let out := divide num.value x
  have h₀ := multiply_bounded a x w ha hx
  have h₁ := multiply_bounded b c w hb hc
  have hneg : neg.value.magnitude.length = y₁.value.magnitude.length := rfl
  have hs := add_cost y₀.value neg.value
  have hm : max y₀.value.magnitude.length neg.value.magnitude.length ≤ 3*w :=
    max_le h₀.1 (by rw [hneg]; exact h₁.1)
  have hnum : num.value.magnitude.length ≤ 3*w+1 := by
    dsimp only [num]
    have h := hs.1
    omega
  have hd := divide_bounded num.value x (3*w+1) hnum (by omega)
  have hsign : neg.tape.length = 1 := rfl
  change (y₀.tape++y₁.tape++neg.tape++num.tape++out.tape).length ≤ schurBudget w
  simp only [List.length_append,hsign,schurBudget]
  have hs' : num.tape.length ≤ 1+42*w := by
    have hel := hs.2
    dsimp only [num]
    omega
  have ht₀ : y₀.tape.length ≤ 1+(16*w+5)*w := h₀.2
  have ht₁ : y₁.tape.length ≤ 1+(16*w+5)*w := h₁.2
  have ht₂ : out.tape.length ≤ 16*(3*w+1)*(3*w+1)+7*(3*w+1)+6 := hd.2
  omega

end QuantumScientificComputing.WetDryQuantumInverseScale.SignedBitArithmetic
