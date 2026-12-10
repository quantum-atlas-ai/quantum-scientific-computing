module

public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalRankReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.DyadicHalfAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Signed fixed-point operations for the public initializers. Multiplication
uses a full product followed by the same signed floor divider as the
Schur readout. All temporary operand widths are charged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicFixedPoint

open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)
open MeteredBitRuntime (Run)
open ModalRankReadout (chain)
open SizedBitRuntime (value)

noncomputable def number {w : ℕ} (p : ℕ) (a : Slot w) : ℝ :=
  (evaluate a.code : ℝ)/(2 : ℝ)^(p+1)

def scalar (w : ℕ) (a : ℕ) : Slot w := ModalBitReadout.natural w a

def signedScalar (w : ℕ) (negative : Bool) (a : ℕ) : Slot w :=
  let x := scalar w a
  ⟨⟨negative,x.code.magnitude⟩,x.bounded⟩

def negate {w : ℕ} (a : Slot w) : Slot w :=
  ⟨SizedSignedRuntime.negate a.code,a.bounded⟩

/-- Negation preserves a slot's width and reverses the decoded value. -/
theorem negate_number {w : ℕ} (p : ℕ) (a : Slot w) :
    number p (negate a) = -number p a := by
  unfold number negate
  rw [SizedSignedRuntime.negate_correct,Int.cast_neg,neg_div]

def positive {w : ℕ} (a : SizedBitRuntime.Word) (h : a.width ≤ w) : Slot w :=
  ⟨⟨false,a⟩,h⟩

/-- Lift an unsigned word without re-encoding or traversing its digits. -/
theorem positive_eval {w : ℕ} (a : SizedBitRuntime.Word) (h : a.width ≤ w) :
    evaluate (positive a h).code = (value a : ℤ) := rfl

def fixedProduct {w : ℕ} (p : ℕ) (a b : Slot w) : Run (Option (Slot w)) :=
  let divisor := ⟨false,DyadicHalfAngle.scale p⟩
  let prod := MeteredBitRuntime.Signed.multiply a.code b.code
  let quotient := MeteredBitRuntime.Signed.divide prod.value divisor
  let result := BoundedSchurWord.pack w quotient.value
  ⟨result.value,prod.work+quotient.work+result.work+8*(p+2)⟩

/-- Product and floor quotient use the same signed payload that is written
    into the destination slot. -/
theorem product_eval {w : ℕ} (p : ℕ) (a b out : Slot w)
    (h : (fixedProduct p a b).value = some out) :
    evaluate out.code = (evaluate a.code*evaluate b.code)/(2 : ℤ)^(p+1) := by
  let d : SizedSignedRuntime.Word := ⟨false,DyadicHalfAngle.scale p⟩
  have dh : evaluate d = (2 : ℤ)^(p+1) := by
    change ((value (DyadicHalfAngle.scale p) : ℕ) : ℤ) = _
    rw [DyadicHalfAngle.scale_value,Nat.cast_pow,Nat.cast_ofNat]
  have hd : 0 < evaluate d := by rw [dh]; positivity
  rw [BoundedSchurWord.pack_correct _ _ _ h]
  change evaluate (MeteredBitRuntime.Signed.divide
    (MeteredBitRuntime.Signed.multiply a.code b.code).value d).value = _
  rw [MeteredBitRuntime.Signed.divide_result,SizedSignedRuntime.divide_correct _ _ hd,
    MeteredBitRuntime.Signed.multiply_result,SizedSignedRuntime.multiply_correct,dh]

/-- The fixed product differs from real multiplication by less than
    one unit at its working precision. -/
theorem product_interval {w : ℕ} (p : ℕ) (a b out : Slot w)
    (h : (fixedProduct p a b).value = some out) :
    number p out ≤ number p a*number p b ∧
      number p a*number p b < number p out+1/(2 : ℝ)^(p+1) := by
  let x := evaluate a.code*evaluate b.code
  let d : ℤ := 2^(p+1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hx : evaluate out.code = x/d := product_eval p a b out h
  have he := Int.emod_add_ediv_mul x d
  have hr := Int.emod_nonneg x hd.ne'
  have hlt := Int.emod_lt_of_pos x hd
  have hl : evaluate out.code*d ≤ x := by rw [hx]; omega
  have hu : x < (evaluate out.code+1)*d := by
    rw [hx,Int.add_mul,Int.one_mul]
    omega
  have hd' : 0 < (2 : ℝ)^(p+1) := by positivity
  have hl' : (evaluate out.code : ℝ)*(2 : ℝ)^(p+1) ≤ (evaluate a.code : ℝ)*evaluate b.code := by
    exact_mod_cast hl
  have hu' : (evaluate a.code : ℝ)*evaluate b.code <
    ((evaluate out.code : ℝ)+1)*(2 : ℝ)^(p+1) := by exact_mod_cast hu
  unfold number
  rw [div_mul_div_comm,← add_div]
  constructor
  · apply (div_le_div_iff₀ hd' (mul_pos hd' hd')).2
    nlinarith only [mul_le_mul_of_nonneg_right hl' hd'.le]
  · apply (div_lt_div_iff₀ (mul_pos hd' hd') hd').2
    nlinarith only [mul_lt_mul_of_pos_right hu' hd']

def operationBound (w : ℕ) : ℕ := 4096*(w+1)^2

theorem product_bounded {w : ℕ} (p : ℕ) (a b : Slot w) (hp : p+2 ≤ w) :
    (fixedProduct p a b).work ≤ operationBound w := by
  let d : SizedSignedRuntime.Word := ⟨false,DyadicHalfAngle.scale p⟩
  let pr := MeteredBitRuntime.Signed.multiply a.code b.code
  let q := MeteredBitRuntime.Signed.divide pr.value d
  have hd : d.magnitude.width ≤ 3*w := by
    change (DyadicHalfAngle.scale p).width ≤ _
    rw [DyadicHalfAngle.scale_width]
    omega
  have hpr := MeteredBitRuntime.Signed.multiply_bounded a.code b.code w a.bounded b.bounded
  have hq := MeteredBitRuntime.Signed.divide_bounded pr.value d (3*w) hpr.1 hd
  change pr.work+q.work+(BoundedSchurWord.pack w q.value).work+8*(p+2) ≤ _
  rw [BoundedSchurWord.pack_cost]
  unfold operationBound
  have hprod : pr.work ≤ 2+w*(64*(w+1)) := hpr.2
  change q.value.magnitude.width ≤ 3*w+2 ∧
    q.work ≤ 1+(3*w)*(32*(2*(3*w)+1))+20*(3*w)+36 at hq
  nlinarith only [hprod,hq.1,hq.2,hp]

/-- Saturation compares magnitudes against the encoded unit and keeps the
    sign. The comparison is a charged Boolean subtraction. -/
def clipUnit {w : ℕ} (top : Slot w) (x : SizedSignedRuntime.Word) : Run (Slot w) :=
  let cmp := SizedBitRuntime.sub top.code.magnitude x.magnitude
  let paid := 16*(max top.code.magnitude.width x.magnitude.width+1)
  if cmp.2 then
    ⟨⟨⟨x.negative,top.code.magnitude⟩,top.bounded⟩,paid+4⟩
  else
    let part := BoundedSchurWord.splitDigits w x.magnitude.bits
    ⟨⟨⟨x.negative,⟨part.1,w,BoundedSchurWord.split_width w x.magnitude.bits⟩⟩,le_rfl⟩,
      paid+8*(w+1)+4⟩

theorem clip_bounded {w : ℕ} (top : Slot w) (x : SizedSignedRuntime.Word)
    (hx : x.magnitude.width ≤ 3*w+1) : (clipUnit top x).work ≤ operationBound w := by
  have hm : max top.code.magnitude.width x.magnitude.width ≤ 3*w+1 :=
    max_le (top.bounded.trans (by omega)) hx
  dsimp only [clipUnit]
  unfold operationBound
  by_cases hb : (SizedBitRuntime.sub top.code.magnitude x.magnitude).2 = true
  · rw [ite_eq_left hb]
    dsimp only []
    nlinarith
  · rw [ite_eq_right hb]
    dsimp only []
    nlinarith


/-- The emitted clipped value uses the original sign and the smaller of
    the two magnitudes. The compare bit is the same runtime borrow. -/
theorem clip_eval {w : ℕ} (top : Slot w) (x : SizedSignedRuntime.Word) :
    evaluate (clipUnit top x).value.code =
      if x.negative then -(((min (value x.magnitude) (value top.code.magnitude) : ℕ) : ℤ))
      else (((min (value x.magnitude) (value top.code.magnitude) : ℕ) : ℤ)) := by
  dsimp only [clipUnit]
  by_cases hb : (SizedBitRuntime.sub top.code.magnitude x.magnitude).2 = true
  · have hl : value top.code.magnitude ≤ value x.magnitude := by
      by_contra! hn
      have hf := (SizedBitRuntime.sub_borrow top.code.magnitude x.magnitude).2 hn.le
      rw [hb] at hf
      contradiction
    rw [ite_eq_left hb,min_eq_right hl]
    rfl
  · have hf := Bool.eq_false_iff.mpr hb
    have hl := (SizedBitRuntime.sub_borrow top.code.magnitude x.magnitude).1 hf
    rw [ite_eq_right hb,min_eq_left hl]
    have hn := BitArithmetic.decode_lt top.code.magnitude.bits
    rw [top.code.magnitude.width_eq] at hn
    have ht : value top.code.magnitude < 2^w :=
      hn.trans_le (Nat.pow_le_pow_right (by decide) top.bounded)
    have hkeep := DyadicHalfAngle.keep_value w x.magnitude (hl.trans_lt ht)
    unfold evaluate
    change (if x.negative then -(value (DyadicHalfAngle.keep w x.magnitude) : ℤ)
         else (value (DyadicHalfAngle.keep w x.magnitude) : ℤ)) = _
    rw [hkeep]

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicFixedPoint
