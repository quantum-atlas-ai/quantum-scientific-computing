module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotor
import Mathlib.Tactic.Linarith

/-!

An integer reference for the rounded complex product. It exposes where
rounding and saturation occur and fixes their order in binary powering.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotorReplay

open BoundedSchurWord (Slot)
open PublicFixedPoint PublicRotor
open SizedSignedRuntime (evaluate)
open SizedBitRuntime (value)
open ModalRankReadout (chain_some)

def clamp (s z : ℤ) : ℤ := max (-s) (min s z)

def project {w : ℕ} (a : PublicRotor.Pair w) : ℤ × ℤ :=
  (evaluate a.cosine.code,evaluate a.sine.code)

/-- The amount of saturation is determined by the emitted magnitude,
    even if a signed zero is represented with a negative sign. -/
theorem clip_reference {w : ℕ} (s : Slot w) (x : SizedSignedRuntime.Word) :
    evaluate (clipUnit s x).value.code = clamp (value s.code.magnitude) (evaluate x) := by
  rw [clip_eval]
  unfold clamp evaluate
  by_cases he : x.negative = true
  · rw [ite_eq_left he,ite_eq_left he]
    have hmin : min (value s.code.magnitude : ℤ) (-(value x.magnitude : ℤ)) =
        -(value x.magnitude : ℤ) := min_eq_right (by omega)
    rw [hmin]
    rcases le_total (value s.code.magnitude) (value x.magnitude) with hl | hl
    · rw [min_eq_right hl, max_eq_left (by omega)]
    · rw [min_eq_left hl,max_eq_right (by omega)]
  · rw [ite_eq_right he,ite_eq_right he]
    rcases le_total (value s.code.magnitude) (value x.magnitude) with hl | hl
    · rw [min_eq_right hl,min_eq_left (by omega),max_eq_right (by omega)]
    · rw [min_eq_left hl,min_eq_right (by omega),max_eq_right (by omega)]

/-- The two rounded addends are saturated only after summation. -/
theorem add_clip_reference {w : ℕ} (s a b : Slot w) :
    evaluate (addAndClip s a b).value.code =
      clamp (value s.code.magnitude) (evaluate a.code+evaluate b.code) := by
  dsimp only [addAndClip]
  rw [clip_reference,MeteredBitRuntime.Signed.add_result,SizedSignedRuntime.add_correct]

def combine (d s : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  (clamp s (a.1*b.1/d-a.2*b.2/d), clamp s (a.1*b.2/d+a.2*b.1/d))

/-- This is the exact reference calculation of the two output integers
    of a successful paid complex product. -/
theorem multiply_reference {w : ℕ} (p : ℕ) (scale : Slot w) (a b out : PublicRotor.Pair w)
    (h : (multiply p scale a b).value = some out) :
    project out = combine (2^(p+1)) (value scale.code.magnitude) (project a) (project b) := by
  obtain ⟨cc,hcc,h⟩ := chain_some _ _ _ h
  obtain ⟨ss,hss,h⟩ := chain_some _ _ _ h
  obtain ⟨cs,hcs,h⟩ := chain_some _ _ _ h
  obtain ⟨sc,hsc,h⟩ := chain_some _ _ _ h
  have he : (⟨(addAndClip scale cc (negate ss)).value,(addAndClip scale cs sc).value⟩ :
      PublicRotor.Pair w) = out := Option.some.inj h
  rw [← he]
  unfold project combine
  simp only [add_clip_reference,product_eval p _ _ _ hcc,product_eval p _ _ _ hss,
    product_eval p _ _ _ hcs,product_eval p _ _ _ hsc,negate,SizedSignedRuntime.negate_correct,
    sub_eq_add_neg]

def powerReplay (d s identity : ℤ) (a : ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ
  | 0,_ => (identity,0)
  | f+1,j =>
    let prev := powerReplay d s identity a f (j/2)
    let sq := combine d s prev prev
    if j%2=0 then sq else combine d s a sq

/-- Binary replay uses exactly the exponent digits and saturation order
    of the paid computation. -/
theorem power_reference {w : ℕ} (p : ℕ) (scale : Slot w) (base out : PublicRotor.Pair w)
    (fuel j : ℕ) (h : (power p scale base fuel j).value = some out) :
    project out = powerReplay (2^(p+1)) (value scale.code.magnitude)
      (evaluate scale.code) (project base) fuel j := by
  induction fuel generalizing j out with
  | zero =>
    have h' : unit scale = out := Option.some.inj h
    rw [← h']
    rfl
  | succ f ih =>
    rw [power] at h
    obtain ⟨previous,hprev,h⟩ := chain_some _ _ _ h
    obtain ⟨sq,hsq,h⟩ := chain_some _ _ _ h
    have hp := ih previous (j/2) hprev
    have hs := multiply_reference p scale previous previous sq hsq
    rw [powerReplay,← hp,← hs]
    split at h
    · rename_i he
      rw [ite_eq_left he]
      rw [← Option.some.inj h]
    · rename_i he
      rw [ite_eq_right he]
      exact multiply_reference p scale base sq out h

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotorReplay
