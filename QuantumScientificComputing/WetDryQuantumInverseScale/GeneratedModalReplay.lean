module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotorReplay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The signed integer reference consumes the outputs of the actual setup,
angle powering, coefficient loops and checked Schur replay. A successful
public execution returns the two integers from this same calculation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReplay

open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)
open PublicFixedPoint PublicGridCoefficients
open PublicSegmentSchedule (width)
open PublicSegmentSeed GeneratedModalReadout
open ModalRankReadout (chain_some)
open SegmentGenerator

/-- Encode exactly the coefficient whose magnitude fits the signed slot. -/
theorem literal_eval (k : ℕ) (z : ℤ)
    (h : z.natAbs*2^(precision k+1) < 2^(width k)) :
    evaluate (literal k z).code = z*(2 : ℤ)^(precision k+1) := by
  have hn := ModalBitReadout.natural_correct (width k) (z.natAbs*2^(precision k+1)) h
  change ((SizedBitRuntime.value (scalar (width k)
    (z.natAbs*2^(precision k+1))).code.magnitude : ℕ) : ℤ) = _ at hn
  unfold literal signedScalar
  dsimp only [evaluate]
  rw [hn]
  push_cast
  by_cases hz : z < 0
  · simp only [decide_eq_true_eq,ite_eq_left hz]
    rw [abs_of_neg hz]
    ring
  · simp only [decide_eq_true_eq,ite_eq_right hz]
    rw [abs_of_nonneg (by omega : 0 ≤ z)]

/-- An accepted destination slot preserves exactly the indicated binary
    shift, including for a negative Schur coefficient. -/
theorem shift_eval {w : ℕ} (b : ℕ) (a out : Slot w)
    (h : (shiftRun b a).value = some out) :
    evaluate out.code = 2^b*evaluate a.code := by
  rw [BoundedSchurWord.pack_correct _ _ _ h]
  dsimp only [evaluate]
  rw [MeteredSquareRoot.padLow_value]
  push_cast
  split <;> ring

def HornerFits (k : ℕ) (z : ℤ) : Prop :=
  z.natAbs*2^(precision k+1) < 2^(width k)

/-- Horner evaluation uses the divided full product before adding the
    next exact dyadic coefficient. -/
theorem horner_eval (k : ℕ) (x acc out : Code k) (z : ℤ) (fits : HornerFits k z)
    (h : (horner k x acc z).value = some out) :
    evaluate out.code = (evaluate x.code*evaluate acc.code)/2^(precision k+1)+
      z*2^(precision k+1) := by
  obtain ⟨a,ha,h⟩ := chain_some _ _ _ h
  obtain ⟨c,hc,h⟩ := chain_some _ _ _ h
  have h' : literal k z = c := Option.some.inj hc
  rw [addSlots_correct _ _ _ h,product_eval _ _ _ _ ha,← h',literal_eval k z fits]

def integerCubic (s x : ℤ) (p : Cubic) : ℤ :=
  let a := p.third*s
  let b := x*a/s+p.second*s
  let c := x*b/s+p.first*s
  x*c/s+p.constant*s

/-- The cubic coefficient table agrees with the integer address-local
    stencil with exactly three floor divisions in their actual order. -/
theorem evalCubic_replay (k : ℕ) (x out : Code k) (p : Cubic)
    (h₀ : HornerFits k p.constant) (h₁ : HornerFits k p.first)
    (h₂ : HornerFits k p.second) (h₃ : HornerFits k p.third)
    (h : (evalCubic k x p).value = some out) :
    evaluate out.code = integerCubic (2^(precision k+1)) (evaluate x.code) p := by
  obtain ⟨a,ha,h⟩ := chain_some _ _ _ h
  obtain ⟨b,hb,h⟩ := chain_some _ _ _ h
  obtain ⟨c,hc,h⟩ := chain_some _ _ _ h
  have he : literal k p.third = a := Option.some.inj ha
  rw [horner_eval _ _ _ _ _ h₀ h,horner_eval _ _ _ _ _ h₁ hc,
    horner_eval _ _ _ _ _ h₂ hb,← he,literal_eval _ _ h₃]
  rfl

/-- The generated count includes the original factor n, with exactly
    the same number of low zero digits as the scale used by the solve. -/
theorem grid_scale (k : ℕ) (s : Code k) (h : (shiftRun k (setup k).value.one).value = some s) :
    evaluate s.code = (2 : ℤ)^k*2^(precision k+1) := by
  rw [shift_eval _ _ _ h]
  dsimp only [setup]
  rw [positive_eval,DyadicHalfAngle.scale_value,Nat.cast_pow,Nat.cast_ofNat]

/-- The successful output arises by generating the grid scale and
    eigenvalue, aggregating the emitted frequency tables, then replaying
    the exact final integer rank-one formula. -/
theorem execute_replay (k : ℕ) (out : Code k × Code k)
    (h : (execute k).value = some out) :
    ∃ (ν β : Code k) (a : ModalBitReadout.Output (width k)),
      (symbol k (setup k).value 1).value = some ν ∧
      (shiftRun (2*k) ν).value = some β ∧
      (gathered k (setup k).value β).value = some a ∧
      evaluate β.code = 2^(2*k)*evaluate ν.code ∧
      0 < evaluate β.code*((2 : ℤ)^k*2^(precision k+1)+4*evaluate a.contactSum.code) ∧
      evaluate out.1.code = evaluate a.drive.code ∧
      evaluate out.2.code = evaluate a.drive.code-
        (4*(2^k*2^(precision k+1))*evaluate a.mixed.code^2)/
          (evaluate β.code*(2^k*2^(precision k+1)+4*evaluate a.contactSum.code)) := by
  dsimp only [execute] at h
  split at h
  · contradiction
  · obtain ⟨ν,hν,h⟩ := chain_some _ _ _ h
    obtain ⟨β,hβ,h⟩ := chain_some _ _ _ h
    obtain ⟨s,hs,h⟩ := chain_some _ _ _ h
    obtain ⟨a,ha,h⟩ := chain_some _ _ _ h
    have hx := ModalRankReadout.finish_correct s β a out h
    rw [grid_scale k s hs] at hx
    exact ⟨ν,β,a,hν,hβ,ha,shift_eval _ _ _ hβ,hx⟩

end QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReplay
