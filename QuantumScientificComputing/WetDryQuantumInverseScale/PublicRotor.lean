module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicFixedPoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

Public vertical frequencies and horizontal displacements use the same
binary angle power. Each digit consumes at most two rounded rotations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotor

open BoundedSchurWord (Slot)
open MeteredBitRuntime (Run)
open PublicFixedPoint
open ModalRankReadout (chain chain_bounded)

structure Pair (w : ℕ) where
  cosine : Slot w
  sine : Slot w

def unit {w : ℕ} (scale : Slot w) : Pair w := ⟨scale,BoundedSchurWord.zero w⟩

def addAndClip {w : ℕ} (scale a b : Slot w) : Run (Slot w) :=
  let sum := MeteredBitRuntime.Signed.add a.code b.code
  let out := clipUnit scale sum.value
  ⟨out.value,sum.work+out.work⟩

theorem addAndClip_bounded {w : ℕ} (scale a b : Slot w) :
    (addAndClip scale a b).work ≤ 2*operationBound w := by
  have h := MeteredBitRuntime.Signed.add_bounded a.code b.code w a.bounded b.bounded
  have hs := clip_bounded scale (MeteredBitRuntime.Signed.add a.code b.code).value (by omega)
  have hb : 2+32*(w+1) ≤ operationBound w := by unfold operationBound; nlinarith
  dsimp only [addAndClip]
  omega

/-- The real and imaginary accumulators use four rounded products;
    the two final signed additions are saturated to the unit interval. -/
def multiply {w : ℕ} (p : ℕ) (scale : Slot w) (a b : Pair w) : Run (Option (Pair w)) :=
  chain (fixedProduct p a.cosine b.cosine) fun cc =>
  chain (fixedProduct p a.sine b.sine) fun ss =>
  chain (fixedProduct p a.cosine b.sine) fun cs =>
  chain (fixedProduct p a.sine b.cosine) fun sc =>
    let re := addAndClip scale cc (negate ss)
    let im := addAndClip scale cs sc
    ⟨some ⟨re.value,im.value⟩,re.work+im.work+2⟩

def pairBound (w : ℕ) : ℕ := 8*operationBound w+6

theorem multiply_bounded {w : ℕ} (p : ℕ) (scale : Slot w) (a b : Pair w) (hp : p+2 ≤ w) :
    (multiply p scale a b).work ≤ pairBound w := by
  have hc {T U : Type} (x : Run (Option T)) (f : T → Run (Option U))
      (hx : x.work ≤ operationBound w) (r : ℕ) (h : ∀ v, (f v).work ≤ r) :
      (chain x f).work ≤ r+(operationBound w+1) :=
    (chain_bounded x f r h).trans (by omega)
  unfold multiply pairBound
  calc
    _ ≤ (4*operationBound w+2)+(operationBound w+1)+(operationBound w+1)+
        (operationBound w+1)+(operationBound w+1) := by
      refine hc _ _ (product_bounded p _ _ hp) _ fun cc => ?_
      refine hc _ _ (product_bounded p _ _ hp) _ fun ss => ?_
      refine hc _ _ (product_bounded p _ _ hp) _ fun cs => ?_
      refine hc _ _ (product_bounded p _ _ hp) _ fun sc => ?_
      have hl := addAndClip_bounded scale cc (negate ss)
      have hr := addAndClip_bounded scale cs sc
      dsimp only []
      omega
    _ = _ := by omega

/-- Restrict binary exponentiation to the public lattice digit count.
    Division of the public index by two is the right shift between digits. -/
def power {w : ℕ} (p : ℕ) (scale : Slot w) (base : Pair w) :
    ℕ → ℕ → Run (Option (Pair w))
  | 0, _ => ⟨some (unit scale),1⟩
  | fuel+1, j =>
    chain (power p scale base fuel (j/2)) fun u =>
    chain (multiply p scale u u) fun sq =>
      if j%2 = 0 then ⟨some sq,8*(w+1)⟩
      else
        let out := multiply p scale base sq
        ⟨out.value,out.work+8*(w+1)⟩

theorem power_bounded {w : ℕ} (p : ℕ) (scale : Slot w) (base : Pair w) (fuel j : ℕ)
    (hp : p+2 ≤ w) :
    (power p scale base fuel j).work ≤ 1+fuel*(2*pairBound w+8*(w+1)+2) := by
  induction fuel generalizing j with
  | zero => simp [power]
  | succ fuel ih =>
    have hx (sq : Pair w) : ((if j%2 = 0 then
        (⟨some sq,8*(w+1)⟩ : Run (Option (Pair w)))
      else
        let out := multiply p scale base sq
        ⟨out.value,out.work+8*(w+1)⟩)).work ≤ pairBound w+8*(w+1) := by
      split
      · dsimp only []
        omega
      · have hh := multiply_bounded p scale base sq hp
        dsimp only []
        omega
    have h₀ (u : Pair w) := (chain_bounded (multiply p scale u u) _
      (pairBound w+8*(w+1)) hx).trans (by
        have hh := multiply_bounded p scale u u hp
        show _ ≤ 2*pairBound w+8*(w+1)+1
        omega)
    have h := chain_bounded (power p scale base fuel (j/2)) _
      (2*pairBound w+8*(w+1)+1) h₀
    rw [power,Nat.add_mul,one_mul]
    have ih' := ih (j/2)
    refine h.trans ?_
    omega

/-- The base of the public exponentiation uses the half-angle generator
    at the resolution, and both slots reuse its emitted digits. -/
def prepare {w : ℕ} (p k : ℕ) (hp : p+2 ≤ w) : Run (Pair w) :=
  let run := DyadicHalfAngle.root p (k-2)
  let hw := DyadicHalfAngle.root_width p (k-2)
  ⟨⟨positive run.value.cosine (hw.1.trans hp),positive run.value.sine (hw.2.le.trans hp)⟩,
    run.work+4⟩

theorem prepare_bounded {w : ℕ} (p k : ℕ) (hp : p+2 ≤ w) :
    (prepare p k hp).work ≤ 8*(p+2)+k*(DyadicHalfAngle.halfBound p+2)+4 := by
  have h := DyadicHalfAngle.root_bounded p (k-2)
  have hl := Nat.mul_le_mul_right (DyadicHalfAngle.halfBound p+2) (Nat.sub_le k 2)
  dsimp only [prepare]
  omega

/-- The generating rotor encloses cosine and sine of the lattice angle
    with the half-angle error proved for its emitted words. -/
theorem prepare_correct {w : ℕ} (p k : ℕ) (hp : p+2 ≤ w) :
    let a := (prepare p k hp).value
    let theta := DyadicHalfAngle.angle (k-2)
    (number p a.cosine ≤ Real.cos theta ∧
      Real.cos theta-number p a.cosine ≤ 2/(2 : ℝ)^(p+1)) ∧
      |number p a.sine-Real.sin theta| ≤
        Real.sqrt (1/(2 : ℝ)^(p+1))+1/(2 : ℝ)^(p+1) := by
  dsimp only [prepare, number]
  simp only [positive_eval,Int.cast_natCast]
  exact ⟨DyadicHalfAngle.root_cosine p (k-2),DyadicHalfAngle.root_sine p (k-2)⟩

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotor
