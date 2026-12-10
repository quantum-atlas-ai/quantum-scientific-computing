module

public import Init.Grind.Ring.Basic
public import Init.Grind.Ordered.Rat
import Lean.Elab.Tactic.Grind

/-!

Algebraic interface cancellation, one-sided area bias, and separated receiver bands.
-/

set_option autoImplicit false
set_option warningAsError true

open Lean.Grind

namespace Round2.Seismic

@[expose] public section

/-- After clearing denominators, the two half-cell Taylor quadratic terms
are exactly cancelled by the velocity corrector jump. -/
theorem correctedNormalDerivative {R : Type} [CommRing R]
    (δ vP vM v0 ep em bP bM κP κM invP invM q : R)
    (hJ : bP - bM + 8 * (κP - κM) = 0)
    (hP : 8 * (vP - v0 - ep) = 4 * δ * invP * q + δ * δ * (bP + 8 * κP))
    (hM : 8 * (vM - v0 - em) = -(4 * δ * invM * q) + δ * δ * (bM + 8 * κM)) :
    8 * (vP - vM) = 4 * δ * (invP + invM) * q + 8 * (ep - em) := by
  have hsame : bP + 8 * κP = bM + 8 * κM := by grind
  rw [hsame] at hP
  calc
    8 * (vP - vM) = 8 * (vP - v0 - ep) - 8 * (vM - v0 - em) + 8 * (ep - em) := by grind
    _ = _ := by rw [hP, hM]; grind

/-- Twice the bias from an area-only assignment is the one-sided difference
of compliance times the squared traction and intersection volume. -/
theorem areaMinusCompliance {R : Type} [CommRing R] (volume invP invM traction : R) :
    volume * (invP + invM) * traction ^ 2 - 2 * volume * invP * traction ^ 2 =
      volume * (invM - invP) * traction ^ 2 := by
  grind


/-- Disjoint relative-error bands preclude a common accepted answer. -/
theorem no_common_receiver_estimate (estimate low high lowRadius highRadius : Rat)
    (separate : low + lowRadius < high - highRadius)
    (lowAcceptance : estimate ≤ low + lowRadius)
    (highAcceptance : high - highRadius ≤ estimate) : False := by
  exact (Rat.not_le.mpr separate) (Rat.le_trans highAcceptance lowAcceptance)

end
end Round2.Seismic
