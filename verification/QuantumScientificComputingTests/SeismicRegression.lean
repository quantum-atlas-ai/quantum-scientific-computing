module

public import QuantumScientificComputing.LayeredBasinSeismicReceiverScaling.Seismic

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open Lean.Grind
open Round2.Seismic

example {R : Type} [CommRing R] (δ vP vM v0 ep em bP bM κP κM invP invM q : R)
    (hJ : bP - bM + 8 * (κP - κM) = 0)
    (hP : 8 * (vP - v0 - ep) = 4 * δ * invP * q + δ * δ * (bP + 8 * κP))
    (hM : 8 * (vM - v0 - em) = -(4 * δ * invM * q) + δ * δ * (bM + 8 * κM)) :
    8 * (vP - vM) = 4 * δ * (invP + invM) * q + 8 * (ep - em) :=
  correctedNormalDerivative δ vP vM v0 ep em bP bM κP κM invP invM q hJ hP hM

example : (8 : Int) * (14 - 3) = 4 * 2 * (1 + 2) * 3 + 8 * (1 - (-1)) :=
  correctedNormalDerivative 2 14 3 10 1 (-1) 8 0 (-1) 0 1 2 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : (3 : Int) * (2 + 5) * 4 ^ 2 - 2 * 3 * 2 * 4 ^ 2 = 144 := calc
  _ = (3 : Int) * (5 - 2) * 4 ^ 2 := areaMinusCompliance 3 2 5 4
  _ = 144 := by decide +kernel

/-- The two normalized energies are 1/384 and 1/192, with relative tolerance 1/4. -/
theorem noQuarterRelativeEstimate (estimate : Rat)
    (upper : estimate ≤ 1 / 384 + (1 / 384) * (1 / 4))
    (lower : 1 / 192 - (1 / 192) * (1 / 4) ≤ estimate) : False :=
  no_common_receiver_estimate estimate (1 / 384) (1 / 192)
    ((1 / 384) * (1 / 4)) ((1 / 192) * (1 / 4)) (by decide +kernel) upper lower

#print axioms noQuarterRelativeEstimate

#print axioms correctedNormalDerivative
#print axioms areaMinusCompliance

#print axioms Round2.Seismic.no_common_receiver_estimate

end
