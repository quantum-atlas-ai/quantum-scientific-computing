module

import Init.Grind
public import QuantumScientificComputing.EllipticExceedance.EllipticCutRound3

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.EllipticExceedance.Round3

/-- Subtracting the estimated probabilities doubles their possible absolute
error. Two candidate counts then have strictly separated intervals. -/
private theorem separatedEstimateDifference
    (scale err lower upper plus minus estimatePlus estimateMinus : Int)
    (hscale : 0 < scale) (horder : lower < upper) (hbudget : 4 * err < scale)
    (hcount : plus - minus = scale * lower)
    (hplus : estimatePlus ≤ plus + err) (hminus : minus - err ≤ estimateMinus) :
    estimatePlus - estimateMinus < scale * upper - 2 * err := by
  simpa using countGap (estimatePlus - estimateMinus) (2 * err) 0 scale lower upper
    hscale horder (by omega) (by omega)

-- A perturbation below the half-step margin preserves both sides of k = 2.
example : (8 : Int) * (2 * 2 - 1) < 2 * (8 * 2 + (-3)) :=
  (cutThreshold 8 (-3) 2 2 (by decide) (by decide) (by decide)).2 (by decide)

example : ¬ ((8 : Int) * (2 * 2 - 1) < 2 * (8 * 1 + 3)) := by
  intro h
  have hk := (cutThreshold 8 3 1 2 (by decide) (by decide) (by decide)).1 h
  omega

#print axioms cutThreshold
#print axioms countGap
#print axioms separatedEstimateDifference
