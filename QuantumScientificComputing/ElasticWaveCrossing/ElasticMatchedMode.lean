module

public import Qatlib.Foundations.DiscreteSteps.Alternation.AlternatingIteration
public import Init.Grind

/-!
# Nyquist projection bound

-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Round2.Elastic

/-- In a Nyquist slice the squared projection of the second normal stress is at
most half the squared second-axis difference symbol. This version clears the
positive common scale `q` and the total gradient symbol denominator.
`B/q` represents `|d₂|²` and `M/q` represents `|d|²`. -/
theorem nyquistProjectionBound (B M q : Int)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hq : 0 ≤ q) (hNyquist : 4*q ≤ M) :
    2*q*(2*B*M-B*B) ≤ B*M*M := by
  have hb := Int.mul_nonneg hB hM
  have hs := Int.mul_nonneg (Int.mul_nonneg hq hB) hB
  have hh := Int.mul_le_mul_of_nonneg_right hNyquist hb
  grind

end Round2.Elastic
