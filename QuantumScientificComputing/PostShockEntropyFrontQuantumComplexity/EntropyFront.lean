module

public import Qatlib.Concepts.PrefixOpt.RightmostMin.MonotonePrefix
public import Mathlib.Tactic.Ring

/-!
# Shock entropy numerator identity

-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace QcfdRound2.EntropyFront

/-- The numerator of the ideal-gas shock entropy derivative has a double zero. -/
theorem entropy_derivative_numerator (β z : ℝ) :
    (z + β) * (β * z + 1) - (1 + β)^2 * z = β * (z - 1)^2 := by
  ring

end QcfdRound2.EntropyFront
