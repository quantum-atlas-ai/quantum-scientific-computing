module

public import Qatlib.Foundations.FiniteCertCore.PolyWindow.RationalPolynomial

/-! # Exact rational window certificate for a cubic Vlasov feedback path -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.VlasovFeedbackQuantumPropagation

/-!
-/

open Qatlib.Foundations.FiniteCertCore.PolyWindow

/-- The product of the four window factors after scaling each factor by eight. -/
def scaledPath : List Int :=
  mulLinear 25 (-8) (mulLinear (-8) 8 (mulLinear 24 (-16) (mulLinear 25 (-16) [1])))

/-- Exact leading coefficient of the isolated third-degree feedback path. -/
theorem path_integral_exact :
    windowIntegral (5 / 4) (11 / 8) 0 scaledPath / 4096 = (12961 / 983040 : Rat) := by
  decide +kernel

/-- Rational certificate for the lower bound on the leading path coefficient. -/
theorem path_integral_lower :
    (21 / 4096 : Rat) ≤ windowIntegral (5 / 4) (11 / 8) 0 scaledPath / 4096 := by
  rw [path_integral_exact]
  decide +kernel

end QuantumScientificComputing.VlasovFeedbackQuantumPropagation
