module

public import QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.Round3

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
open QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow

example (f : ℝ) :
    (1 - (-1 + 2 * f) ^ 2) * (1 - (1 - 2 * f / 3) ^ 2) -
      (-(1 - 4 * f / 3) - (-1 + 2 * f) * (1 - 2 * f / 3)) ^ 2 =
        (32 / 9) * f ^ 2 * (1 - f) :=
  neutrino_gram f

example (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt fluxProfile ((1 - x / 4) / (1 + x / 4) ^ 3) x :=
  neutrino_profile_derivative x hx

example (x growth : ℝ) (hx : 0 ≤ x) (hg : growth ^ 2 = 1 / 2) :
    (2 * growth * x * ((1 - x / 4) / (1 + x / 4) ^ 3)) ^ 2 =
      2 * fluxProfile x ^ 2 * (1 - fluxProfile x) :=
  neutrino_pulse x growth hx hg

example :
    (-(1 / 2 : ℚ)) * (1 / 4) * ((81 / 64)^2 + (27 / 64)^2 + (54 / 64)^2) =
      -5103 / 16384 :=
  neutrino_seed_gap

example :
    (2 : ℚ) * (9 / 8 + 1 / 8 + 1 / 2)^2 - ((9 / 8)^2 + (1 / 8)^2 + (1 / 2)^2) =
      147 / 32 :=
  neutrino_haar_fourth

-- The derivative of the explicit profile supplies the slope in the squared equation.
example (x growth : ℝ) (hx : 0 ≤ x) (hg : growth ^ 2 = 1 / 2) :
    (2 * growth * x * deriv (fun z : ℝ => z / (1 + z / 4) ^ 2) x) ^ 2 =
      2 * (x / (1 + x / 4) ^ 2) ^ 2 * (1 - x / (1 + x / 4) ^ 2) := by
  change (2 * growth * x * deriv fluxProfile x) ^ 2 =
    2 * fluxProfile x ^ 2 * (1 - fluxProfile x)
  rw [(neutrino_profile_derivative x hx).deriv]
  exact neutrino_pulse x growth hx hg

#print axioms QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.neutrino_gram
#print axioms QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.neutrino_profile_derivative
#print axioms QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.neutrino_pulse
#print axioms QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.neutrino_seed_gap
#print axioms QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.neutrino_haar_fourth

#print axioms QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.fluxProfile

end
