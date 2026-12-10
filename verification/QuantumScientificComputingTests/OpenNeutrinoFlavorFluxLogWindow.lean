module

public import QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow.NeutrinoFlavor

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace NeutrinoFlavorCheck

open QuantumScientificComputing.NeutrinoFlavor

/-- Read the beam-zero coefficient from the three-row response certificate. -/
theorem cubic_flux_coefficient : (1 : Rat) + 2 * responseBeamZero.1 = -1/2 :=
  critical_cubic_coefficient.2.2.2

/-- Check the full arithmetic expression independently of the gap definition. -/
theorem quartic_gap_value :
    ((1 : Rat) + 2 * responseBeamZero.1) * (1/4) *
      ((81/64) * (81/64) + (27/64) * (27/64) + (54/64) * (54/64)) =
      -5103/16384 :=
  critical_quartic_gap

/-- The difference of the two classical predictions has a negative quartic coefficient. -/
theorem quartic_gap_negative : quarticGap < 0 := by
  rw [critical_quartic_gap]
  decide +kernel

#print axioms cubic_flux_coefficient
#print axioms quartic_gap_value
#print axioms quartic_gap_negative

end NeutrinoFlavorCheck

#print axioms QuantumScientificComputing.NeutrinoFlavor.Pair
#print axioms QuantumScientificComputing.NeutrinoFlavor.plus
#print axioms QuantumScientificComputing.NeutrinoFlavor.times
#print axioms QuantumScientificComputing.NeutrinoFlavor.real
#print axioms QuantumScientificComputing.NeutrinoFlavor.sqNorm
#print axioms QuantumScientificComputing.NeutrinoFlavor.responseBeamZero
#print axioms QuantumScientificComputing.NeutrinoFlavor.fluxCoefficient
#print axioms QuantumScientificComputing.NeutrinoFlavor.quarticGap
#print axioms QuantumScientificComputing.NeutrinoFlavor.critical_cubic_coefficient
#print axioms QuantumScientificComputing.NeutrinoFlavor.critical_quartic_gap

end
