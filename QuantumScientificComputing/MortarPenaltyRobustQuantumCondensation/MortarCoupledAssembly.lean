module

public import Qatlib.Foundations.FiniteCertCore.EnergyBounds.IntegerEnergyBounds

/-!

# Integer energy bounds for coupled mortar assembly
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation

export Qatlib.Foundations.FiniteCertCore.EnergyBounds (local_le_assembled gather_majorant)

end QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation
