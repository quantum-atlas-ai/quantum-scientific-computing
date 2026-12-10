module

public import Qatlib.Foundations.FiniteCertCore.EnergyBounds.IntegerEnergyBounds
import Lean.Elab.Tactic.Omega

/-!

Round 3 arithmetic certificates for the 1995 research draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation

export Qatlib.Foundations.FiniteCertCore.EnergyBounds (trace_assembly)

/-- Diagonal inverse intervals are disjoint when the contrast dominates the local
spectral-equivalence ratio. This is the scalar decision used in the relabeling reduction. -/
theorem inverse_intervals_separated (b B s lo hi : Int)
    (hb : 0 < b) (hB : b < B) (hs : 0 < s)
    (hlo : s ≤ b * lo) (hhi : B * hi ≤ s) :
    hi < lo := by
  apply Int.lt_of_not_ge
  intro h
  have hloPos : 0 < lo := by
    apply Int.lt_of_not_ge
    intro hn
    have hz := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ b) hn
    omega
  have hl := Int.mul_lt_mul_of_pos_right hB hloPos
  have hh := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ B)
  omega

end QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation
