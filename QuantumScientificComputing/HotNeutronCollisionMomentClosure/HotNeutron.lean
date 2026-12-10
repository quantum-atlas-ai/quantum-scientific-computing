module

public import Qatlib.Foundations.FiniteCertCore.WeightedRation.RationalWeightedBounds
public import Qatlib.Foundations.FiniteCombin.FejerWeights.FejerWeightMass

/-! Finite rational certificates for folded spectra and shared sector bounds.

-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.HotNeutron

@[expose] public section

/-- Integrate rational residuals against the listed atom masses. -/
abbrev weighted := Qatlib.Foundations.FiniteCertCore.WeightedRation.weighted

/-- Add the masses of the folded atoms. -/
abbrev mass := Qatlib.Foundations.FiniteCertCore.WeightedRation.mass

/-- Pointwise signed residual bounds integrate to bounds for every finite
rational spectrum with nonnegative atom masses. -/
theorem atomic_residual (cells : List (Rat × Rat)) (r : Rat)
    (h : ∀ c ∈ cells, 0 ≤ c.1 ∧ -r ≤ c.2 ∧ c.2 ≤ r) :
    mass cells * (-r) ≤ weighted cells ∧ weighted cells ≤ mass cells * r :=
  Qatlib.Foundations.FiniteCertCore.WeightedRation.weighted_mem_scaled_interval cells r h

/-- The unnormalized triangular weights of the Fejér detector sum to the
square of the bandwidth parameter. -/
theorem fejer_numerator_mass (n : Nat) :
    (List.range n).sum + ((List.range n).map (fun k => n - k)).sum = n * n :=
  Qatlib.Foundations.FiniteCombin.FejerWeights.fejer_numerator_mass n

/-- A shared sector mixture obeys a common upper bound on priced residuals. -/
theorem sector_dual_upper (pairs : List (Rat × Rat)) (bound : Rat)
    (sector : ∀ p ∈ pairs, 0 ≤ p.1 ∧ p.2 ≤ bound) :
    weighted pairs ≤ mass pairs * bound :=
  Qatlib.Foundations.FiniteCertCore.WeightedRation.weighted_le_mass_mul pairs bound sector

end
end QuantumScientificComputing.HotNeutron
