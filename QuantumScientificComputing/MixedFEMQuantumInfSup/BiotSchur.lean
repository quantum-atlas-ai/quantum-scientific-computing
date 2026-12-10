module

public import Init.Grind

/-!

# Integer arithmetic for Biot Schur storage and hanging nodes

These lemmas verify local midpoint interpolation and the denominator-cleared
algebra of the modal storage bound. The reduced-storage inequality takes the
summed reciprocal bound as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.MixedFEMQuantumInfSup

/-- Multiplying the storage identity by its modal denominator gives this polynomial
identity. Integer variables may represent numerators of the common exact scaling. -/
theorem modalStorageCleared (a t σ y : Int) :
    (a * a * t * y * y) * (σ + t) - a * a * t * t * y * y = a * a * t * σ * y * y := by
  grind

/-- Doubling a midpoint interpolation avoids fractions. Its squared energy is at most
twice the total squared endpoint energy, even when the endpoint values have mixed signs. -/
theorem hangingMidpointEnergy (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := Int.mul_nonneg (a := a - b) (b := a - b)
  have hsq : 0 ≤ (a - b) * (a - b) := by
    by_cases hn : 0 ≤ a - b
    · exact h hn hn
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  grind

/-- One diagonal Schur mode obeys the common-denominator reciprocal bound.
`scaled` encodes `q * y² / (σ + t)` with a positive common scaling factor `q`. -/
theorem scaledModeBound (σ₀ σ t q y scaled : Int)
    (hm : σ₀ ≤ σ) (hz : 0 ≤ scaled) (hvalue : (σ + t) * scaled = q * y * y) :
    (σ₀ + t) * scaled ≤ q * y * y := by
  have h := Int.mul_le_mul_of_nonneg_right (show σ₀ + t ≤ σ + t by omega) hz
  omega

/-- Given the summed reciprocal bound, the mechanical elimination satisfies the
reduced-storage lower bound after clearing the modal denominator. -/
theorem scaledStorageLowerBound (a t σ₀ q p z : Int)
    (hsum : (σ₀ + t) * z ≤ q * p) :
    a * a * t * σ₀ * q * p ≤
      (a * a * t * q * p - a * a * t * t * z) * (σ₀ + t) := by
  have hmul : 0 ≤ (a * t) * (a * t) := by
    by_cases h : 0 ≤ a * t
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h := Int.mul_le_mul_of_nonneg_left hsum hmul
  grind

end QuantumScientificComputing.MixedFEMQuantumInfSup
