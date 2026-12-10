module

public import Init.Grind

/-!

# Strict cut threshold and exact-count gap for an elliptic exceedance family
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.EllipticExceedance.Round3

/-- A perturbation smaller than half a cut increment preserves the threshold.
Both sides of the strict comparison use twice the common score scale. -/
theorem cutThreshold (q perturbation cut k : Int)
    (hq : 0 < q) (hlo : -q < 2 * perturbation) (hhi : 2 * perturbation < q) :
    q * (2 * k - 1) < 2 * (q * cut + perturbation) ↔ k ≤ cut := by
  constructor
  · intro h
    by_cases hkc : k ≤ cut
    · exact hkc
    · have hi : 2 * cut ≤ 2 * k - 2 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hq)
      grind
  · intro h
    have hi : 2 * k ≤ 2 * cut := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hq)
    grind

/-- Positive integer count spacing makes perturbed count intervals disjoint. -/
theorem countGap (p err background q a b : Int)
    (hq : 0 < q) (hab : a < b) (hsmall : 2 * err < q)
    (hupper : p ≤ background + q * a + err) :
    p < background + q * b - err := by
  have hi : a + 1 ≤ b := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt hq)
  grind

end QuantumScientificComputing.EllipticExceedance.Round3
