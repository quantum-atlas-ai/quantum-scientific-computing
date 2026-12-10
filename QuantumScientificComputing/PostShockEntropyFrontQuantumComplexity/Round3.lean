module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Agreement cone and post-shock entropy derivative

-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.PostShockEntropyFrontQuantumComplexity

@[expose] public section

/-- A reflected ray stays a positive distance inside the agreement cone when its
speed differs from the left cone boundary by at most half the slab width per horizon. -/
theorem reflected_in_agreement_cone (x h s Λ t T : ℝ)
    (hh : 0 < h) (htT : t ≤ T) (hs : 0 ≤ Λ + s)
    (hslack : (Λ + s) * T ≤ h / 2) :
    x + s * t < x + h - Λ * t := by
  have hprod := mul_le_mul_of_nonneg_left htT hs
  nlinarith

/-- The differentiated shock entropy has a positive, bounded denominator
on the fixed pressure-ratio window. -/
theorem entropy_denominator_bounds (β z : ℝ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 1 ≤ z) (hz2 : z ≤ 2) :
    0 < z * (z + β) * (β * z + 1) ∧ z * (z + β) * (β * z + 1) ≤ 18 := by
  have hz0 : 0 < z := by linarith
  have hbz := mul_pos hβ hz0
  have hright : β * z + 1 ≤ 3 := by
    linarith [mul_le_mul_of_nonneg_right hβ1 hz0.le]
  have hleft : z * (z + β) ≤ 6 := by
    calc
      _ ≤ 2 * (z + β) := mul_le_mul_of_nonneg_right hz2 (by linarith)
      _ ≤ 6 := by linarith
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right hleft (by positivity)).trans (by linarith)⟩

/-- The ideal-gas entropy derivative dominates a quadratic with a uniform coefficient. -/
theorem entropy_density_lower (β z : ℝ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 1 ≤ z) (hz2 : z ≤ 2) :
    β * (z - 1) ^ 2 / 18 ≤ β * (z - 1) ^ 2 / (z * (z + β) * (β * z + 1)) := by
  obtain ⟨hden, hbound⟩ := entropy_denominator_bounds β z hβ hβ1 hz hz2
  exact div_le_div_of_nonneg_left (by positivity) hden hbound

end

end QuantumScientificComputing.PostShockEntropyFrontQuantumComplexity
