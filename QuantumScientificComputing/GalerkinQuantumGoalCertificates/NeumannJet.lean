module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!

# Finite Neumann residual and directional iteration bounds

The finite Neumann iteration has an exact residual over any ring. Scalar
recurrence inequalities control the primal and directional levels together.
-/

public section

set_option autoImplicit false

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

open scoped BigOperators

/-- The ordered Neumann polynomial has precisely the expected residual. -/
theorem neumann_residual {R : Type*} [Ring R] (P : R) (K : ℕ) :
    (1 - P) * (∑ k ∈ Finset.range K, P ^ k) = 1 - P ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
      abel

/-- An actual computed Neumann state has only the final geometric tail in its
preconditioned equation. This applies to the upper-triangular tangent system. -/
theorem neumann_residual_applied {R : Type*} [Ring R] (P F : R) (K : ℕ) :
    (1 - P) * ((∑ k ∈ Finset.range K, P ^ k) * F) = F - P ^ K * F := by
  rw [← mul_assoc, neumann_residual, sub_mul, one_mul]

/-- The first-order norm majorant is preserved by one step of the same
preconditioned primal and tangent iteration. -/
theorem jet_majorant_step (q B x y x' y' : ℝ) (k : ℕ)
    (hq : 0 ≤ q) (hx : x ≤ B * q ^ k)
    (hy : y ≤ ((k : ℝ) + 1) * (B * q ^ k))
    (hx' : x' ≤ q * x) (hy' : y' ≤ q * y + q * x) :
    x' ≤ B * q ^ (k + 1) ∧
      y' ≤ (((k + 1 : ℕ) : ℝ) + 1) * (B * q ^ (k + 1)) := by
  have hxq := mul_le_mul_of_nonneg_left hx hq
  have hyq := mul_le_mul_of_nonneg_left hy hq
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  constructor
  · calc
      x' ≤ q * (B * q ^ k) := hx'.trans hxq
      _ = _ := by ring
  · calc
      y' ≤ q * (((k : ℝ) + 1) * (B * q ^ k)) + q * (B * q ^ k) :=
        hy'.trans (add_le_add hyq hxq)
      _ = _ := by ring

/-- The first-order Neumann recurrence has the claimed level envelope for every
length, including levels whose primal and directional loads start at different values. -/
theorem jet_level_envelope (q B : ℝ) (x y : ℕ → ℝ) (hq : 0 ≤ q)
    (hx : x 0 ≤ B) (hy : y 0 ≤ B)
    (stepX : ∀ k, x (k + 1) ≤ q * x k)
    (stepY : ∀ k, y (k + 1) ≤ q * y k + q * x k)
    (k : ℕ) :
    x k ≤ B * q ^ k ∧ y k ≤ ((k : ℝ) + 1) * (B * q ^ k) := by
  induction k with
  | zero => simpa using And.intro hx hy
  | succ k ih =>
      exact jet_majorant_step q B (x k) (y k) (x (k + 1)) (y (k + 1)) k
        hq ih.1 ih.2 (stepX k) (stepY k)

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
