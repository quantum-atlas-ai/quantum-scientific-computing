module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!

# Discrete energy and load identities for Galerkin certificates

Two-node quadrature, the tensor stiffness denominators, and exact load identities
give the scalar bounds used in the finite-dimensional construction.
-/

public section

set_option autoImplicit false

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

open scoped BigOperators

/-- Two opposite Gauss evaluations split the center and slope contributions. -/
theorem gauss_split (c d r s : ℝ) :
    ((c + d) * (r + s) + (c - d) * (r - s)) / 2 = c * r + d * s := by
  ring

/-- The two Gauss nodes integrate a product of affine nodal interpolants exactly. -/
theorem gauss_affine_product (a b c d ξ : ℝ) (hξ : ξ ^ 2 = 1 / 12) :
    (((a + b) / 2 + ξ * (b - a)) * ((c + d) / 2 + ξ * (d - c)) +
      ((a + b) / 2 - ξ * (b - a)) * ((c + d) / 2 - ξ * (d - c))) / 2 =
      (2 * a * c + a * d + b * c + 2 * b * d) / 6 := by
  rw [gauss_split]
  calc
    _ = (a + b) / 2 * ((c + d) / 2) + ξ ^ 2 * ((b - a) * (d - c)) := by ring
    _ = _ := by rw [hξ]; ring

/-- Splitting a tensor stiffness eigenvalue into its two directional energies
bounds the weighted transverse derivative without a smallest-mesh penalty. -/
theorem transverse_energy_bound (cx cy dx dy a : ℝ)
    (hcy : 0 ≤ cy)
    (hden : 0 < dx ^ 2 * cy + a * cx * dy ^ 2) :
    a * cx * dy ^ 2 / (dx ^ 2 * cy + a * cx * dy ^ 2) ≤ 1 := by
  apply (div_le_iff₀ hden).2
  have hx := mul_nonneg (sq_nonneg dx) hcy
  linarith

/-- A transverse mass eigenvalue at least one third gives an absolute bound for
the inverse-scaled horizontal derivative used in the paired load. -/
theorem horizontal_pair_energy_bound (cx cy dx dy a : ℝ)
    (hcx : 0 ≤ cx) (hcy : 1 / 3 ≤ cy) (ha : 0 ≤ a)
    (hden : 0 < dx ^ 2 * cy + a * cx * dy ^ 2) :
    dx ^ 2 / (dx ^ 2 * cy + a * cx * dy ^ 2) ≤ 3 := by
  apply (div_le_iff₀ hden).2
  have hx := mul_nonneg (sq_nonneg dx) (sub_nonneg.mpr hcy)
  have hy := mul_nonneg (mul_nonneg ha hcx) (sq_nonneg dy)
  nlinarith only [hx, hy]

/-- A complete opposite-sign pair contracts with the two cell-mean primitive
values, including the case of different affine slopes in the two cells. -/
theorem pair_integral_identity (h b v₀ v₁ v₂ : ℝ) (hh : 0 < h) :
    (b * h * (v₀ + v₁) / 2) - (b * h * (v₁ + v₂) / 2) =
      -(b * h ^ 2 / 2) * ((v₁ - v₀) / h + (v₂ - v₁) / h) := by
  field_simp [ne_of_gt hh]
  ring

/-- Four quarter-cell values leave the constant, linear and quadratic moments
shown here. The moments use the normalized cell coordinate. -/
theorem hidden_quarter_moments :
    let moment := fun (k : ℕ) (lo hi : ℝ) => (hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1)
    let eta := fun k => moment k 0 (1 / 4) - moment k (1 / 4) (1 / 2) -
      moment k (1 / 2) (3 / 4) + moment k (3 / 4) 1
    eta 0 = 0 ∧ eta 1 = 0 ∧ eta 2 = 1 / 16 := by
  norm_num

/-- Upper bounding a pointwise multiplier and the evaluation map bounds the
absolute quadratic form of the implemented preconditioned perturbation. -/
theorem diagonal_perturbation_energy {ι : Type*} [Fintype ι]
    (v c : ι → ℝ) (q normSq : ℝ) (hq : 0 ≤ q)
    (hc : ∀ i, |c i| ≤ q) (hv : ∑ i, (v i) ^ 2 ≤ normSq) :
    |∑ i, c i * (v i) ^ 2| ≤ q * normSq := by
  calc
    _ ≤ ∑ i, |c i * (v i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, q * (v i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (sq_nonneg (v i))]
      exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (v i))
    _ = q * ∑ i, (v i) ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hq

/-- The implemented multiplier factorization controls a preconditioned
bilinear form by the two weighted energies. -/
theorem diagonal_perturbation_bilinear {ι : Type*} [Fintype ι]
    (v w c : ι → ℝ) (q a b : ℝ) (hq : 0 ≤ q)
    (hc : ∀ i, |c i| ≤ q) (hv : ∑ i, (v i) ^ 2 ≤ a) (hw : ∑ i, (w i) ^ 2 ≤ b) :
    |∑ i, c i * (v i * w i)| ≤ q * (a + b) / 2 := by
  have localBound (i : ι) : 2 * |c i * (v i * w i)| ≤ q * ((v i) ^ 2 + (w i) ^ 2) := by
    have hab : 2 * (|v i| * |w i|) ≤ (v i) ^ 2 + (w i) ^ 2 := by
      have hs := sq_nonneg (|v i| - |w i|)
      have hv' : |v i| ^ 2 = (v i) ^ 2 := sq_abs _
      have hw' : |w i| ^ 2 = (w i) ^ 2 := sq_abs _
      nlinarith only [hs, hv', hw']
    calc
      2 * |c i * (v i * w i)| = (2 * (|v i| * |w i|)) * |c i| := by
        rw [abs_mul, abs_mul]
        ring
      _ ≤ (2 * (|v i| * |w i|)) * q :=
        mul_le_mul_of_nonneg_left (hc i)
          (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      _ ≤ ((v i) ^ 2 + (w i) ^ 2) * q := mul_le_mul_of_nonneg_right hab hq
      _ = _ := mul_comm _ _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hab := mul_le_mul_of_nonneg_left (add_le_add hv hw) hq
  have htriangle := Finset.abs_sum_le_sum_abs (fun i => c i * (v i * w i)) Finset.univ
  linarith only [hsum, hab, htriangle]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
