module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.DiscreteEnergy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fitted tensor elements and their raw coefficient addresses


Element derivatives are in unit-square coordinates. The factors of the square
cell width in the Dirichlet energy cancel between the gradients and area.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The two end values of the horizontal derivative on a bilinear element. -/
@[expose] def horizontalSlope (v : Fin 2 × Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  v (1, j) - v (0, j)

/-- The two end values of the transverse derivative on a bilinear element. -/
@[expose] def transverseSlope (v : Fin 2 × Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  v (i, 1) - v (i, 0)

/-- The exact integral of the product of two affine factors on the unit interval. -/
@[expose] noncomputable def affineMass (u v : Fin 2 → ℝ) : ℝ :=
  (2 * u 0 * v 0 + u 0 * v 1 + u 1 * v 0 + 2 * u 1 * v 1) / 6

/-- The two opposite Gauss evaluations read from the same affine factor. -/
@[expose] noncomputable def affineGauss (u : Fin 2 → ℝ) (ξ : ℝ) : ℝ :=
  (u 0 + u 1) / 2 + ξ * (u 1 - u 0)

/-- The local stiffness pairing from the square's Dirichlet energy. -/
@[expose] noncomputable def fittedCell (a : ℝ) (u v : Fin 2 × Fin 2 → ℝ) : ℝ :=
  affineMass (horizontalSlope u) (horizontalSlope v) +
    a * affineMass (transverseSlope u) (transverseSlope v)

/-- The exact local matrix is also the symmetric two-point Gauss derivative pairing. -/
theorem fittedCell_eq_gauss (a ξ : ℝ) (hξ : ξ^2 = 1/12)
    (u v : Fin 2 × Fin 2 → ℝ) :
    fittedCell a u v =
      (affineGauss (horizontalSlope u) ξ * affineGauss (horizontalSlope v) ξ +
       affineGauss (horizontalSlope u) (-ξ) * affineGauss (horizontalSlope v) (-ξ)) / 2 +
      a * ((affineGauss (transverseSlope u) ξ * affineGauss (transverseSlope v) ξ +
       affineGauss (transverseSlope u) (-ξ) * affineGauss (transverseSlope v) (-ξ)) / 2) := by
  have h (x y : Fin 2 → ℝ) :
      (affineGauss x ξ * affineGauss y ξ + affineGauss x (-ξ) * affineGauss y (-ξ)) / 2 =
        affineMass x y := by
    simpa only [affineGauss, affineMass, neg_mul, ← sub_eq_add_neg] using
      gauss_affine_product (x 0) (x 1) (y 0) (y 1) ξ hξ
  rw [h, h, fittedCell]

/-- The discrete horizontal and transverse energy contributions are nonnegative. -/
theorem affineMass_nonneg (u : Fin 2 → ℝ) : 0 ≤ affineMass u u := by
  unfold affineMass
  nlinarith only [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 0 + u 1)]

/-- The fitted square's lateral coefficient controls both comparison energies. -/
theorem fittedCell_energy_bounds (a : ℝ) (ha₁ : 1 / 2 ≤ a) (ha₂ : a ≤ 3)
    (v : Fin 2 × Fin 2 → ℝ) :
    fittedCell 1 v v / 2 ≤ fittedCell a v v ∧ fittedCell a v v ≤ 3 * fittedCell 1 v v := by
  have hxd := affineMass_nonneg (horizontalSlope v)
  have hyd := affineMass_nonneg (transverseSlope v)
  have hlo := mul_le_mul_of_nonneg_right ha₁ hyd
  have hhi := mul_le_mul_of_nonneg_right ha₂ hyd
  simp only [fittedCell, one_mul]
  constructor <;> linarith

/-- The nodal restriction used by a fitted cell, including its global boundary vertices. -/
@[expose] def cellNodes {M : ℕ} (v : Fin (M+1) × Fin (M+1) → ℝ)
    (cell : Fin M × Fin M) (corner : Fin 2 × Fin 2) : ℝ :=
  v (⟨cell.1.val + corner.1.val, by omega⟩, ⟨cell.2.val + corner.2.val, by omega⟩)

/-- Each refined cell is addressed by the single original material block that contains it. -/
@[expose] def materialAddress (N r : ℕ) (hr : 0 < r) (cell : Fin (N*r)) : Fin N :=
  ⟨cell.val / r, (Nat.div_lt_iff_lt_mul hr).2 cell.isLt⟩

/-- Refined subcells in the same original material block have the same read address. -/
theorem materialAddress_block (N r : ℕ) (hr : 0 < r)
    (block : Fin N) (subcell : Fin r) :
    materialAddress N r hr ⟨block.val * r + subcell.val, by
      have : (block.val + 1) * r ≤ N*r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega⟩ = block := by
  apply Fin.ext
  change (block.val * r + subcell.val) / r = block.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt subcell.isLt, zero_add]

/-- Assemble the fitted grid before eliminating homogeneous Dirichlet boundary nodes. -/
@[expose] noncomputable def fittedForm {M : ℕ} (a : Fin M × Fin M → ℝ)
    (u v : Fin (M+1) × Fin (M+1) → ℝ) : ℝ :=
  ∑ cell, fittedCell (a cell) (cellNodes u cell) (cellNodes v cell)

/-- The assembled adjoint is the same form on the actual fitted nodal grid. -/
theorem fittedForm_symmetric {M : ℕ} (a : Fin M × Fin M → ℝ)
    (u v : Fin (M+1) × Fin (M+1) → ℝ) :
    fittedForm a u v = fittedForm a v u := by
  apply Finset.sum_congr rfl
  intro c _
  simp only [fittedCell, affineMass]
  ring

/-- The same fitted form controls the reference energy independently of mesh refinement. -/
theorem fittedForm_energy_bounds {M : ℕ} (a : Fin M × Fin M → ℝ)
    (hlo : ∀ c, 1/2 ≤ a c) (hhi : ∀ c, a c ≤ 3)
    (v : Fin (M+1) × Fin (M+1) → ℝ) :
    fittedForm (fun _ => 1) v v / 2 ≤ fittedForm a v v ∧
      fittedForm a v v ≤ 3 * fittedForm (fun _ => 1) v v := by
  unfold fittedForm
  rw [Finset.sum_div, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun c _ => (fittedCell_energy_bounds _ (hlo c) (hhi c) _).1
  · exact Finset.sum_le_sum fun c _ => (fittedCell_energy_bounds _ (hlo c) (hhi c) _).2

/-- The coefficient on a fitted cell uses the one original x block, with
the fixed transverse jump on the lower half of the physical domain. -/
@[expose] noncomputable def fittedBaseCoefficient (N r : ℕ) (hr : 0 < r)
    (a b : Fin N → ℝ) (cell : Fin (N*r) × Fin (N*r)) : ℝ :=
  (a (materialAddress N r hr cell.1) +
    (if 2*cell.2.val < N*r then ((2 : ℝ)^26)⁻¹ * b (materialAddress N r hr cell.1) else 0)) /
      Real.pi^2

/-- The common fitted reference coefficient bounds the actual two-dimensional
form after quantization on the original block representation. -/
theorem fitted_raw_reference (N r : ℕ) (hr : 0 < r) (a b : Fin N → ℝ)
    (aLo : ∀ i, 1 ≤ a i) (aHi : ∀ i, a i ≤ 2) (bBd : ∀ i, |b i| ≤ 1)
    (v : Fin (N*r+1) × Fin (N*r+1) → ℝ) :
    fittedForm (fun _ => 2 / Real.pi^2) v v / 3 ≤ fittedForm (fittedBaseCoefficient N r hr a b) v v ∧
      fittedForm (fittedBaseCoefficient N r hr a b) v v ≤
        2 * fittedForm (fun _ => 2 / Real.pi^2) v v := by
  let ref : ℝ := 2/Real.pi^2
  have pi2 : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have hCoef (c : Fin (N*r) × Fin (N*r)) :
      ref/3 ≤ fittedBaseCoefficient N r hr a b c ∧
        fittedBaseCoefficient N r hr a b c ≤ 2*ref := by
    let i := materialAddress N r hr c.1
    let perturb : ℝ := if 2*c.2.val < N*r then ((2 : ℝ)^26)⁻¹ * b i else 0
    have A := aLo i
    have B := aHi i
    have per : -(1/8 : ℝ) ≤ perturb ∧ perturb ≤ 1/8 := by
      dsimp [perturb]
      split
      · have hb := abs_le.mp (bBd i)
        norm_num at *
        exact ⟨by linarith, by linarith⟩
      · norm_num
    change (2/Real.pi^2)/3 ≤ (a i+perturb)/Real.pi^2 ∧
      (a i+perturb)/Real.pi^2 ≤ 2*(2/Real.pi^2)
    rw [show (2/Real.pi^2)/3 = (2/3)/Real.pi^2 by ring,
      show 2*(2/Real.pi^2) = 4/Real.pi^2 by ring]
    exact ⟨div_le_div_of_nonneg_right (by linarith [per.1]) pi2.le,
      div_le_div_of_nonneg_right (by linarith [per.2]) pi2.le⟩
  unfold fittedForm
  rw [Finset.sum_div, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro c _
  · have xd := affineMass_nonneg (horizontalSlope (cellNodes v c))
    have yd := affineMass_nonneg (transverseSlope (cellNodes v c))
    have bound := mul_le_mul_of_nonneg_right (hCoef c).1 yd
    change fittedCell ref (cellNodes v c) (cellNodes v c)/3 ≤ _
    unfold fittedCell
    linarith
  · have xd := affineMass_nonneg (horizontalSlope (cellNodes v c))
    have yd := affineMass_nonneg (transverseSlope (cellNodes v c))
    have bound := mul_le_mul_of_nonneg_right (hCoef c).2 yd
    change _ ≤ 2 * fittedCell ref (cellNodes v c) (cellNodes v c)
    unfold fittedCell
    linarith

/-- On a horizontal cell edge, the slope of the nodal interpolant is the
mean slope of a quadratic profile; the exact mean square of its derivative
error is bounded by the square of the width times its curvature squared. -/
theorem quadratic_edge_interpolation (Δ a b c : ℝ) (hΔ : 0 < Δ) :
    let q := fun x : ℝ => a + b*x + c*x^2/2
    let slope := (q Δ - q 0) / Δ
    let left := b - slope
    let right := b + c*Δ - slope
    affineMass (fun i => if i = 0 then left else right)
      (fun i => if i = 0 then left else right) = Δ^2 * c^2 / 12 := by
  have he : (a + b*Δ + c*Δ^2/2 - (a + b*0 + c*0^2/2)) / Δ = b+c*Δ/2 := by
    field_simp [hΔ.ne']
    ring
  dsimp only
  rw [he, affineMass]
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, h, ite_false]
  ring

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
