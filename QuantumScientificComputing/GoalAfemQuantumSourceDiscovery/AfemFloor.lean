module

public import Qatlib.Foundations.FiniteCertCore.ErrorBounds.FiniteErrorBounds

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The mass-conservation obstruction for RT0 product certificates

A finite sum of cell moment bounds controls the product of the total primal and
dual masses. The geometric RT0 moment inequalities enter as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.GoalAfemQuantumSourceDiscovery

/-- Local RT0 moment floors and conservation of cell masses force a global
lower bound on the product stopping radius of a projected RT0 certificate. -/
theorem mass_floor_for_product
    {ι : Type*} (cells : Finset ι)
    (massF massZ localF localZ : ι → ℝ) (ηF ηZ : ℝ)
    (hlocalF : ∀ i ∈ cells, (massF i)^2 ≤ 18 * localF i)
    (hlocalZ : ∀ i ∈ cells, (massZ i)^2 ≤ 18 * localZ i)
    (hF : ∑ i ∈ cells, localF i ≤ ηF^2)
    (hZ : ∑ i ∈ cells, localZ i ≤ ηZ^2)
    (hηF : 0 ≤ ηF) (hηZ : 0 ≤ ηZ)
    (hMassF : 0 ≤ ∑ i ∈ cells, massF i)
    (hMassZ : 0 ≤ ∑ i ∈ cells, massZ i) :
    (∑ i ∈ cells, massF i) * (∑ i ∈ cells, massZ i) ≤
      18 * (cells.card : ℝ) * (ηF * ηZ) := by
  have floor (mass localError : ι → ℝ) (η : ℝ)
      (hloc : ∀ i ∈ cells, (mass i)^2 ≤ 18 * localError i)
      (hglobal : ∑ i ∈ cells, localError i ≤ η^2) :
      (∑ i ∈ cells, mass i)^2 ≤ (18 * cells.card : ℝ) * η^2 := by
    have hcs : (∑ i ∈ cells, mass i)^2 ≤
        (cells.card : ℝ) * ∑ i ∈ cells, (mass i)^2 := by
      simpa [mul_comm] using
        Finset.sum_mul_sq_le_sq_mul_sq cells (fun _ ↦ (1 : ℝ)) mass
    have hsum := Finset.sum_le_sum hloc
    rw [← Finset.mul_sum] at hsum
    have hcard : 0 ≤ (cells.card : ℝ) := Nat.cast_nonneg _
    have hbound := mul_le_mul_of_nonneg_left (hsum.trans
      (mul_le_mul_of_nonneg_left hglobal (by norm_num : (0 : ℝ) ≤ 18))) hcard
    exact hcs.trans (by
      convert hbound using 1
      ring)
  have hfloorF := floor massF localF ηF hlocalF hF
  have hfloorZ := floor massZ localZ ηZ hlocalZ hZ
  have hprod := mul_le_mul hfloorF hfloorZ (sq_nonneg _)
    (mul_nonneg (by positivity) (sq_nonneg ηF))
  have hright : 0 ≤ 18 * (cells.card : ℝ) * (ηF * ηZ) := by positivity
  have hsquare :
      ((∑ i ∈ cells, massF i) * (∑ i ∈ cells, massZ i))^2 ≤
        (18 * (cells.card : ℝ) * (ηF * ηZ))^2 := by
    convert hprod using 1 <;> ring
  exact (sq_le_sq₀ (mul_nonneg hMassF hMassZ) hright).mp hsquare

/-- The AFEM address moments need accuracy proportional to the reciprocal of total source mass. -/
public theorem afem_local_dual {ι : Type*} (s : Finset ι) (mass avgZ enclosure : ι → ℝ)
    (e eArithmetic center eps : ℝ)
    (hMass : ∀ i ∈ s, 0 ≤ mass i)
    (hAvg : ∀ i ∈ s, |avgZ i - enclosure i| ≤ e)
    (hCenter : |(∑ i ∈ s, mass i * enclosure i) - center| ≤ eArithmetic)
    (hBudget : e * ∑ i ∈ s, mass i + eArithmetic ≤ eps) :
    |(∑ i ∈ s, mass i * avgZ i) - center| ≤ eps := calc
  |(∑ i ∈ s, mass i * avgZ i) - center| ≤
      |(∑ i ∈ s, mass i * avgZ i) - ∑ i ∈ s, mass i * enclosure i| +
      |(∑ i ∈ s, mass i * enclosure i) - center| := abs_sub_le _ _ _
  _ ≤ e * ∑ i ∈ s, mass i + eArithmetic :=
    add_le_add (Qatlib.Foundations.FiniteCertCore.ErrorBounds.weighted_interval s mass avgZ enclosure e hMass hAvg) hCenter
  _ ≤ eps := hBudget

end QuantumScientificComputing.GoalAfemQuantumSourceDiscovery
