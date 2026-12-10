module

import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.ScreenSchur
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripCalibration
import Mathlib.Tactic.NormNum

/-! # Public consumers for the thin screen and the calibrated strip -/

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
open scoped BigOperators

/-- The full current minimizes screen energy after the reduced solve for either impedance. -/
theorem screenSchurContract {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : ι → ι → ℝ) (R : ℝ) (hR : 1 < R)
    (symmetric : ∀ i j, H i j = H j i) (positive : ∀ x, 0 ≤ screenForm H x x)
    (rows : ∀ i, (∑ j, H i j) = 0)
    (openRow : ι → Prop) [DecidablePred openRow]
    (z y : ι → ℝ) (support : ∀ i, ¬ openRow i → z i = 0)
    (response : ∀ i, R * y i + screenAction H y i = z i)
    (reduced : ∀ i, openRow i → R / (R - 1) * z i + R * (z i - R * y i) = 1) :
    let r : ι → ℝ := fun i => if openRow i then 1 else R
    let K := screenImpedance H r
    let c := (Fintype.card ι : ℝ) / R + ∑ i, z i
    0 < c ∧ ∃ f : ι → ℝ, (∑ i, f i) = 1 ∧
      4 + screenForm K f f = 4 + 1 / c ∧
      ∀ g : ι → ℝ, (∑ i, g i) = 1 → 4 + 1 / c ≤ 4 + screenForm K g g :=
  thin_screen_schur H R hR symmetric positive rows openRow z y support response reduced

/-- A width-four aperture starting at row two admits a unit current with
no closed-row leakage and exact screen energy one half. -/
theorem offsetApertureContract :
    ∃ f : ℕ → ℝ, (∀ i, i ∉ Finset.Ico 2 6 → f i = 0) ∧
      (∑ i ∈ Finset.Ico 2 6, f i) = 1 ∧ (∑ i ∈ Finset.Ico 2 6, (f i)^2) = 1 / 2 := by
  obtain ⟨_, f, _, outside, mass, energy⟩ := aligned_half_aperture_flow 2 2 (by decide)
  exact ⟨f, outside, mass, energy⟩

/-- The measured resistance calibrates a hidden Boolean weight. -/
theorem stripWeightContract (m : ℕ) (hidden : Fin m → Bool) :
    (1 + ∑ i, (1 : ℝ) / (4 * if hidden i then 3 / 4 else 1)) =
      1 + (m : ℝ) / 4 + ((Finset.univ.filter fun i => hidden i = true).card : ℝ) / 12 :=
  stripResistance_count m hidden

/-- A weight step of one at the smallest calibrated length separates both ports. -/
theorem stripPortsContract :
    (1 + 1 / 100 : ℝ) * (1 + 8 / 4 + 2 / 12) <
      (1 - 1 / 100) * (1 + 8 / 4 + 3 / 12) ∧
    (1 + 1 / 100 : ℝ) / (1 + 8 / 4 + 3 / 12) <
      (1 - 1 / 100) / (1 + 8 / 4 + 2 / 12) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num,
    ← div_eq_mul_one_div] using
    strip_calibration_separates 8 2 1 (by decide) (by decide) (1 / 100)
      (by norm_num) le_rfl (by norm_num)

#print axioms screenSchurContract
#print axioms offsetApertureContract
#print axioms stripWeightContract
#print axioms stripPortsContract
#print axioms series_transport
#print axioms strip_port_thresholds
