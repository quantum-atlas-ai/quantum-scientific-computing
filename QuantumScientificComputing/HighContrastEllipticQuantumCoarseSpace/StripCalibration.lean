module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripReadout
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Calibrated transport in the symmetric crossing strip

-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- The resistance of the two parallel end contacts at each end plus the
four parallel crossing edges in each of the symmetric interior sections. -/
@[expose] noncomputable def stripResistance (m : ℕ) (hidden : Fin m → Bool) : ℝ :=
  1 + ∑ i, 1 / (4 * if hidden i then (3 / 4 : ℝ) else 1)

/-- The rail-averaged resistance depends linearly on the number of reduced sections. -/
theorem stripResistance_count (m : ℕ) (hidden : Fin m → Bool) :
    stripResistance m hidden =
      1 + (m : ℝ) / 4 + ((Finset.univ.filter fun i => hidden i = true).card : ℝ) / 12 := by
  classical
  have h (i : Fin m) :
      (1 : ℝ) / (4 * if hidden i then 3 / 4 else 1) =
        1 / 4 + if hidden i = true then 1 / 12 else 0 := by
    cases hi : hidden i <;> norm_num [hi]
  simp only [stripResistance, h, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul, div_eq_mul_inv, add_assoc]

/-- The transport coefficient of any positively weighted series chain is
the reciprocal of the sum of its resistances. The minimum is attained by
potential drops proportional to the individual resistances. -/
theorem series_transport {ι : Type} [Fintype ι] [Nonempty ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    let S := ∑ i, r i
    let d := fun i => r i / S
    (∑ i, d i) = 1 ∧ (∑ i, (d i)^2 / r i) = 1 / S ∧
      ∀ x : ι → ℝ, (∑ i, x i) = 1 → 1 / S ≤ ∑ i, (x i)^2 / r i := by
  dsimp only
  let S := ∑ i, r i
  have hS : 0 < S := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  change (∑ i, r i / S) = 1 ∧
    (∑ i, (r i / S)^2 / r i) = 1 / S ∧ _
  refine ⟨by rw [← Finset.sum_div]; exact div_self hS.ne', ?_, ?_⟩
  · have he (i : ι) : (r i / S)^2 / r i = r i / S^2 := by
      field_simp [(hr i).ne', hS.ne']
    simp only [he, ← Finset.sum_div]
    change S / S^2 = 1 / S
    field_simp
  · intro x hx
    have identity (i : ι) :
        (x i - r i / S)^2 / r i = (x i)^2 / r i - 2 / S * x i + r i / S^2 := by
      field_simp [(hr i).ne', hS.ne']
      ring
    have hnonneg : 0 ≤ ∑ i, (x i - r i / S)^2 / r i :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hr i).le
    simp only [identity, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hx, mul_one, ← Finset.sum_div] at hnonneg
    change 0 ≤ (∑ i, (x i)^2 / r i) - 2 / S + S / S^2 at hnonneg
    have h' : S / S^2 = 1 / S := by field_simp
    rw [h'] at hnonneg
    change 1 / S ≤ ∑ i, (x i)^2 / r i
    simp only [div_eq_mul_inv] at hnonneg ⊢
    linarith

/-- A weight gap of at least twelve times the target relative accuracy times
the strip length gives disjoint resistance and conductance intervals. -/
theorem strip_calibration_separates (m H D : ℕ) (hm : 8 ≤ m) (hH : 4 * H ≤ m)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1 / 100) (gap : 12 * m * ε ≤ D) :
    let I₀ : ℝ := 1 + (m : ℝ) / 4 + (H : ℝ) / 12
    let I₁ : ℝ := 1 + (m : ℝ) / 4 + ((H : ℝ) + D) / 12
    (1 + ε) * I₀ < (1 - ε) * I₁ ∧
      (1 + ε) * (1 / I₁) < (1 - ε) * (1 / I₀) := by
  dsimp only
  let I₀ : ℝ := 1 + (m : ℝ) / 4 + (H : ℝ) / 12
  let I₁ : ℝ := 1 + (m : ℝ) / 4 + ((H : ℝ) + D) / 12
  change (1 + ε) * I₀ < (1 - ε) * I₁ ∧ (1 + ε) * (1 / I₁) < (1 - ε) * (1 / I₀)
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hH' : (4 : ℝ) * H ≤ m := by exact_mod_cast hH
  have hp₀ : 0 < I₀ := by dsimp [I₀]; positivity
  have hp₁ : 0 < I₁ := by dsimp [I₁]; positivity
  have hBound : I₀ ≤ 19 * (m : ℝ) / 48 := by dsimp [I₀]; linarith
  have hGap : (m : ℝ) * ε ≤ I₁ - I₀ := by dsimp [I₀, I₁]; linarith
  have hsep : (1 + ε) * I₀ < (1 - ε) * I₁ := by
    have hscale := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 1 - ε by linarith)
    have hfactor : 2 * I₀ < (1 - ε) * (m : ℝ) := by
      nlinarith [mul_nonneg (show 0 ≤ 1/100 - ε by linarith) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hscaled := mul_lt_mul_of_pos_right hfactor hε
    nlinarith
  refine ⟨hsep, ?_⟩
  rw [mul_one_div, mul_one_div, div_lt_div_iff₀ hp₁ hp₀]
  exact hsep

/-- Either relative port readout solves the same promised two-weight comparison
by an input-independent threshold. The comparison uses no additional edge data. -/
theorem strip_port_thresholds (m H D : ℕ) (hm : 8 ≤ m) (hH : 4 * H ≤ m)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1 / 100) (gap : 12 * m * ε ≤ D) :
    ∃ thresholdI thresholdG : ℝ, ∀ (hidden : Fin m → Bool) (high : Bool) (readI readG : ℝ),
      (Finset.univ.filter fun i => hidden i = true).card = H + (if high then D else 0) →
      |readI - stripResistance m hidden| ≤ ε * stripResistance m hidden →
      |readG - 1 / stripResistance m hidden| ≤ ε * (1 / stripResistance m hidden) →
      (thresholdI < readI ↔ high = true) ∧ (readG < thresholdG ↔ high = true) := by
  let I₀ : ℝ := 1 + (m : ℝ) / 4 + (H : ℝ) / 12
  let I₁ : ℝ := 1 + (m : ℝ) / 4 + ((H : ℝ) + D) / 12
  obtain ⟨sepI, sepG⟩ := strip_calibration_separates m H D hm hH ε hε hεmax gap
  change (1 + ε) * I₀ < (1 - ε) * I₁ at sepI
  change (1 + ε) * (1 / I₁) < (1 - ε) * (1 / I₀) at sepG
  let thresholdI := ((1 + ε) * I₀ + (1 - ε) * I₁) / 2
  let thresholdG := ((1 + ε) * (1 / I₁) + (1 - ε) * (1 / I₀)) / 2
  refine ⟨thresholdI, thresholdG, ?_⟩
  intro hidden high readI readG hcount okI okG
  rw [stripResistance_count, hcount] at okI okG
  cases high
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at okI okG
    change |readI - I₀| ≤ ε * I₀ at okI
    change |readG - 1 / I₀| ≤ ε * (1 / I₀) at okG
    have readingI := (abs_le.mp okI).2
    have readingG := (abs_le.mp okG).1
    have hI : ¬ thresholdI < readI := by dsimp [thresholdI]; linarith
    have hG : ¬ readG < thresholdG := by dsimp [thresholdG]; linarith
    simp [hI, hG]
  · simp only [ite_true, Nat.cast_add] at okI okG
    change |readI - I₁| ≤ ε * I₁ at okI
    change |readG - 1 / I₁| ≤ ε * (1 / I₁) at okG
    have readingI := (abs_le.mp okI).1
    have readingG := (abs_le.mp okG).2
    have hI : thresholdI < readI := by dsimp [thresholdI]; linarith
    have hG : readG < thresholdG := by dsimp [thresholdG]; linarith
    simp [hI, hG]

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
