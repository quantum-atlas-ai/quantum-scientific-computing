module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Screen impedance minimization and open-row reconstruction

-/

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

@[expose] public section

variable {ι : Type} [Fintype ι]

/-- The symmetric bilinear form associated with a full screen impedance matrix. -/
noncomputable def screenForm (K : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * (∑ j, K i j * y j)

/-- A screen matrix applied to a current profile. -/
noncomputable def screenAction (K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, K i j * x j

/-- Symmetry makes the two current pairings identical. -/
theorem screenForm_comm (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i)
    (x y : ι → ℝ) : screenForm K x y = screenForm K y x := by
  unfold screenForm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK j i]
  ring

/-- The unit-current minimizer and its exact reciprocal-capacity value. -/
theorem screen_minimum (K : ι → ι → ℝ) (hK : ∀ i j, K i j = K j i)
    (hpos : ∀ x, 0 ≤ screenForm K x x) (u : ι → ℝ)
    (hu : ∀ i, screenAction K u i = 1) (hc : 0 < ∑ i, u i) :
    let c := ∑ i, u i
    let f := fun i => u i / c
    (∑ i, f i) = 1 ∧ screenForm K f f = 1/c ∧
      ∀ g : ι → ℝ, (∑ i, g i) = 1 → 1/c ≤ screenForm K g g := by
  dsimp only
  let c := ∑ i, u i
  have hc0 : c ≠ 0 := ne_of_gt hc
  let f := fun i => u i / c
  change (∑ i, f i) = 1 ∧ screenForm K f f = 1/c ∧
    ∀ g : ι → ℝ, (∑ i, g i) = 1 → 1/c ≤ screenForm K g g
  have hf : (∑ i, f i) = 1 := by
    dsimp only [f]
    rw [← Finset.sum_div]
    exact div_self hc0
  have ha (i : ι) : screenAction K f i = 1/c := by
    simp only [screenAction, f] at *
    simp only [← mul_div_assoc, ← Finset.sum_div, hu]
  have hp (g : ι → ℝ) (hg : (∑ i, g i) = 1) :
      screenForm K g f = 1/c := by
    change (∑ i, g i * screenAction K f i) = 1/c
    simp only [ha, ← Finset.sum_mul, hg, one_mul]
  refine ⟨hf, hp f hf, ?_⟩
  intro g hg
  have hdiff : screenForm K (fun i => g i - f i) (fun i => g i - f i) =
      screenForm K g g - screenForm K g f - screenForm K f g + screenForm K f f := by
    unfold screenForm
    simp only [mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  have hn := hpos (fun i => g i - f i)
  rw [hdiff, screenForm_comm K hK f g, hp g hg, hp f hf] at hn
  linarith

/-- An open-set perturbation can be reconstructed by the stabilized residual identity. -/
theorem stabilized_residual (R x y : ℝ) (hR : 1 < R)
    (hy : (R/(R-1))*x + R*(x-R*y) = 1) :
    R*x - (R-1)*(1/R+R*y) = 0 := by
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R-1 ≠ 0 := by linarith
  apply mul_right_cancel₀ hR0
  calc
    (R*x - (R-1)*(1/R+R*y)) * R =
        (R-1) * ((R/(R-1))*x + R*(x-R*y) - 1) := by
      field_simp [hR0, hR1]
      ring
    _ = 0 * R := by rw [hy]; ring

/-- The stable restriction reconstructs the full solution and its capacity. -/
theorem reconstruct_screen_solution
    (H : ι → ι → ℝ) (R : ℝ) (hR : 1 < R)
    (hrows : ∀ i, (∑ j, H i j) = 0)
    (hcols : ∀ j, (∑ i, H i j) = 0)
    (openRow : ι → Prop) [DecidablePred openRow]
    (z y : ι → ℝ)
    (hz : ∀ i, ¬ openRow i → z i = 0)
    (happly : ∀ i, R * y i + screenAction H y i = z i)
    (hsmall : ∀ i, openRow i →
      (R/(R-1))*z i + R*(z i-R*y i) = 1) :
    let u := fun i => 1/R + R*y i
    (∀ i, R * u i + screenAction H u i -
      (if openRow i then (R-1)*u i else 0) = 1) ∧
    (∑ i, u i) = (Fintype.card ι : ℝ)/R + ∑ i, z i := by
  dsimp only
  have hR0 : R ≠ 0 := by linarith
  have hySum : R * (∑ i, y i) = ∑ i, z i := by
    have hh : (∑ i, screenAction H y i) = 0 := by
      unfold screenAction
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcols, zero_mul, Finset.sum_const_zero]
    have hs : (∑ i, (R * y i + screenAction H y i)) = (∑ i, z i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact happly i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hh, add_zero] at hs
    exact hs
  constructor
  · intro i
    have hu : screenAction H (fun j => 1 / R + R * y j) i =
        R * screenAction H y i := by
      unfold screenAction
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrows, zero_mul, zero_add]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hu]
    have hbase : R * (1/R + R*y i) + R * screenAction H y i = 1 + R*z i := by
      calc
        _ = 1 + R * (R*y i + screenAction H y i) := by
          field_simp [hR0]
          ring
        _ = _ := by rw [happly]
    rw [hbase]
    by_cases hi : openRow i
    · rw [ite_eq_left hi]
      linarith [stabilized_residual R (z i) (y i) hR (hsmall i hi)]
    · simp [hi, hz i hi]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hySum]
    simp [div_eq_mul_inv, nsmul_eq_mul]

end
end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
