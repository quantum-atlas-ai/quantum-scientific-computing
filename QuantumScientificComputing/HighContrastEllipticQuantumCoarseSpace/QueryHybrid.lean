module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

/-!
# Query hybrids and disjoint-mask lower bounds

-/

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

@[expose] public section

/-- A full query prefix built from per-query transition maps. -/
def queryPrefix {X : Type} (step : ℕ → X → X) (initial : X) : ℕ → X
  | 0 => initial
  | n+1 => step n (queryPrefix step initial n)

/-- The baseline prefix controls the hybrid even for an out-of-promise baseline. -/
theorem baseline_hybrid {X : Type} [PseudoMetricSpace X]
    (step₀ step₁ : ℕ → X → X) (initial : X) (T : ℕ)
    (h : ∀ n x y, dist (step₁ n x) (step₁ n y) ≤ dist x y) :
    dist (queryPrefix step₁ initial T) (queryPrefix step₀ initial T) ≤
      ∑ n ∈ Finset.range T,
        dist (step₁ n (queryPrefix step₀ initial n))
          (step₀ n (queryPrefix step₀ initial n)) := by
  induction T with
  | zero => simp [queryPrefix]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [queryPrefix]
    exact (dist_triangle _ (step₁ n (queryPrefix step₀ initial n)) _).trans
      (add_le_add ((h n _ _).trans ih) le_rfl)

/-- Disjoint oracle supports bound total square-root query mass. -/
theorem disjoint_projection_sum (T M : ℕ) (p : Fin T → Fin M → ℝ)
    (hp : ∀ h j, 0 ≤ p h j) (hmass : ∀ h, ∑ j, p h j ≤ 1) :
    (∑ j, ∑ h, Real.sqrt (p h j)) ≤ (T : ℝ) * Real.sqrt M := by
  rw [Finset.sum_comm]
  have hh (h : Fin T) : (∑ j, Real.sqrt (p h j)) ≤ Real.sqrt M := by
    have hh' := Real.sum_sqrt_mul_sqrt_le (s := (Finset.univ : Finset (Fin M)))
      (f := fun _ => (1 : ℝ)) (g := p h) (fun _ => zero_le_one) (hp h)
    simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin] at hh'
    calc
      _ ≤ Real.sqrt M * Real.sqrt (∑ j, p h j) := hh'
      _ ≤ Real.sqrt M * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hmass h)
      _ = _ := mul_one _
  calc
    _ ≤ ∑ _ : Fin T, Real.sqrt M := Finset.sum_le_sum fun h _ => hh h
    _ = _ := by simp [nsmul_eq_mul]

/-- Two disjoint-mask classes sharing a baseline force the thin-screen query bound. -/
theorem two_class_query_lower_bound (M T : ℕ) (hM : 0 < M) (base : ℝ)
    (left right : Fin M → ℝ) (pLeft pRight : Fin T → Fin M → ℝ)
    (hpL : ∀ h j, 0 ≤ pLeft h j) (hpR : ∀ h j, 0 ≤ pRight h j)
    (hmL : ∀ h, ∑ j, pLeft h j ≤ 1) (hmR : ∀ h, ∑ j, pRight h j ≤ 1)
    (hdL : ∀ j, left j - base ≤ 2 * ∑ h, Real.sqrt (pLeft h j))
    (hdR : ∀ j, base - right j ≤ 2 * ∑ h, Real.sqrt (pRight h j))
    (hgap : ∀ j, (1/3 : ℝ) ≤ left j - right j) :
    Real.sqrt M / 12 ≤ (T : ℝ) := by
  have hlow : (M : ℝ) * (1/3 : ℝ) ≤ ∑ j, (left j - right j) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
      (fun j _ => hgap j)
  have hhigh : (∑ j, (left j - right j)) ≤
      2 * (∑ j, ∑ h, Real.sqrt (pLeft h j)) +
      2 * (∑ j, ∑ h, Real.sqrt (pRight h j)) := by
    calc
      _ ≤ ∑ j, (2 * (∑ h, Real.sqrt (pLeft h j)) +
                 2 * (∑ h, Real.sqrt (pRight h j))) := by
        apply Finset.sum_le_sum
        intro j _
        linarith [hdL j, hdR j]
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmain : (M : ℝ) / 3 ≤ 4 * ((T : ℝ) * Real.sqrt M) := by
    linarith [disjoint_projection_sum T M pLeft hpL hmL,
      disjoint_projection_sum T M pRight hpR hmR]
  have hmreal : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hs := Real.sq_sqrt hmreal.le
  have hsp := Real.sqrt_pos.2 hmreal
  have hscaled : (Real.sqrt M / 12) * Real.sqrt M ≤ (T : ℝ) * Real.sqrt M := by
    nlinarith
  exact (mul_le_mul_iff_of_pos_right hsp).mp hscaled

end
end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
