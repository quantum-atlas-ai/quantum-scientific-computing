module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Weak-patch energies, relative readout, and finite inverse tails

-/

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

@[expose] public section

/-- The four crossing edges split into a longitudinal square and two transverse squares. -/
theorem bridge_energy (a d u v : ℝ) :
    a * ((d + v - u)^2 + (d - v - u)^2 + (d + v + u)^2 + (d - v + u)^2) =
      4*a*d^2 + 4*a*(u^2 + v^2) := by ring

/-- The explicit three zero-sum modes diagonalize the weak patch Rayleigh form. -/
theorem weak_patch_energy (a r₀ r₁ x y z : ℝ) :
    let u₀ := x/2+y/Real.sqrt 2
    let u₁ := x/2-y/Real.sqrt 2
    let v₀ := -x/2+z/Real.sqrt 2
    let v₁ := -x/2-z/Real.sqrt 2
    a*((v₀-u₀)^2+(v₁-u₀)^2+(v₀-u₁)^2+(v₁-u₁)^2) +
        r₀*(u₁-u₀)^2 + r₁*(v₁-v₀)^2 =
      4*a*x^2 + (2*a+2*r₀)*y^2 + (2*a+2*r₁)*z^2 := by
  dsimp only
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq (t : ℝ) : (t / Real.sqrt 2)^2 = t^2 / 2 := by rw [div_pow, hs]
  calc
    _ = a*((-x+z/Real.sqrt 2-y/Real.sqrt 2)^2+
           (-x-z/Real.sqrt 2-y/Real.sqrt 2)^2+
           (-x+z/Real.sqrt 2+y/Real.sqrt 2)^2+
           (-x-z/Real.sqrt 2+y/Real.sqrt 2)^2) +
          4*r₀*(y/Real.sqrt 2)^2 + 4*r₁*(z/Real.sqrt 2)^2 := by ring
    _ = _ := by
      rw [bridge_energy]
      simp only [hsq, neg_sq]
      ring

/-- The ordered positive values share a relative readout precisely at this ratio. -/
theorem relative_intervals_intersect (x y ε : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hε : 0 ≤ ε) (hε1 : ε < 1) :
    (∃ z, |z - x| ≤ ε*x ∧ |z - y| ≤ ε*y) ↔
      y / x ≤ (1+ε)/(1-ε) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have he : 0 < 1 - ε := sub_pos.mpr hε1
  have hmul : y / x ≤ (1+ε)/(1-ε) ↔ y*(1-ε) ≤ x*(1+ε) := by
    rw [le_div_iff₀ he, div_mul_eq_mul_div₀, div_le_iff₀ hx, mul_comm (1+ε) x]
  rw [hmul]
  constructor
  · rintro ⟨z, hxz, hyz⟩
    have hu := (abs_le.mp hxz).2
    have hl := (abs_le.mp hyz).1
    linarith
  · intro h
    have hlow := mul_le_mul_of_nonneg_right hxy he.le
    have hxε := mul_nonneg hε hx.le
    have hyε := mul_nonneg hε hy.le
    refine ⟨y * (1-ε), abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    all_goals linarith

/-- Pairing even and odd powers gives the positive-probability inverse estimator. -/
theorem paired_inverse_identity (k : ℝ) (d : ℕ) :
    (1-k) * ((1+k) * ∑ r ∈ Finset.range d, k^(2*r)) = 1-k^(2*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add, ih]
    rw [show 2 * (d+1) = 2*d+2 by exact Nat.mul_succ 2 d, pow_add]
    ring

/-- A scalar finite spectral decomposition gives both one-sided low-tail bounds. -/
theorem inverse_tail_bounds {ι : Type} [Fintype ι] (eigenvalue p : ι → ℝ) (τ : ℝ)
    (heigenvalue : ∀ i, 0 < eigenvalue i ∧ eigenvalue i ≤ 1) (hp : ∀ i, 0 ≤ p i)
    (hτ : 0 < τ) (hτ1 : τ < 1) :
    let ref := ∑ i, p i
    let full := ∑ i, p i / eigenvalue i
    let low := ∑ i, if eigenvalue i < τ then p i / eigenvalue i else 0
    max 0 (full - ref / τ) ≤ low ∧ low ≤ (full-ref)/(1-τ) := by
  dsimp only
  have hpos : 0 ≤ ∑ i, if eigenvalue i < τ then p i / eigenvalue i else 0 :=
    Finset.sum_nonneg fun i _ => by
      split_ifs
      · exact div_nonneg (hp i) (heigenvalue i).1.le
      · exact le_rfl
  have hhi : (∑ i, p i / eigenvalue i) ≤
      (∑ i, if eigenvalue i < τ then p i / eigenvalue i else 0) + (∑ i, p i) / τ := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · linarith [div_nonneg (hp i) hτ.le]
    · simpa using div_le_div_of_nonneg_left (hp i) hτ (le_of_not_gt hi)
  have hlo : (∑ i, (if eigenvalue i < τ then p i / eigenvalue i else 0) * (1-τ)) ≤
      ∑ i, (p i / eigenvalue i - p i) := by
    apply Finset.sum_le_sum
    intro i _
    have hli := (heigenvalue i).1
    rw [le_sub_iff_add_le, le_div_iff₀ hli]
    split_ifs with hi
    · have heq : ((p i / eigenvalue i) * (1-τ) + p i) * eigenvalue i =
          p i + p i * (eigenvalue i - τ) := by
        field_simp [ne_of_gt hli]
        ring
      rw [heq]
      linarith [mul_nonpos_of_nonneg_of_nonpos (hp i) (sub_nonpos.mpr hi.le)]
    · simpa using mul_le_of_le_one_right (hp i) (heigenvalue i).2
  rw [← Finset.sum_mul, Finset.sum_sub_distrib] at hlo
  exact ⟨max_le hpos (by linarith), (le_div_iff₀ (sub_pos.mpr hτ1)).2 hlo⟩

end
end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
