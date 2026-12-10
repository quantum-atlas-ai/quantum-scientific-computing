module

public import QuantumScientificComputing.WetDryQuantumInverseScale.FiniteResponse
public import QuantumScientificComputing.WetDryQuantumInverseScale.SharpSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Strict cubic barrier: mirror-odd center column, rank-one gap, contact order, `n / 4` and search reduction
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CubicBarrier

noncomputable section

open scoped BigOperators

/-- A star potential that is odd under the vertical mirror through the center column. -/
def MirrorOdd (l c r u d : ℝ) : Prop := l = -r ∧ c = -c ∧ u = -u ∧ d = -d

/-- Mirror antisymmetry forces the whole center column potential to vanish. -/
theorem center_column_zero {l c r u d : ℝ} (h : MirrorOdd l c r u d) : c = 0 ∧ u = 0 ∧ d = 0 := by
  obtain ⟨_, hc, hu, hd⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- On mirror-odd potentials the cubic star energy is the weight `1/16` direct bridge. -/
theorem star_energy_of_mirror_odd (scale l l' c c' u u' d d' r r' : ℝ)
    (h : MirrorOdd l c r u d) (h' : MirrorOdd l' c' r' u' d') :
    starEnergy scale l c r u d l' c' r' u' d' =
      (1 / 16 : ℝ) * (scale * (l - r)) * (scale * (l' - r')) := by
  have hl := h.1
  have hl' := h'.1
  have hcz := center_column_zero h
  have hcz' := center_column_zero h'
  have hr : r = -l := by linarith
  have hr' : r' = -l' := by linarith
  rw [hcz.1, hcz.2.1, hcz.2.2, hcz'.1, hcz'.2.1, hcz'.2.2, hr, hr']
  exact cubic_star_on_odd scale l l'

/-- The rank-one gap of the cubic star with bridge weight `a / 16` and load `f / 4`. -/
theorem cubic_rank_one_gap {V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b g : V →ₗ[ℝ] ℝ) (u z v : V) (τ f a : ℝ)
    (hτ : 0 ≤ τ) (hpos : ∀ x : V, x ≠ 0 → 0 < E x x)
    (hsymm : ∀ x y : V, E x y = E y x)
    (hu : ∀ w : V, E u w = b w) (hz : ∀ w : V, E z w = g w)
    (hv : ∀ w : V, E v w + τ * g v * g w = b w)
    (hzg : g z = a / 16) (hug : g u = f / 4) :
    b u - b v = τ * f ^ 2 / (16 + τ * a) := by
  have h := rank_one_response E b g u z v τ hτ hpos hsymm hu hz hv
  rw [hzg, hug] at h
  have hgz : 0 ≤ g z := by
    rw [← hz z]
    by_cases hx : z = 0
    · simp [hx]
    · exact (hpos z hx).le
  have ha : 0 ≤ a := by rw [hzg] at hgz; linarith
  have hna : 0 ≤ τ * a := mul_nonneg hτ ha
  have hden : (0 : ℝ) < 16 + τ * a := by linarith
  have hd1 : (0 : ℝ) < 1 + τ * (a / 16) := by
    have : 0 ≤ τ * (a / 16) := mul_nonneg hτ (div_nonneg ha (by norm_num))
    linarith
  rw [h]
  field_simp [hd1.ne', hden.ne']
  ring

/-- Two-sided contact order: with contact resistance `H = 16 / a` the gap is `f² / a · τ / (τ + H)`. -/
theorem gap_contact_order (τ f a : ℝ) (hτ : 0 ≤ τ) (ha : 0 < a) :
    τ * f ^ 2 / (16 + τ * a) = (f ^ 2 / a) * (τ / (τ + 16 / a)) := by
  have hna : 0 ≤ τ * a := mul_nonneg hτ ha.le
  have hden : (0 : ℝ) < 16 + τ * a := by linarith
  have hH : (0 : ℝ) < 16 / a := div_pos (by norm_num) ha
  have hsum : (0 : ℝ) < τ + 16 / a := by linarith
  field_simp [ha.ne', hsum.ne', hden.ne']
  ring

/-- The contact order of the cubic gap with constants `f² / a` on both sides. -/
theorem cubic_gap_contact_order {V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b g : V →ₗ[ℝ] ℝ) (u z v : V) (τ f a : ℝ)
    (hτ : 0 ≤ τ) (hpos : ∀ x : V, x ≠ 0 → 0 < E x x)
    (hsymm : ∀ x y : V, E x y = E y x)
    (hu : ∀ w : V, E u w = b w) (hz : ∀ w : V, E z w = g w)
    (hv : ∀ w : V, E v w + τ * g v * g w = b w)
    (hzg : g z = a / 16) (hug : g u = f / 4) (ha : 0 < a) :
    (f ^ 2 / a) * (τ / (τ + 16 / a)) ≤ b u - b v ∧
      b u - b v ≤ (f ^ 2 / a) * (τ / (τ + 16 / a)) := by
  rw [cubic_rank_one_gap E b g u z v τ f a hτ hpos hsymm hu hz hv hzg hug,
    gap_contact_order τ f a hτ ha]
  exact ⟨le_rfl, le_rfl⟩

/-- A single longitudinal edge query may cover two rows, so the sharp classical bound is `n / 4`. -/
theorem cubic_classical_queries {ι σ : Type} (V : Type) [DecidableEq V] [Fintype V] [Fintype σ]
    (targets : ι → Finset V) (trees : σ → QueryTree ι) (weight : σ → ℝ) (q : ℕ)
    (hc : ∀ a, (targets a).card ≤ 2) (hd : ∀ s, (trees s).depth ≤ q)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (hempty : QueryTree.acceptance targets trees weight none ≤ 1 / 3)
    (hmark : ∀ m, 2 / 3 ≤ QueryTree.acceptance targets trees weight (some m)) :
    Fintype.card V / 4 ≤ q := by
  have h := QueryTree.sharp_randomized_lower_bound targets trees weight 2 q hc hd hw hsum hempty hmark
  omega

/-- A binary single-address oracle exposes one mark per query, so the bound is `n / 2`. -/
theorem binary_classical_queries {ι σ : Type} (V : Type) [DecidableEq V] [Fintype V] [Fintype σ]
    (targets : ι → Finset V) (trees : σ → QueryTree ι) (weight : σ → ℝ) (q : ℕ)
    (hc : ∀ a, (targets a).card ≤ 1) (hd : ∀ s, (trees s).depth ≤ q)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (hempty : QueryTree.acceptance targets trees weight none ≤ 1 / 3)
    (hmark : ∀ m, 2 / 3 ≤ QueryTree.acceptance targets trees weight (some m)) :
    Fintype.card V / 2 ≤ q := by
  have h := QueryTree.sharp_randomized_lower_bound targets trees weight 1 q hc hd hw hsum hempty hmark
  omega

/-- The cubic `n / 4` bound is strictly weaker than the binary `n / 2` bound on large grids. -/
theorem cubic_vs_binary (n q : ℕ) (hn : 4 ≤ n) (hb : n / 2 ≤ q) : n / 4 ≤ q := by
  omega

/-- End-to-end search reduction: if `2δ < ΔJ = τ f² / (16 + τ a)` the midpoint test separates both readouts. -/
theorem search_reduction {V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b g : V →ₗ[ℝ] ℝ) (u z v : V) (τ f a δ o₀ o₁ j₁ : ℝ)
    (hτ : 0 ≤ τ) (hpos : ∀ x : V, x ≠ 0 → 0 < E x x)
    (hsymm : ∀ x y : V, E x y = E y x)
    (hu : ∀ w : V, E u w = b w) (hz : ∀ w : V, E z w = g w)
    (hv : ∀ w : V, E v w + τ * g v * g w = b w)
    (hzg : g z = a / 16) (hug : g u = f / 4) (hj₁ : b v = j₁)
    (hδ : 2 * δ < τ * f ^ 2 / (16 + τ * a))
    (h₀ : |o₀ - b u| ≤ δ) (h₁ : |o₁ - j₁| ≤ δ) :
    ¬ o₀ < (b u + j₁) / 2 ∧ o₁ < (b u + j₁) / 2 := by
  have hgap := cubic_rank_one_gap E b g u z v τ f a hτ hpos hsymm hu hz hv hzg hug
  rw [hj₁] at hgap
  have hmid : 2 * δ < b u - j₁ := by rw [hgap]; exact hδ
  exact ⟨(midpoint_decision hmid).1 h₀, (midpoint_decision hmid).2 h₁⟩

/-- The contact order converts a `2δ < (f²/a) · τ/(τ+H)` window into a valid search reduction. -/
theorem search_reduction_of_contact_order {V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b g : V →ₗ[ℝ] ℝ) (u z v : V) (τ f a δ o₀ o₁ j₁ : ℝ)
    (hτ : 0 ≤ τ) (hpos : ∀ x : V, x ≠ 0 → 0 < E x x)
    (hsymm : ∀ x y : V, E x y = E y x)
    (hu : ∀ w : V, E u w = b w) (hz : ∀ w : V, E z w = g w)
    (hv : ∀ w : V, E v w + τ * g v * g w = b w)
    (hzg : g z = a / 16) (hug : g u = f / 4) (ha : 0 < a) (hj₁ : b v = j₁)
    (hδ : 2 * δ < (f ^ 2 / a) * (τ / (τ + 16 / a)))
    (h₀ : |o₀ - b u| ≤ δ) (h₁ : |o₁ - j₁| ≤ δ) :
    ¬ o₀ < (b u + j₁) / 2 ∧ o₁ < (b u + j₁) / 2 := by
  refine search_reduction E b g u z v τ f a δ o₀ o₁ j₁ hτ hpos hsymm hu hz hv hzg hug hj₁ ?_ h₀ h₁
  rw [gap_contact_order τ f a hτ ha]
  exact hδ

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CubicBarrier
