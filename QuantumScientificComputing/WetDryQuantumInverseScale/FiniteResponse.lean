module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!

# Local cubic-star reduction and the scalar response of a rank-one update
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale

@[expose] public section

noncomputable section

/-- The exact edge mobility associated with the two endpoint heights. -/
def cubicMobility (h₁ h₂ : ℝ) : ℝ := ((h₁ + h₂) / 2) ^ 3

/-- The bilinear energy added by raising the center of a previously dry star. -/
def starEnergy (scale l c r u d l' c' r' u' d' : ℝ) : ℝ :=
  cubicMobility 0 1 * scale ^ 2 *
    ((l - c) * (l' - c') + (c - r) * (c' - r') +
      (c - u) * (c' - u') + (c - d) * (c' - d'))

/-- On two odd potentials, the cubic star is the direct bridge with weight one sixteenth. -/
theorem cubic_star_on_odd (scale l l' : ℝ) :
    starEnergy scale l 0 (-l) 0 0 l' 0 (-l') 0 0 =
      (1 / 16 : ℝ) * (scale * (l - (-l))) * (scale * (l' - (-l'))) := by
  unfold starEnergy cubicMobility
  ring

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The scalar response of a positive symmetric form under a positive rank one update. -/
theorem rank_one_response (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (b g : V →ₗ[ℝ] ℝ) (u z v : V) (τ : ℝ)
    (hτ : 0 ≤ τ) (hpos : ∀ x : V, x ≠ 0 → 0 < E x x)
    (hsymm : ∀ x y : V, E x y = E y x)
    (hu : ∀ w : V, E u w = b w) (hz : ∀ w : V, E z w = g w)
    (hv : ∀ w : V, E v w + τ * g v * g w = b w) :
    b u - b v = τ * (g u) ^ 2 / (1 + τ * g z) := by
  have hgz : 0 ≤ g z := by
    rw [← hz z]
    by_cases h : z = 0
    · simp [h]
    · exact (hpos z h).le
  have hden : 0 < 1 + τ * g z := by linarith [mul_nonneg hτ hgz]
  let t := τ * g u / (1 + τ * g z)
  have ht : t * (1 + τ * g z) = τ * g u :=
    div_mul_cancel₀ _ hden.ne'
  let candidate := u - t • z
  have hc (w : V) : E candidate w + τ * g candidate * g w = b w := by
    dsimp [candidate]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu, hz]
    linear_combination (-g w) * ht
  have hd (w : V) : E (v - candidate) w + τ * g (v - candidate) * g w = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    linear_combination hv w - hc w
  have heq : v = candidate := by
    by_contra hne
    have hstrict := hpos (v - candidate) (sub_ne_zero.mpr hne)
    have hnonneg : 0 ≤ τ * g (v - candidate) * g (v - candidate) := by
      rw [mul_assoc, ← sq]
      exact mul_nonneg hτ (sq_nonneg _)
    linarith [hd (v - candidate)]
  have hcross : b z = g u := by rw [← hu z, hsymm, hz]
  rw [heq]
  dsimp [candidate]
  simp only [map_sub, map_smul, smul_eq_mul, hcross]
  dsimp [t]
  ring

/-- The real midpoint separates every allowed numerical output in the two disjoint intervals. -/
theorem midpoint_decision {j₀ j₁ δ o : ℝ} (hgap : 2 * δ < j₀ - j₁) :
    (|o - j₀| ≤ δ → ¬ o < (j₀ + j₁) / 2) ∧
      (|o - j₁| ≤ δ → o < (j₀ + j₁) / 2) := by
  constructor
  · intro h
    linarith [(abs_le.mp h).1]
  · intro h
    linarith [(abs_le.mp h).2]

end
end

end QuantumScientificComputing.WetDryQuantumInverseScale
