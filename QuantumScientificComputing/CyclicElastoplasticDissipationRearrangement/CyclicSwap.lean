module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!

Finite-vector identity for total slide under a two-mask exchange.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement

open scoped BigOperators

@[expose] public section

variable {ι : Type} [Fintype ι]

/-- The unnormalised total slide on a fixed active branch. -/
def totalSlide (u : ι → ℝ) : ℝ := ∑ i, u i

/-- Exact two-mask variation of the resolvent energy. The masks enter only
through the pointwise responses (u=P(1-\lambda Bu)) and their analogues. -/
theorem totalSlide_exchange (B : (ι → ℝ) → ι → ℝ) (coupling : ℝ)
    (P P' u u' : ι → ℝ)
    (hu : ∀ i, u i = P i * (1 - coupling * B u i))
    (hu' : ∀ i, u' i = P' i * (1 - coupling * B u' i))
    (hsym : (∑ i, B u' i * u i) = ∑ i, B u i * u' i) :
    totalSlide u' - totalSlide u =
      ∑ i, (P' i - P i) * (1 - coupling * B u i) * (1 - coupling * B u' i) := by
  have hp (i : ι) :
      (P' i - P i) * (1 - coupling * B u i) * (1 - coupling * B u' i) =
        u' i * (1 - coupling * B u i) - u i * (1 - coupling * B u' i) := by
    rw [hu i, hu' i]
    ring
  have hexpand (i : ι) :
      u' i * (1 - coupling * B u i) - u i * (1 - coupling * B u' i) =
        (u' i - u i) + coupling * (B u' i * u i - B u i * u' i) := by ring
  simp_rw [hp, hexpand, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsym, sub_self, mul_zero, add_zero, totalSlide]

end
end QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement
