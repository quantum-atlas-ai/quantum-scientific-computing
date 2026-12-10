module

public import Init.Grind.Ordered.Rat
import Qatlib.Foundations.DiscreteSteps.AdditiveBudget.AdditiveBudget
import Lean.Elab.Tactic.Grind

/-!

Rational certificates for the two-band density source and the revival example,
and an additive bound for hybrid query steps.
-/

set_option autoImplicit false
set_option warningAsError true

namespace RoundTwo.Core.SchrodingerPoisson

@[expose] public section

/-- Projecting the two nonzero band forces onto the density envelope gives
a positive coefficient for the magnitude of the cubic forcing. -/
theorem projected_density_source (a θ g : Rat) (ha : 0 < a) (hθ : 0 < θ) (hg : 0 < g) :
    0 < a * (a * (θ * θ) * g) + θ * ((a * a) * θ * g) := by
  have h1 := Rat.mul_pos ha (Rat.mul_pos (Rat.mul_pos ha (Rat.mul_pos hθ hθ)) hg)
  have h2 := Rat.mul_pos hθ (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos ha ha) hθ) hg)
  grind

/-- The paper's revival example has the exact rational coefficient `-6` multiplying π. -/
theorem exact_revival_prefactor :
    let E : Rat := 1;
    let g : Rat := 3/8;
    let lam : Rat := 1/2;
    -(E * E) * g * 4 / (lam * lam) = -6 := by
  decide +kernel

/-- A one-sided hybrid certificate accumulates an additive price per call,
regardless of the transformations between adjacent hybrids. -/
theorem hybrid_budget (prob : Nat → Nat) (price : Nat)
    (perturbation : ∀ k, prob (k + 1) ≤ prob k + price) (queryCount : Nat) :
    prob queryCount ≤ prob 0 + queryCount * price :=
  Qatlib.Foundations.DiscreteSteps.AdditiveBudget.le_initial_add_mul_of_le_succ
    prob price perturbation queryCount

end

end RoundTwo.Core.SchrodingerPoisson
