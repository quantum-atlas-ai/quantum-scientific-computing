module

public import QuantumScientificComputing.SchrodingerPoissonCoarseObservableFeedback.SchrodingerPoisson
public import Qatlib.Foundations.DiscreteSteps.AdditiveBudget.AdditiveBudget


set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace QuantumScientificComputingTests.SchrodingerPoissonRegression

open RoundTwo.Core.SchrodingerPoisson

/-- The sum of the two projected band forces is strictly positive for positive inputs. -/
theorem positiveProjectedForcing (a θ γ : Rat) (ha : 0 < a) (hθ : 0 < θ) (hγ : 0 < γ) :
    0 < a * (a * (θ * θ) * γ) + θ * ((a * a) * θ * γ) :=
  projected_density_source a θ γ ha hθ hγ

/-- The forcing coefficient against π in the paper's revival test is negative. -/
theorem negativeRevivalCoefficient :
    -((1 : Rat) * 1) * (3 / 8) * 4 / ((1 / 2) * (1 / 2)) < 0 := by
  have h : -((1 : Rat) * 1) * (3 / 8) * 4 / ((1 / 2) * (1 / 2)) = -6 :=
    exact_revival_prefactor
  rw [h]
  decide

#print axioms positiveProjectedForcing
#print axioms negativeRevivalCoefficient

example : -((1 : Rat) * 1) * (3 / 8) * 4 / ((1 / 2) * (1 / 2)) = -6 :=
  exact_revival_prefactor

/-- Independent statement of the accumulated, scaled hybrid bound. -/
theorem scaledHybridBudget (readout : Nat → Nat) (ε : Nat)
    (step : ∀ j, readout (j + 1) ≤ readout j + ε) (calls : Nat) :
    readout calls ≤ readout 0 + calls * ε :=
  hybrid_budget readout ε step calls

/-- On a uniform integer scale, each of seven calls can add at most two units. -/
theorem sevenCallBudget (readout : Nat → Nat) (h : readout 0 = 1)
    (step : ∀ j, readout (j + 1) ≤ readout j + 2) : readout 7 ≤ 15 := by
  have bound := scaledHybridBudget readout 2 step 7
  simpa [h] using bound

#print axioms scaledHybridBudget
#print axioms sevenCallBudget
end QuantumScientificComputingTests.SchrodingerPoissonRegression

#print axioms RoundTwo.Core.SchrodingerPoisson.projected_density_source
#print axioms RoundTwo.Core.SchrodingerPoisson.exact_revival_prefactor
#print axioms RoundTwo.Core.SchrodingerPoisson.hybrid_budget
#print axioms Qatlib.Foundations.DiscreteSteps.AdditiveBudget.le_initial_add_mul_of_le_succ

end
