module

public import QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement.Round3
import Qatlib.Foundations.DiscreteSteps.AffineError.AffineIteration

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement

example {E : Type} [NormedAddCommGroup E]
    (original approx : E → E) (x u : E) (θ β : ℝ) (hβ : 0 ≤ β)
    (hfix : original u = u)
    (hcontract : dist (original x) (original u) ≤ θ * dist x u)
    (hperturb : dist (approx x) (original x) ≤ β * ‖x‖) :
    dist (approx x) u ≤ (θ + β) * dist x u + β * ‖u‖ :=
  cyclic_step original approx x u θ β hβ hfix hcontract hperturb

example (e : ℕ → ℝ) (γ b c : ℝ) (hγ : 0 ≤ γ)
    (hstep : ∀ i : ℕ, e (i + 1) ≤ γ * e i + b) (hfloor : γ * c + b = c)
    (k : ℕ) : e k ≤ γ ^ k * (e 0 - c) + c :=
  cyclic_iterate e γ b c hγ hstep hfloor k

-- Use the convolution perturbation estimate at every step of the same trajectory.
example {E : Type} [NormedAddCommGroup E] (original approx : E → E)
    (x : ℕ → E) (u : E) (θ β c : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ θ + β)
    (hfix : original u = u) (hstep : ∀ j, x (j + 1) = approx (x j))
    (hcontract : ∀ j, dist (original (x j)) (original u) ≤ θ * dist (x j) u)
    (hperturb : ∀ j, dist (approx (x j)) (original (x j)) ≤ β * ‖x j‖)
    (hfloor : (θ + β) * c + β * ‖u‖ = c) (k : ℕ) :
    dist (x k) u ≤ (θ + β) ^ k * (dist (x 0) u - c) + c :=
  cyclic_iterate (fun j => dist (x j) u) (θ + β) (β * ‖u‖) c hγ
    (fun j => by
      rw [hstep]
      exact cyclic_step original approx (x j) u θ β hβ hfix (hcontract j) (hperturb j))
    hfloor k

#print axioms QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement.cyclic_step
#print axioms QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement.cyclic_iterate

#print axioms Qatlib.Foundations.DiscreteSteps.AffineError.dist_approx_fixedPoint_le
#print axioms Qatlib.Foundations.DiscreteSteps.AffineError.le_geometric_of_affine_step

end
