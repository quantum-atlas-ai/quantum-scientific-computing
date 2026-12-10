module

public import Qatlib.Foundations.DiscreteSteps.AffineError.AffineIteration

/-!

Strong-coupling fixed-point estimates for local cyclic dissipation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement

@[expose] public section

/-- A norm-proportional convolution error preserves the fixed-point step bound. -/
theorem cyclic_step {E : Type} [NormedAddCommGroup E]
    (original approx : E → E) (x u : E) (θ β : ℝ) (hβ : 0 ≤ β)
    (hfix : original u = u)
    (hcontract : dist (original x) (original u) ≤ θ * dist x u)
    (hperturb : dist (approx x) (original x) ≤ β * ‖x‖) :
    dist (approx x) u ≤ (θ + β) * dist x u + β * ‖u‖ :=
  Qatlib.Foundations.DiscreteSteps.AffineError.dist_approx_fixedPoint_le
    original approx x u θ β hβ hfix hcontract hperturb

/-- The inexact iteration has a geometric error bound about its error floor. -/
theorem cyclic_iterate (e : ℕ → ℝ) (γ b c : ℝ) (hγ : 0 ≤ γ)
    (hstep : ∀ i : ℕ, e (i + 1) ≤ γ * e i + b) (hfloor : γ * c + b = c)
    (k : ℕ) : e k ≤ γ ^ k * (e 0 - c) + c :=
  Qatlib.Foundations.DiscreteSteps.AffineError.le_geometric_of_affine_step
    e γ b c hγ hstep hfloor k

end

end QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement
