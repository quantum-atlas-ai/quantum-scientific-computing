module

public import QuantumScientificComputing.ElasticWaveCrossing.ElasticMatchedMode

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputingTests.ElasticMatchedModeRegression

open Round2.Elastic
open Qatlib.Foundations.DiscreteSteps.Alternation (moment matchedModeMoments)

/-- Consume the complete even and odd moment statement for a prescribed mode. -/
theorem matchedModeContract {W R : Type}
    (step : W → W) (velocity strain : R → W) (advance : R → R)
    (coeff : Nat → R) (next : ∀ n, coeff (n + 1) = advance (coeff n))
    (fromStrain : ∀ r, step (strain r) = velocity (advance r))
    (fromVelocity : ∀ r, step (velocity r) = strain r) (n : Nat) :
    moment step (strain (coeff 0)) (2 * n) = strain (coeff n) ∧
      moment step (strain (coeff 0)) (2 * n + 1) = velocity (coeff (n + 1)) :=
  matchedModeMoments step velocity strain advance coeff next fromStrain fromVelocity n

/-- Consume the squared projection bound without cancellation of a scale factor. -/
theorem nyquistProjectionContract (axisSquared totalSquared scale : Int)
    (axisNonneg : 0 ≤ axisSquared) (totalNonneg : 0 ≤ totalSquared)
    (scaleNonneg : 0 ≤ scale) (nyquist : 4 * scale ≤ totalSquared) :
    2 * scale * (2 * axisSquared * totalSquared - axisSquared * axisSquared) ≤
      axisSquared * totalSquared * totalSquared :=
  nyquistProjectionBound axisSquared totalSquared scale
    axisNonneg totalNonneg scaleNonneg nyquist

example :
    moment (fun (state : Int × Int) => (-4 * state.2, state.1)) (0, 1) 4 = (0, 16) ∧
      moment (fun (state : Int × Int) => (-4 * state.2, state.1)) (0, 1) 5 = (-64, 0) :=
  matchedModeMoments (fun (v, s) => (-4 * s, v)) (fun r => (r, 0)) (fun r => (0, r))
    (fun r => -4 * r) (Nat.rec (1 : Int) (fun _ r => -4 * r))
    (fun _ => rfl) (fun _ => rfl) (fun _ => by simp) 2

example : (2 : Int) * 3 * (2 * 0 * 12 - 0 * 0) ≤ 0 * 12 * 12 :=
  nyquistProjectionBound 0 12 3 (by decide) (by decide) (by decide) (by decide)

#print axioms matchedModeContract
#print axioms nyquistProjectionContract

end QuantumScientificComputingTests.ElasticMatchedModeRegression
