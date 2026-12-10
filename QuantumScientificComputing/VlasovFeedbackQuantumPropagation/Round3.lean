module

public import Qatlib.Foundations.FiniteCertCore.ErrorBounds.FiniteErrorBounds

import Mathlib.Tactic.Linarith

/-!

# Error budgets for Vlasov feedback and masked trajectories
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.VlasovFeedbackQuantumPropagation

/-- Propagate a single consistency budget through all explicit time steps. -/
public theorem vlasov_steps (err : ℕ → ℝ) (q defect : ℝ) (hq : 0 ≤ q)
    (h : ∀ j, err (j + 1) ≤ q * err j + defect) (n : ℕ) :
    err n ≤ q ^ n * err 0 + defect * ∑ j ∈ Finset.range n, q ^ j :=
  Qatlib.Foundations.FiniteCertCore.ErrorBounds.affine_recurrence_le err q defect hq h n

/-- Two separately certified trajectories enclose the counterfactual difference. -/
public theorem vlasov_mask_interval (j jMask approx approxMask r rMask : ℝ)
    (h : |j - approx| ≤ r) (hm : |jMask - approxMask| ≤ rMask) :
    |(j - jMask) - (approx - approxMask)| ≤ r + rMask :=
  Qatlib.Foundations.FiniteCertCore.ErrorBounds.difference_error_le j jMask approx approxMask r rMask h hm

/-- A unit-modulus kick's first Fourier coefficient has a nonuniform cubic Taylor error. -/
public theorem vlasov_kick_remainder (z coefficient : ℝ) (h : |coefficient| ≤ 1) :
    z ^ 3 / 16 - z / 2 - 1 ≤ |coefficient - (z / 2 - z ^ 3 / 16)| := by
  have hLower := (abs_le.mp h).1
  exact (by linarith : _ ≤ coefficient - (z / 2 - z ^ 3 / 16)).trans (le_abs_self _)

end QuantumScientificComputing.VlasovFeedbackQuantumPropagation
