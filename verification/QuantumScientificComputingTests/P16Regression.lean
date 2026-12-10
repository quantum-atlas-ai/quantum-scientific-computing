module

public import QuantumScientificComputing.VlasovFeedbackQuantumPropagation.PathWindow
public import QuantumScientificComputing.VlasovFeedbackQuantumPropagation.Round3
public meta import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputingTests.P16Regression

open QuantumScientificComputing.VlasovFeedbackQuantumPropagation Qatlib.Foundations.FiniteCertCore.PolyWindow

/-- Fix the exact rational coefficient of the isolated path. -/
private theorem pathIntegralContract :
    windowIntegral (5 / 4) (11 / 8) 0 scaledPath / 4096 = (12961 / 983040 : Rat) :=
  path_integral_exact

/-- Fix the rational lower bound used to witness visibility of the path. -/
private theorem pathIntegralLowerContract :
    (21 / 4096 : Rat) ≤ windowIntegral (5 / 4) (11 / 8) 0 scaledPath / 4096 :=
  path_integral_lower

example : (0 : Rat) < windowIntegral (5 / 4) (11 / 8) 0 scaledPath / 4096 := by
  rw [pathIntegralContract]
  decide +kernel

end QuantumScientificComputingTests.P16Regression

open QuantumScientificComputing.VlasovFeedbackQuantumPropagation
open scoped BigOperators

example (err : ℕ → ℝ) (q defect : ℝ) (hq : 0 ≤ q)
    (h : ∀ j, err (j + 1) ≤ q * err j + defect) (n : ℕ) :
    err n ≤ q ^ n * err 0 + defect * ∑ j ∈ Finset.range n, q ^ j :=
  vlasov_steps err q defect hq h n

example (j jMask approx approxMask r rMask : ℝ)
    (h : |j - approx| ≤ r) (hm : |jMask - approxMask| ≤ rMask) :
    |(j - jMask) - (approx - approxMask)| ≤ r + rMask :=
  vlasov_mask_interval j jMask approx approxMask r rMask h hm

example (z coefficient : ℝ) (h : |coefficient| ≤ 1) :
    z ^ 3 / 16 - z / 2 - 1 ≤ |coefficient - (z / 2 - z ^ 3 / 16)| :=
  vlasov_kick_remainder z coefficient h

-- At the first frequency checked by the numerical witness, the error is at least 27.
example (coefficient : ℝ) (h : |coefficient| ≤ 1) :
    27 ≤ |coefficient - (4 - 32)| := by
  convert vlasov_kick_remainder 8 coefficient h using 1 <;> norm_num

run_cmd
  for decl in [``vlasov_steps, ``vlasov_mask_interval, ``vlasov_kick_remainder] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms vlasov_steps
#print axioms vlasov_mask_interval
#print axioms vlasov_kick_remainder
