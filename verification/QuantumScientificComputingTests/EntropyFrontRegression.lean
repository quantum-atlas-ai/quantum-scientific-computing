module

public import QuantumScientificComputing.PostShockEntropyFrontQuantumComplexity.EntropyFront

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputingTests.EntropyFrontRegression

open QcfdRound2.EntropyFront
open Qatlib.Concepts.PrefixOpt.RightmostMin (prefixCost rightmost_prefix_antitone antitone_choice_minimizes)

/-- Consume antitonicity using the selected rightmost row minima. -/
theorem rightmostContract (d : ℕ → ℕ → ℝ) (cap : ℕ) (s : ℕ → ℕ)
    (mono : ∀ i, Monotone (fun k => d k i)) (range : ∀ k, s k ≤ cap)
    (opt : ∀ k j, j ≤ cap → prefixCost d k (s k) ≤ prefixCost d k j)
    (last : ∀ k j, j ≤ cap → prefixCost d k j = prefixCost d k (s k) → j ≤ s k) :
    ∀ ⦃k l⦄, k ≤ l → s l ≤ s k :=
  rightmost_prefix_antitone d cap s mono range opt last

/-- Consume the full aggregate optimum and its antitonicity witness. -/
theorem aggregateContract (d : ℕ → ℕ → ℝ) (cap rows : ℕ) (s t : ℕ → ℕ)
    (mono : ∀ i, Monotone (fun k => d k i)) (range : ∀ k, s k ≤ cap)
    (opt : ∀ k j, j ≤ cap → prefixCost d k (s k) ≤ prefixCost d k j)
    (last : ∀ k j, j ≤ cap → prefixCost d k j = prefixCost d k (s k) → j ≤ s k)
    (bound : ∀ k, t k ≤ cap) :
    Antitone s ∧
      (∑ k ∈ Finset.range rows, prefixCost d k (s k)) ≤
        ∑ k ∈ Finset.range rows, prefixCost d k (t k) :=
  antitone_choice_minimizes d cap rows s t mono range opt last bound

/-- Consume the full entropy numerator identity for any pressure ratio. -/
theorem entropyNumeratorContract (β z : ℝ) :
    (z + β) * (β * z + 1) - (1 + β) ^ 2 * z = β * (z - 1) ^ 2 :=
  entropy_derivative_numerator β z

/-- Consume the double root at the undisturbed pressure ratio. -/
theorem entropyContactLimit (β : ℝ) :
    (1 + β) * (β * 1 + 1) - (1 + β) ^ 2 * 1 = 0 := by
  simpa using entropyNumeratorContract β 1

#print axioms rightmostContract
#print axioms aggregateContract
#print axioms entropyNumeratorContract
#print axioms entropyContactLimit

end QuantumScientificComputingTests.EntropyFrontRegression
