module

import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhysicalWindow

/-!

Strict consumer of direct physical-window bounds for the public readout.
Its outputs are the words returned by the metered public generator.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputingTests.WetDryQuantumInverseScaleNumericalReadoutRegression

open scoped BigOperators
open QuantumScientificComputing.WetDryQuantumInverseScale
open GridEndToEnd GridOracle GridCircuit PaidModalReadout
open PublicSegmentSeed (Code)
open PublicGridCoefficients (precision)
open ModalFinalStability (realCode)
open SizedSignedRuntime (evaluate)
open PhysicalModalLoads (driveEigenvalue)
open GeneratedPhysicalWindow (PrefixAccuracy target)

theorem checked_readout_with_prefix_bounds {E : Type*} {S : Type} [AddCommGroup E]
    [Module ℝ E] [Fintype S] :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ {n : ℕ} [NeZero n] (dyadic : n = 2^k)
      (strip : StripSolve n E) (solves : ∀ m, ContactSolve strip m)
      (modal : ModalSolves strip solves)
      (_accuracy : PrefixAccuracy k ((modal.pivots 0).read .drive .drive)
        ((modal.pivots 0).read .mixed .contact)
        ((∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ)) (driveEigenvalue n))
      (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
      (_hquery : ∀ s, (trees s).depth ≤ q) (_nonneg : ∀ s, 0 ≤ weight s)
      (_total : ∑ s, weight s = 1)
      (_empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
      (_hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)),
      ∃ out : Code k × Code k,
        let y₀ := realCode (precision k+1) (evaluate out.1.code)
        let y₁ := realCode (precision k+1) (evaluate out.2.code)
        let J₀ := strip.observe (strip.inv strip.load)
        let J₁ := fun m => strip.observe (solves m).solution
        let rounds := publicRounds n
        (GeneratedModalReadout.execute k).value = some out ∧
        |y₀-J₀| < target k ∧
        (∀ m, |y₁-J₁ m| < target k ∧
          ¬ y₀ < (J₀+J₁ m)/2 ∧ y₁ < (J₀+J₁ m)/2 ∧
          2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
        (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
        (program k rounds).count .rawXor = 2*rounds+1 ∧
        (GeneratedModalReadout.execute k).work+(program k rounds).length < q :=
  GeneratedPhysicalWindow.raw_search

end QuantumScientificComputingTests.WetDryQuantumInverseScaleNumericalReadoutRegression
