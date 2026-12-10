module

import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPaidReadout

/-!

Strict consumer of the procedural generator. The cost threshold does
not depend on an externally supplied layout or the hidden grid mark.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputingTests.WetDryQuantumInverseScaleGeneratedReadoutRegression

open scoped BigOperators
open QuantumScientificComputing.WetDryQuantumInverseScale
open GridEndToEnd GridOracle GridCircuit SchurTrace PaidModalReadout GeneratedPaidReadout
open PhysicalModalLoads (driveEigenvalue)

theorem generated_raw_search {E I : Type*} {S : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S] :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ {n : ℕ} [NeZero n] (dyadic : n = 2^k)
      (strip : StripSolve n E) (solves : ∀ m, ContactSolve strip m)
      (modal : ModalSolves strip solves) (record : ReadoutRecord I) (_numeric : Agreement k record)
      (_replay : ReplayBounds record k)
      (_linearSystems : ∀ m, ReadoutEquations record (strip.observe (strip.inv strip.load))
        (strip.observe (solves m).solution))
      (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
      (_hquery : ∀ s, (trees s).depth ≤ q) (_nonneg : ∀ s, 0 ≤ weight s)
      (_total : ∑ s, weight s = 1)
      (_empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
      (_hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)),
      let δ : ℝ := 1/(2^24*((k : ℝ)+2))
      let read := GeneratedModalReadout.execute k
      let y₀ := (record.output.1 : ℝ)/(2 : ℝ)^record.bits
      let y₁ := (record.output.2 : ℝ)/(2 : ℝ)^record.bits
      let J₀ := (modal.pivots 0).read .drive .drive
      let a := (∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ)
      let f := (modal.pivots 0).read .mixed .contact/Real.sqrt (driveEigenvalue n)
      let J₁ := J₀-4*f^2/(1+4*a)
      let rounds := publicRounds n
      Agreement k record ∧
      (∀ m, strip.observe (solves m).solution = J₁ ∧
        |y₀-J₀| ≤ δ ∧ |y₁-J₁| ≤ δ ∧
        ¬ y₀ < (J₀+J₁)/2 ∧ y₁ < (J₀+J₁)/2 ∧
        2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
      (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
      (program k rounds).count .rawXor = 2*rounds+1 ∧
      read.work+(program k rounds).length < q :=
  GeneratedPaidReadout.full

/-- A charged half-angle example evaluated on the actual Boolean words. -/
example :
    SizedBitRuntime.value (DyadicHalfAngle.root 3 1).value.cosine = 11 ∧
    SizedBitRuntime.value (DyadicHalfAngle.root 3 1).value.sine = 11 := by decide

/-- The initialized stencil uses the original raw cubic transitions. -/
example :
    PublicGridCoefficients.numerator false (1 : ZMod 64) = 1 ∧
    PublicGridCoefficients.numerator true (2 : ZMod 64) = 8 ∧
    PublicGridCoefficients.numerator true (16 : ZMod 64) = 0 := by decide

/-- Uniform work includes setup, every requested bin, and the final division. -/
theorem uniform_total_from_exponent :
    ∃ threshold : ℕ, ∀ k ≥ threshold,
      4*((GeneratedModalReadout.execute k).work+
        (program k (publicRounds (2^k))).length) < 2^k :=
  GeneratedModalReadout.eventual_total

end QuantumScientificComputingTests.WetDryQuantumInverseScaleGeneratedReadoutRegression
