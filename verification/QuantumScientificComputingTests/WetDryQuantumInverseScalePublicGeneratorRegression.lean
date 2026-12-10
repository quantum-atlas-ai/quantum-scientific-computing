module

import QuantumScientificComputing.WetDryQuantumInverseScale.PaidModalReadout

/-!

Strict consumer for the physical frequency records and the paid rounded
layout. The threshold is selected before the grid and before any mark.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputingTests.WetDryQuantumInverseScalePublicGeneratorRegression

open scoped BigOperators
open QuantumScientificComputing.WetDryQuantumInverseScale
open GridEndToEnd GridOracle GridCircuit SchurTrace PaidModalReadout
open SizedSignedRuntime (evaluate)
open PhysicalModalLoads (driveEigenvalue)

theorem public_layout_and_raw_search {E I : Type*} {S : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S] :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ {n : ℕ} [NeZero n] (dyadic : n = 2^k)
      (strip : StripSolve n E) (solves : ∀ m, ContactSolve strip m)
      (modal : ModalSolves strip solves) (record : ReadoutRecord I) (rounded : RoundedLayout k record)
      (_replay : ReplayBounds record k)
      (_linearSystems : ∀ m, ReadoutEquations record (strip.observe (strip.inv strip.load))
        (strip.observe (solves m).solution))
      (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
      (_hquery : ∀ s, (trees s).depth ≤ q) (_nonneg : ∀ s, 0 ≤ weight s)
      (_total : ∑ s, weight s = 1)
      (_empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
      (_hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)),
      let δ : ℝ := 1/(2^24*((k : ℝ)+2))
      let read := ModalRankReadout.read k rounded.input rounded.gridScale rounded.eigenvalue
      let y₀ := (evaluate rounded.outputs.1.code : ℝ)/(2 : ℝ)^record.bits
      let y₁ := (evaluate rounded.outputs.2.code : ℝ)/(2 : ℝ)^record.bits
      let J₀ := (modal.pivots 0).read .drive .drive
      let a := (∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ)
      let f := (modal.pivots 0).read .mixed .contact/Real.sqrt (driveEigenvalue n)
      let J₁ := J₀-4*f^2/(1+4*a)
      let rounds := publicRounds n
      read.value = some rounded.outputs ∧
      (∀ m, strip.observe (solves m).solution = J₁ ∧
        |y₀-J₀| ≤ δ ∧ |y₁-J₁| ≤ δ ∧
        ¬ y₀ < (J₀+J₁)/2 ∧ y₁ < (J₀+J₁)/2 ∧
        2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
      (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
      (program k rounds).count .rawXor = 2*rounds+1 ∧
      read.work+(program k rounds).length < q :=
  PaidModalReadout.full

open SegmentGenerator PublicSegmentSchedule
open BoundedSchurWord (Slot)

theorem eventual_work_without_a_budget_hypothesis :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ (input : List (Layout (width k)))
      (s β : Slot (width k)),
      4*((ModalRankReadout.read k input s β).work+
        (program k (publicRounds (2^k))).length) < 2^k :=
  ModalRankReadout.eventually_total_work

theorem physical_entries_outside_the_joining_band {n : ℕ} [NeZero n]
    (j x y : ZMod n) (far : ∀ d : ℤ, |d| ≤ 3 → x+(d : ZMod n) ≠ y) :
    SegmentInitialization.modalMatrix 64 j x y = 0 :=
  PhysicalStencil.entry_zero 64 j x y far

end QuantumScientificComputingTests.WetDryQuantumInverseScalePublicGeneratorRegression
