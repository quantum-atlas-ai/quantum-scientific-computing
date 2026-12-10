module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PaidModalReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReplay
public import QuantumScientificComputing.WetDryQuantumInverseScale.PublishedStripGeometry
public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseAccuracy

/-!

The separator consumes the single public program generated from the grid
resolution. The numerical agreement premise refers to the actual two
integer outputs of that program and the physical finite-precision replay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPaidReadout

open scoped BigOperators
open GridEndToEnd GridOracle GridCircuit SchurTrace PaidModalReadout
open PhysicalModalLoads (driveEigenvalue)
open SizedSignedRuntime (evaluate)

noncomputable section

/-- Agreement with a certified physical replay is tested on the output
    of the generator with no supplied layouts or initial words. -/
def Agreement {I : Type*} (k : ℕ) (record : ReadoutRecord I) : Prop :=
  (GeneratedModalReadout.execute k).value.map
    (fun words => (evaluate words.1.code,evaluate words.2.code)) = some record.output

/-- The actual generator and the original XOR search fit below the
    classical budget whenever their numerical readout is certified. -/
theorem full {E I : Type*} {S : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S] :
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
      read.work+(program k rounds).length < q := by
  obtain ⟨threshold,hwork⟩ := GeneratedModalReadout.eventual_total
  refine ⟨max threshold 24,?_⟩
  intro k hk n inst dyadic strip solves modal record numeric replay linearSystems
    q trees weight hquery nonneg total empty hit
  have hk₂₄ : 24 ≤ k := (le_max_right _ _).trans hk
  have hn : 256 ≤ n := by
    rw [dyadic]
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ k by omega)
  have hmodal := modal_values (by omega) strip solves modal
  obtain ⟨outputs,rawEmpty,queries,_,_⟩ := full_grid_readout hn dyadic hk₂₄
    strip solves record replay linearSystems q trees weight hquery nonneg total empty hit
  dsimp only
  refine ⟨numeric,?_,rawEmpty,queries,?_⟩
  · intro m
    have hm := (hmodal.2 m).2.2
    refine ⟨hm,?_⟩
    simpa only [hmodal.1,hm] using outputs m
  · have hcost := hwork k ((le_max_left _ _).trans hk)
    rw [← dyadic] at hcost
    have hclass := grid_classical_lower trees weight q hquery nonneg total empty hit
    omega


end

end QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPaidReadout
