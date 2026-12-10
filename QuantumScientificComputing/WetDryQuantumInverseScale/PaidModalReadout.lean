module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalStencil
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalRankReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Common interface for the physical modal equations, the rounded record,
and the charged bit search. The asymptotic cost threshold is independent
of the input, the layout and the classical decision tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PaidModalReadout

open scoped BigOperators
open GridEndToEnd GridOracle GridCircuit SchurTrace SegmentInitialization
open PublicSegmentSchedule (Layout width)
open PhysicalModalRecord (Pivots potential)
open PhysicalModalLoads (drive pointLoad complexify Bgrid driveEigenvalue)
open SizedSignedRuntime (evaluate)
open BoundedSchurWord (Slot)

noncomputable section

/-- The same physical inverse actions in lattice and strip coordinates. -/
structure ModalSolves {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (strip : StripSolve n E) (solve : ∀ m, ContactSolve strip m) where
  pivots : ∀ j : ZMod n, Pivots j
  driveSolution : Vertex n → ℝ
  contactSolution : ZMod n → Vertex n → ℝ
  solveDrive : latticeContactOperator 64 (complexify driveSolution) = Bgrid (complexify drive)
  solveContact : ∀ m, latticeContactOperator 64 (complexify (contactSolution m)) =
    Bgrid (complexify (pointLoad m))
  observeDrive : strip.observe (strip.inv strip.load) = GridGreen.pairing drive driveSolution
  contactPotential : ∀ m,
    strip.potential (strip.inv (solve m).direction) = potential (contactSolution m)
  reciprocalLoad : ∀ m, (solve m).contact (strip.inv strip.load) =
    Real.sqrt (driveEigenvalue n)*GridGreen.pairing drive (contactSolution m)

/-- There is one set of mode records. Its three outputs determine the
    physical observables for every row at once, including the marked
    value via the raw-edge rank-one update. -/
theorem modal_values {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hn : 32 ≤ n) (strip : StripSolve n E) (solves : ∀ m, ContactSolve strip m)
    (modal : ModalSolves strip solves) :
    let J₀ := (modal.pivots 0).read .drive .drive
    let a := (∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ)
    let f := (modal.pivots 0).read .mixed .contact/Real.sqrt (driveEigenvalue n)
    strip.observe (strip.inv strip.load) = J₀ ∧
      ∀ m, (solves m).contact (strip.inv (solves m).direction) = a ∧
        (solves m).contact (strip.inv strip.load) = f ∧
        strip.observe (solves m).solution = J₀-4*f^2/(1+4*a) := by
  dsimp only
  have vals := PhysicalModalRecord.physical_components (by omega) modal.pivots
    modal.driveSolution modal.contactSolution modal.solveDrive modal.solveContact
  have hJ := modal.observeDrive.trans vals.1
  refine ⟨hJ,fun m => ?_⟩
  let s := solves m
  have ha := (vals.2 m).1
  rw [← modal.contactPotential, ← s.contact_eq] at ha
  have hf := (modal.reciprocalLoad m).trans (vals.2 m).2
  refine ⟨ha,hf,?_⟩
  have hsolve := grid_weak_solve hn m strip.base s.contact strip.pair strip.potential
    strip.load s.direction s.solution strip.odd strip.injective s.contact_eq s.direction_eq s.weak
  obtain ⟨hb,hm⟩ := CubicReadout.rank_one_equations strip.base strip.inv s.contact strip.observe
    strip.load s.direction s.solution 64 strip.inverse s.reciprocal hsolve
  have hpos : 0 < 1+4*s.contact (strip.inv s.direction) := by linarith [s.nonneg]
  have hz : s.contact s.solution =
      s.contact (strip.inv strip.load)/(1+4*s.contact (strip.inv s.direction)) := by
    apply (eq_div_iff hpos.ne').2
    linarith only [hb]
  rw [hz] at hm
  change strip.observe s.solution = _ at hm ⊢
  rw [hJ] at hm
  have ha' : s.contact (strip.inv s.direction) =
      (∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ) := ha
  have hf' : s.contact (strip.inv strip.load) =
      (modal.pivots 0).read .mixed .contact/Real.sqrt (driveEigenvalue n) := hf
  rw [ha',hf'] at hm
  rw [hm]
  ring

/-- The executable layout produced the same two integer outputs certified
    by the finite-precision replay. This is a statement about values
    returned by the run. Its record contains no numerical work allowance. -/
structure RoundedLayout {I : Type*} [DecidableEq I] (k : ℕ) (record : ReadoutRecord I) where
  input : List (Layout (width k))
  gridScale : Slot (width k)
  eigenvalue : Slot (width k)
  outputs : Slot (width k) × Slot (width k)
  returns : (ModalRankReadout.read k input gridScale eigenvalue).value = some outputs
  baseline : evaluate outputs.1.code = record.output.1
  marked : evaluate outputs.2.code = record.output.2

/-- When the generated records realize the certified replay, both query
    outcomes return its actual two integers, and the total charged work
    is strictly below any successful randomized raw-query tree budget. -/
theorem full {E I : Type*} {S : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S] :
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
      read.work+(program k rounds).length < q := by
  obtain ⟨threshold,hwork⟩ := ModalRankReadout.eventually_total_work
  refine ⟨max threshold 24,?_⟩
  intro k hk n inst dyadic strip solves modal record rounded replay linearSystems
    q trees weight hquery nonneg total empty hit
  have hk₂₄ : 24 ≤ k := (le_max_right _ _).trans hk
  have hn : 256 ≤ n := by
    rw [dyadic]
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ k by omega)
  have hmodal := modal_values (by omega) strip solves modal
  obtain ⟨outputs,rawEmpty,queries,_,_⟩ := full_grid_readout hn dyadic hk₂₄
    strip solves record replay linearSystems q trees weight hquery nonneg total empty hit
  dsimp only
  refine ⟨rounded.returns,?_,rawEmpty,queries,?_⟩
  · intro m
    have hm := (hmodal.2 m).2.2
    refine ⟨hm,?_⟩
    simpa only [rounded.baseline,rounded.marked,hmodal.1,hm] using outputs m
  · have hcost := hwork k ((le_max_left _ _).trans hk) rounded.input
      rounded.gridScale rounded.eigenvalue
    rw [← dyadic] at hcost
    have hclass := grid_classical_lower trees weight q hquery nonneg total empty hit
    omega

end

end QuantumScientificComputing.WetDryQuantumInverseScale.PaidModalReadout
