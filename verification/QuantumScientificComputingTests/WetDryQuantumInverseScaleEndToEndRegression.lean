module

import QuantumScientificComputing.WetDryQuantumInverseScale.GridEndToEnd
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open QuantumScientificComputing.WetDryQuantumInverseScale
open GridOracle GridCircuit GridEndToEnd SchurTrace

example {n k : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (dyadic : n = 2^k) (hk : 24 ≤ k) (strip : StripSolve n E)
    (solves : ∀ m, ContactSolve strip m) (record : ReadoutRecord I)
    (replay : ReplayBounds record k)
    (linearSystems : ∀ m, ReadoutEquations record (strip.observe (strip.inv strip.load))
      (strip.observe (solves m).solution))
    (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (hquery : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)) :
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let y₀ := (record.output.1 : ℝ)/(2 : ℝ)^record.bits
    let y₁ := (record.output.2 : ℝ)/(2 : ℝ)^record.bits
    let J₀ := strip.observe (strip.inv strip.load)
    let J₁ := fun m => strip.observe (solves m).solution
    let rounds := publicRounds n
    (∀ m, |y₀-J₀| ≤ δ ∧ |y₁-J₁ m| ≤ δ ∧
      ¬ y₀ < (J₀+J₁ m)/2 ∧ y₁ < (J₀+J₁ m)/2 ∧
      2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
    (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
    (program k rounds).count .rawXor = 2*rounds+1 ∧
    (program k rounds).length = 2*k+rounds*(8*k+6)+1 ∧
    (program k rounds).length < q :=
  full_grid_readout hn dyadic hk strip solves record replay linearSystems q trees weight
    hquery nonneg total empty hit

example : (program 8 (publicRounds 256)).length = 857 := by
  rw [program_length, publicRounds, show Nat.sqrt 256 = 16 from Nat.sqrt_eq 16]

example (mark : Option (ZMod 256)) (r : ZMod 256) :
    let word := fun _ : Fin 4 => false
    xorCall mark (candidate r) (xorCall mark (candidate r) word) = word :=
  xorCall_involutive mark (candidate r) _

#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.CylinderComparison.lattice_green_le_reference
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace.ReadoutRecord.output_error
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.GridCircuit.compiledSearch_eq
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.GridEndToEnd.full_grid_readout
