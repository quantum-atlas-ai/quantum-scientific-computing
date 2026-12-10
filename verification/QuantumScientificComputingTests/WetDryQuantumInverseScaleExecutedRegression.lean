module

import QuantumScientificComputing.WetDryQuantumInverseScale.ExecutedReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open QuantumScientificComputing.WetDryQuantumInverseScale
open GridEndToEnd GridCircuit GridOracle SchurTrace BitReadout ExecutedReadout

example {n k : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (dyadic : n = 2^k) (hk : 24 ≤ k) (strip : StripSolve n E)
    (solves : ∀ m, ContactSolve strip m) (record : ReadoutRecord I)
    (replay : ReplayBounds record k) (words : WordInputs record)
    (linearSystems : ∀ m, ReadoutEquations record (strip.observe (strip.inv strip.load))
      (strip.observe (solves m).solution))
    (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (hquery : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)) :
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let run := read words.order record words.initial
    let y₀ := (SignedBitArithmetic.evaluate run.value.1 : ℝ)/(2 : ℝ)^record.bits
    let y₁ := (SignedBitArithmetic.evaluate run.value.2 : ℝ)/(2 : ℝ)^record.bits
    let J₀ := strip.observe (strip.inv strip.load)
    let J₁ := fun m => strip.observe (solves m).solution
    let rounds := publicRounds n
    let gates := (program k rounds).length
    let budget := arithmeticBudget record words.width + 2*k+rounds*(8*k+6)+1
    (∀ m, |y₀-J₀| ≤ δ ∧ |y₁-J₁ m| ≤ δ ∧
      ¬ y₀ < (J₀+J₁ m)/2 ∧ y₁ < (J₀+J₁ m)/2 ∧
      2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
    (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
    (program k rounds).count .rawXor = 2*rounds+1 ∧ gates < q ∧
    run.tape.length+gates ≤ budget ∧
    (4*budget < n → run.tape.length+gates < q) :=
  full_paid_readout hn dyadic hk strip solves record replay words linearSystems q trees weight
    hquery nonneg total empty hit

example {n : ℕ} [NeZero n] (hn : 32 ≤ n) (m : ZMod n)
    (data : GridGreen.WeakContact m) (hfour : 4 ∣ n) :
    contactGradient m data.u ≤ 1538+32*CylinderTrace.harmonic n :=
  GridGreen.weak_contact_green hn (n/4) (by omega) (by omega) m data

example :
    let a : SignedBitArithmetic.Word := ⟨false,[true]⟩
    let b : SignedBitArithmetic.Word := ⟨false,[false,false,true]⟩
    let c : SignedBitArithmetic.Word := ⟨false,[false,true]⟩
    let p : SignedBitArithmetic.Word := ⟨false,[true,true]⟩
    SignedBitArithmetic.evaluate (SignedBitArithmetic.schur a b c p).value = -2 := by
  dsimp only
  rw [SignedBitArithmetic.schur_correct]
  · decide
  · decide

#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.CylinderDual.reference_dual
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.GridGreen.weak_contact_green
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization.physical_contact_mode
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization.modal_contact_readout
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks.segment_merge
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.SignedBitArithmetic.schur_bounded
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.ExecutedReadout.full_paid_readout
