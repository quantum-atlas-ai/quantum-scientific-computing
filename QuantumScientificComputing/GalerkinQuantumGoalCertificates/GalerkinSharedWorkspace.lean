module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinObservedSelect
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedPreconditionedLoad

/-!
# Load and material stages on one raw port


The public stage tag changes the interpretation of a label, leaving
the raw address, answer word, and success bit in the same registers.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

local instance galStageRoutedDecidableEq {X A D : Type}
    [DecidableEq X] [DecidableEq A] [Fintype D] : DecidableEq (RoutedWordSpace X A D) := by
  letI : DecidableEq (D → Bool) := Fintype.decidablePiFintype
  infer_instance

/-- Join the stage label while leaving each raw register in place. -/
@[expose] def galStageLayout (X Y A D : Type) :
    RoutedWordSpace X A D ⊕ RoutedWordSpace Y A D ≃ RoutedWordSpace (X ⊕ Y) A D where
  toFun
    | .inl ((x,a,w),b) => ((.inl x,a,w),b)
    | .inr ((y,a,w),b) => ((.inr y,a,w),b)
  invFun
    | ((.inl x,a,w),b) => .inl ((x,a,w),b)
    | ((.inr y,a,w),b) => .inr ((y,a,w),b)
  left_inv s := by
    rcases s with ⟨⟨x,a,w⟩,b⟩ | ⟨⟨y,a,w⟩,b⟩ <;> rfl
  right_inv s := by
    rcases s with ⟨⟨x|y,a,w⟩,b⟩ <;> rfl

/-- A public operation with one block for each stage tag. -/
@[expose] def galStageGate {X Y : Type} (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) :
    Matrix (X ⊕ Y) (X ⊕ Y) ℂ :=
  Matrix.fromBlocks U 0 0 V

/-- The stage-controlled operation preserves an identity on both tags. -/
theorem gal_stage_gate_one {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    galStageGate (1 : Matrix X X ℂ) (1 : Matrix Y Y ℂ) = 1 :=
  Matrix.fromBlocks_one

/-- The stage-controlled operations multiply within their own tags. -/
theorem gal_stage_gate_mul {X Y : Type} [Fintype X] [Fintype Y]
    (U W : Matrix X X ℂ) (V Z : Matrix Y Y ℂ) :
    galStageGate U V * galStageGate W Z = galStageGate (U * W) (V * Z) := by
  simp [galStageGate, Matrix.fromBlocks_multiply]

/-- Taking the adjoint acts separately on the two stages. -/
theorem gal_stage_gate_adjoint {X Y : Type} (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) :
    (galStageGate U V)ᴴ = galStageGate Uᴴ Vᴴ := by
  simp [galStageGate, Matrix.fromBlocks_conjTranspose]

/-- A public stage-controlled gate is unitary when its two blocks are. -/
theorem gal_stage_gate_unitary {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (U : Matrix X X ℂ) (V : Matrix Y Y ℂ)
    (hU : U ∈ Matrix.unitaryGroup X ℂ) (hV : V ∈ Matrix.unitaryGroup Y ℂ) :
    galStageGate U V ∈ Matrix.unitaryGroup (X ⊕ Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gal_stage_gate_adjoint,
    gal_stage_gate_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
  rw [Matrix.mem_unitaryGroup_iff.mp hU, Matrix.mem_unitaryGroup_iff.mp hV, gal_stage_gate_one]

/-- The two blocks of the stage-controlled XOR are the same physical
raw query under the stage layout. A query never switches tags. -/
theorem gal_stage_oracle {X Y A D : Type} [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [Fintype D] (table : A → D → Bool) :
    relabelGate (galStageLayout X Y A D)
      (galStageGate (galWordOracle (I := X) table) (galWordOracle (I := Y) table)) =
      galWordOracle (I := X ⊕ Y) table := by
  ext ⟨⟨x,a,w⟩,b⟩ ⟨⟨y,z,v⟩,c⟩
  cases x <;> cases y <;>
    simp [relabelGate, galStageLayout, galStageGate, galWordOracle,
      permMatrix, galWordToggle]

/-- A shared instruction stream applies the corresponding matrix
product on each stage tag, including the original oracle tokens. -/
theorem gal_stage_word_eval {G X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (O : Matrix X X ℂ) (P : Matrix Y Y ℂ)
    (left : G → Matrix X X ℂ) (right : G → Matrix Y Y ℂ)
    (code : List (GalSynchronizedInstruction G)) :
    evaluate (galStageGate O P)
      (code.map (galInterpretSynchronized (fun g => galStageGate (left g) (right g)))) =
      galStageGate (evaluate O (code.map (galInterpretSynchronized left)))
        (evaluate P (code.map (galInterpretSynchronized right))) := by
  induction code with
  | nil => exact gal_stage_gate_one.symm
  | cons op rest ih =>
    cases op <;> simp only [List.map_cons, galInterpretSynchronized, evaluate,
      instructionMatrix, ih, gal_stage_gate_adjoint, gal_stage_gate_mul]

/-- Extending a load word with a spectator tag preserves its block.
Every oracle token acts on the common address and answer registers. -/
theorem gal_stage_lift_left {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (O : Matrix X X ℂ) (P : Matrix Y Y ℂ) (word : List (AdjointStep X)) :
    evaluate (galStageGate O P) (phaseLiftWord (fun U => galStageGate U 1) word) =
      galStageGate (evaluate O word) (evaluate P (phaseLiftWord (fun _ => 1) word)) := by
  induction word with
  | nil => exact gal_stage_gate_one.symm
  | cons step rest ih =>
    simp only [phaseLiftWord] at ih
    cases step <;> simp only [phaseLiftWord, List.map_cons, phaseLiftStep, evaluate, instructionMatrix,
      ih, gal_stage_gate_adjoint, gal_stage_gate_mul]

/-- Extending a material word with a spectator tag preserves its block
and the original oracle positions. -/
theorem gal_stage_lift_right {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (O : Matrix X X ℂ) (P : Matrix Y Y ℂ) (word : List (AdjointStep Y)) :
    evaluate (galStageGate O P) (phaseLiftWord (fun V => galStageGate 1 V) word) =
      galStageGate (evaluate O (phaseLiftWord (fun _ => 1) word)) (evaluate P word) := by
  induction word with
  | nil => exact gal_stage_gate_one.symm
  | cons step rest ih =>
    simp only [phaseLiftWord] at ih
    cases step <;> simp only [phaseLiftWord, List.map_cons, phaseLiftStep, evaluate, instructionMatrix,
      ih, gal_stage_gate_adjoint, gal_stage_gate_mul]

/-- Move the public nodal label between the load and material tags.
The address, returned bits, and success bit pass through untouched. -/
@[expose] def galStageMove {I J K A D : Type} :
    RoutedWordSpace ((I ⊕ J) × Bool) A D ⊕ RoutedWordSpace (I ⊕ K) A D →
      RoutedWordSpace ((I ⊕ J) × Bool) A D ⊕ RoutedWordSpace (I ⊕ K) A D
  | .inl ((((.inl i),false),a,w),b) => .inr (((.inl i),a,w),b)
  | .inr (((.inl i),a,w),b) => .inl ((((.inl i),false),a,w),b)
  | x => x

/-- The transfer is a reversible permutation on the entire port. -/
theorem gal_stage_move_involutive {I J K A D : Type} :
    Function.Involutive (galStageMove (I := I) (J := J) (K := K) (A := A) (D := D)) := by
  rintro (⟨⟨⟨i,t⟩,a,w⟩,b⟩ | ⟨⟨j,a,w⟩,b⟩)
  · cases i <;> cases t <;> rfl
  · cases j <;> rfl

/-- The move prepended in matrix order places the clean output node
of the load at the matching material input node. -/
theorem gal_stage_move_entry {I J K A D : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] (empty : A)
    (U : Matrix (RoutedWordSpace ((I ⊕ J) × Bool) A D)
      (RoutedWordSpace ((I ⊕ J) × Bool) A D) ℂ)
    (V : Matrix (RoutedWordSpace (I ⊕ K) A D) (RoutedWordSpace (I ⊕ K) A D) ℂ)
    (i : I) (seed : RoutedWordSpace ((I ⊕ J) × Bool) A D) :
    (permMatrix (galStageMove (I := I) (J := J) (K := K) (A := A) (D := D)) * galStageGate U V)
      (Sum.inr (galWordSeed empty (.inl i))) (Sum.inl seed) =
      U (galWordSeed empty (.inl i,false)) seed := by
  have action := applyGate_permMatrix (gal_stage_move_involutive (I := I) (J := J)
    (K := K) (A := A) (D := D))
    (galStageGate U V *ᵥ Qatlib.Foundations.PureStateMath.Ket (Sum.inl seed))
    (Sum.inr (galWordSeed empty (.inl i)))
  simp only [ApplyGate, Matrix.mulVec_mulVec,
    Qatlib.Concepts.BlockEncoding.LinearCombination.mulVec_ket_apply] at action
  simpa [galStageGate, galStageMove, galWordSeed] using action

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
