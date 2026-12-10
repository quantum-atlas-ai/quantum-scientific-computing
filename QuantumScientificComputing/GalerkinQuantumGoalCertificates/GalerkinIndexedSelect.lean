module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinJointObservation

/-!
# Index the paid words for a common SELECT stream


Each branch word is collected with an array accumulator. The common
stream then reads the selected public matrix by its instruction index.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralFilter.PhaseReadout

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The shape retains the original query positions and the public
gate positions while forgetting each gate matrix. -/
@[expose] def galStepTag {H : Type} : AdjointStep H → GalSynchronizedInstruction Unit
  | .gate _ => .gate ()
  | .forward => .read
  | .backward => .unread

/-- Record the position of each public gate in one traversal. -/
@[expose] def galIndexTape : List (GalSynchronizedInstruction Unit) → Nat →
    List (GalSynchronizedInstruction Nat)
  | [], _ => []
  | .gate _ :: rest, i => .gate i :: galIndexTape rest (i+1)
  | .read :: rest, i => .read :: galIndexTape rest (i+1)
  | .unread :: rest, i => .unread :: galIndexTape rest (i+1)

/-- Store each source instruction once so that a positional read does
not traverse a growing list prefix or a chain of closures. -/
@[expose] def galStoreTape {H : Type} (word : List (AdjointStep H)) : Array (AdjointStep H) :=
  word.foldl Array.push #[]

private theorem gal_store_tape_list {A : Type} (word : List A) (acc : Array A) :
    (word.foldl Array.push acc).toList = acc.toList ++ word := by
  induction word generalizing acc with
  | nil => simp
  | cons => simp

/-- A position without a public gate uses the identity in the decoder.
Those positions are interpreted by the query tokens of the shape. -/
@[expose] def galIndexedGate {H : Type} [DecidableEq H] (bank : Array (AdjointStep H)) (i : Nat) :
    Matrix H H ℂ :=
  match bank[i]? with
  | some (.gate U) => U
  | _ => 1

private theorem gal_index_tape_from {H : Type} [DecidableEq H]
    (bank : Array (AdjointStep H)) (word : List (AdjointStep H)) (start : Nat)
    (readback : ∀ i, bank[start+i]? = word[i]?) :
    (galIndexTape (word.map galStepTag) start).map
      (galInterpretSynchronized (galIndexedGate bank)) = word := by
  induction word generalizing start with
  | nil => rfl
  | cons ins rest ih =>
    have head : bank[start]? = some ins := by simpa using readback 0
    have tail : ∀ i, bank[start+1+i]? = rest[i]? := by
      intro i
      rw [show start+1+i = start+(i+1) by omega, readback (i+1)]
      rfl
    cases ins <;> simp only [List.map_cons, galStepTag, galIndexTape, galInterpretSynchronized, ih _ tail,
      galIndexedGate, head]

/-- Decoding the indexed common shape reconstructs an actual branch
word exactly when that branch has the same query and gate positions. -/
theorem gal_index_tape_readback {H : Type} [DecidableEq H] (word : List (AdjointStep H))
    (shape : List (GalSynchronizedInstruction Unit)) (aligned : word.map galStepTag = shape) :
    (galIndexTape shape 0).map (galInterpretSynchronized (galIndexedGate (galStoreTape word))) = word := by
  rw [← aligned]
  apply gal_index_tape_from
  intro i
  rw [← Array.getElem?_toList]
  simp [galStoreTape]

/-- Every indexed public gate is legal when the original source
branch is legal, including positions outside the branch word. -/
theorem gal_indexed_gate_legal {H : Type} [Fintype H] [DecidableEq H] (word : List (AdjointStep H))
    (legal : WellFormedAdjointCircuit word) (i : Nat) :
    galIndexedGate (galStoreTape word) i ∈ Matrix.unitaryGroup H ℂ := by
  unfold galIndexedGate
  rw [← Array.getElem?_toList]
  simp only [galStoreTape,gal_store_tape_list,List.nil_append]
  split
  · rename_i U found
    exact legal U (List.mem_of_getElem? found)
  · exact Submonoid.one_mem _

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
