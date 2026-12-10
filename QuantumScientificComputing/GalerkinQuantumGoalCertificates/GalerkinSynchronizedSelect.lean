module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNeumannSelect
public import Qatlib.Concepts.CopyEvolution.Discriminate.ControlledCopyEvolution

/-!
# Synchronizing the raw query of every coherent selector slot


The source tape lists public gate positions and original query tokens.
Every slot interprets the same tape. Transposing the interpretation
into SELECT form retains precisely one raw token per position.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- A closed instruction with a public parameter or a raw query token. -/
inductive GalSynchronizedInstruction (G : Type) where
  | gate (param : G)
  | read
  | unread
  deriving DecidableEq, Repr

variable {G H J : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

/-- Interpret the public arguments at a single selector slot. -/
@[expose] noncomputable def galInterpretSynchronized (known : G → Matrix H H ℂ) :
    GalSynchronizedInstruction G → AdjointStep H
  | .gate g => .gate (known g)
  | .read => .forward
  | .unread => .backward

/-- Each public slot position becomes one controlled matrix. The raw
tokens are unchanged and see the selector as a spectator. -/
@[expose] noncomputable def galSynchronizedWord (known : G → J → Matrix H H ℂ)
    (code : List (GalSynchronizedInstruction G)) : List (AdjointStep (J × H)) :=
  code.map (galInterpretSynchronized (fun g => select (known g)))

/-- The actual shared word acts on every selector slot by exactly its
own word, including when the slot is in coherent superposition. -/
theorem gal_synchronized_word_eval (O : Matrix H H ℂ) (known : G → J → Matrix H H ℂ)
    (code : List (GalSynchronizedInstruction G)) :
    evaluate (parallelOracle (J := J) O) (galSynchronizedWord known code) =
      select (fun j => evaluate O (code.map (galInterpretSynchronized (fun g => known g j)))) := by
  induction code with
  | nil => exact parallel_select_one.symm
  | cons op rest ih =>
    simp only [galSynchronizedWord, List.map_cons, evaluate] at ih ⊢
    rw [ih]
    cases op <;> simp only [galInterpretSynchronized, instructionMatrix, parallelOracle,
      parallel_select_adjoint, parallel_select_mul]

/-- Every opcode is consumed once. The resource account only uses the
actual word and therefore does not multiply queries by the slot count. -/
theorem gal_synchronized_word_resources (known : G → J → Matrix H H ℂ)
    (legal : ∀ g j, known g j ∈ Matrix.unitaryGroup H ℂ)
    (code : List (GalSynchronizedInstruction G)) (j : J) :
    let word := galSynchronizedWord known code
    let branch := code.map (galInterpretSynchronized (fun g => known g j))
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = adjointQueryCount branch ∧
      adjointGateCount word = adjointGateCount branch := by
  induction code with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | cons op rest ih =>
    rcases ih with ⟨h,q,g⟩
    cases op with
    | gate param =>
      refine ⟨(WellFormedAdjointCircuit.gate_cons_iff _ _).mpr ⟨select_unitary _ (legal param),h⟩,?_,?_⟩
      · simpa only [galSynchronizedWord, List.map_cons, galInterpretSynchronized, adjointQueryCount] using q
      · simpa only [galSynchronizedWord, List.map_cons, galInterpretSynchronized,
          adjointGateCount] using congrArg (fun n => n + 1) g
    | read =>
      refine ⟨(WellFormedAdjointCircuit.forward_cons_iff _).mpr h,?_,g⟩
      simpa only [galSynchronizedWord, List.map_cons, galInterpretSynchronized,
        adjointQueryCount] using congrArg (fun n => n + 1) q
    | unread =>
      refine ⟨(WellFormedAdjointCircuit.backward_cons_iff _).mpr h,?_,g⟩
      simpa only [galSynchronizedWord, List.map_cons, galInterpretSynchronized,
        adjointQueryCount] using congrArg (fun n => n + 1) q

/-- The five public positions of a routed load or material sandwich. -/
inductive GalLookupPosition where
  | finish
  | unroute
  | rotate
  | route
  | prepare
  deriving DecidableEq, Repr

/-- The instructions of one load or material stage, in product order. -/
@[expose] def galLookupSkeleton : List (GalSynchronizedInstruction GalLookupPosition) :=
  [.gate .finish, .gate .unroute, .unread, .gate .rotate, .read, .gate .route, .gate .prepare]

/-- On a reference branch, the raw query and its adjoint cancel.
Public observation preparation can be applied outside these pairs. -/
theorem gal_lookup_reference_cancels (O : Matrix H H ℂ)
    (unitary : O ∈ Matrix.unitaryGroup H ℂ) :
    evaluate O (galLookupSkeleton.map (galInterpretSynchronized (fun _ => 1))) = 1 := by
  simpa [galLookupSkeleton, galInterpretSynchronized, evaluate, instructionMatrix,
    ← Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp unitary)

/-- Labels for public gate positions in the layer tape. Material
indices count product positions, starting at the observation end. -/
inductive GalNeumannPosition where
  | observation
  | checkpoint (position : ℕ)
  | material (position : ℕ) (gate : GalLookupPosition)
  | load (gate : GalLookupPosition)
  deriving DecidableEq, Repr

/-- Emit a paired-query slot directly in front of its successor. -/
@[expose] def galPrependLookup (label : GalLookupPosition → G)
    (tail : List (GalSynchronizedInstruction G)) : List (GalSynchronizedInstruction G) :=
  .gate (label .finish) :: .gate (label .unroute) :: .unread :: .gate (label .rotate) ::
    .read :: .gate (label .route) :: .gate (label .prepare) :: tail

/-- The countdown emits every material pair and checkpoint exactly
once. The public position is a number and never a threaded closure. -/
@[expose] def galPrependMaterial : ℕ → List (GalSynchronizedInstruction GalNeumannPosition) →
    List (GalSynchronizedInstruction GalNeumannPosition)
  | 0, tail => tail
  | n+1, tail => galPrependMaterial n (galPrependLookup (.material n) (.gate (.checkpoint n) :: tail))

/-- The complete selector skeleton has an observation position,
one paid pair per material stage, and one final paid load pair. -/
@[expose] def galNeumannSkeleton (k : ℕ) : List (GalSynchronizedInstruction GalNeumannPosition) :=
  .gate .observation :: galPrependMaterial k (galPrependLookup .load [])

/-- Count actual source tokens in a single traversal without a
length scan or allocation of an intermediate array. -/
@[expose] def galSynchronizedCounts {A : Type} :
    List (GalSynchronizedInstruction A) → ℕ → ℕ → ℕ × ℕ
  | [], q, g => (q,g)
  | .gate _ :: rest, q, g => galSynchronizedCounts rest q (g+1)
  | .read :: rest, q, g
  | .unread :: rest, q, g => galSynchronizedCounts rest (q+1) g

private theorem gal_material_skeleton_counts (n : ℕ)
    (tail : List (GalSynchronizedInstruction GalNeumannPosition)) (q g : ℕ) :
    galSynchronizedCounts (galPrependMaterial n tail) q g =
      galSynchronizedCounts tail (q+2*n) (g+6*n) := by
  induction n generalizing q g tail with
  | zero => simp [galPrependMaterial]
  | succ n ih =>
    rw [galPrependMaterial, ih]
    simp only [galPrependLookup, galSynchronizedCounts]
    congr 1

/-- Layer query and macro counts refer to the flat tape actually
emitted, with the query count independent of the number of slots. -/
theorem gal_neumann_skeleton_counts (k : ℕ) :
    galSynchronizedCounts (galNeumannSkeleton k) 0 0 = (2*(k+1), 6*k+6) := by
  unfold galNeumannSkeleton
  rw [galSynchronizedCounts, gal_material_skeleton_counts]
  simp only [galPrependLookup, galSynchronizedCounts]
  congr 1 <;> omega

omit [Fintype H] [DecidableEq H] in
/-- The executable counter agrees with the query and gate counts of
the word interpreted at each selector slot. -/
theorem gal_synchronized_counts_eval (known : G → Matrix H H ℂ)
    (code : List (GalSynchronizedInstruction G)) (q g : ℕ) :
    galSynchronizedCounts code q g =
      (q + adjointQueryCount (code.map (galInterpretSynchronized known)),
        g + adjointGateCount (code.map (galInterpretSynchronized known))) := by
  induction code generalizing q g with
  | nil => simp [galSynchronizedCounts, adjointQueryCount, adjointGateCount]
  | cons op rest ih =>
    cases op <;>
      simp only [galSynchronizedCounts, ih, List.map_cons, galInterpretSynchronized,
        adjointQueryCount, adjointGateCount] <;> congr 1 <;> omega

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
