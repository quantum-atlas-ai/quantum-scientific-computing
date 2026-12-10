module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNativeCopy
public import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection

/-!
# Width-indexed seed reflection word


Emit the zero-state reflection on the data wires with a clean
conjunction register. Each prefix step prepends a constant-size word.
The gate alphabet stores wire indices and fixed opcodes.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Fixed one- and two-wire operations used by the seed reflection. -/
inductive GalReflectionOpcode (n : ℕ) where
  | flip (wire : Fin n)
  | phasePi (wire : Fin n)
  | copy (gate : GalCopyGate n)
  | adjointCopy (gate : GalCopyGate n)
  deriving DecidableEq, Repr

/-- Interpret fixed reflection opcodes as physical wire gates. -/
@[expose] noncomputable def galReflectionOpcodeMatrix {n : ℕ} :
    GalReflectionOpcode n → ReflectionGate n
  | .flip w => .inl (w,PauliX)
  | .phasePi w => .inl (w,Rz Real.pi)
  | .copy g => galCopyGateMatrix g
  | .adjointCopy g => reflectionGateAdjoint (galCopyGateMatrix g)

/-- Prepend one bit flip per selected data wire, in increasing order. -/
@[expose] def galReflectionFlips (n : ℕ) :
    (k : ℕ) → k ≤ n → List (GalReflectionOpcode (n+(n-1))) →
      List (GalReflectionOpcode (n+(n-1)))
  | 0, _, tail => tail
  | k+1, hk, tail => galReflectionFlips n k (Nat.le_of_succ_le hk)
    (.flip (reflectionDataWire n ⟨k,Nat.lt_of_succ_le hk⟩) :: tail)

private theorem gal_reflection_flips_eq (n k : ℕ) (hk : k ≤ n)
    (tail : List (GalReflectionOpcode (n+(n-1)))) :
    (galReflectionFlips n k hk tail).map galReflectionOpcodeMatrix =
      reflectionFlipPrefix n k ++ tail.map galReflectionOpcodeMatrix := by
  induction k generalizing tail with
  | zero => rfl
  | succ k ih =>
    rw [galReflectionFlips, ih, reflectionFlipPrefix, dite_eq_left (Nat.lt_of_succ_le hk),
      List.append_assoc]
    rfl

/-- The concrete fifteen-gate stage computing a prefix conjunction. -/
@[expose] def galReflectionAndStep (n : ℕ) (i : Fin (n-1)) : List (GalCopyGate (n+(n-1))) :=
  if h : i.val = 0 then
    galPrependToffoli (reflectionDataWire n ⟨0,by omega⟩)
      (reflectionDataWire n ⟨1,by omega⟩) (reflectionWorkWire n i) []
  else
    galPrependToffoli (reflectionDataWire n ⟨i.val+1,by omega⟩)
      (reflectionWorkWire n ⟨i.val-1,by omega⟩) (reflectionWorkWire n i) []

private theorem gal_reflection_and_step_eq (n : ℕ) (i : Fin (n-1)) :
    (galReflectionAndStep n i).map galCopyGateMatrix = localAndStage n i := by
  unfold galReflectionAndStep localAndStage
  split_ifs <;> rfl

/-- Emit the conjunction stages without appending accumulated prefixes. -/
@[expose] def galReflectionAnd (n : ℕ) :
    (k : ℕ) → k ≤ n-1 → List (GalCopyGate (n+(n-1))) → List (GalCopyGate (n+(n-1)))
  | 0, _, tail => tail
  | k+1, hk, tail => galReflectionAnd n k (Nat.le_of_succ_le hk)
    (galReflectionAndStep n ⟨k,Nat.lt_of_succ_le hk⟩ ++ tail)

private theorem gal_reflection_and_eq (n k : ℕ) (hk : k ≤ n-1)
    (tail : List (GalCopyGate (n+(n-1)))) :
    (galReflectionAnd n k hk tail).map galCopyGateMatrix =
      localAndPrefix n k ++ tail.map galCopyGateMatrix := by
  induction k generalizing tail with
  | zero => rfl
  | succ k ih =>
    rw [galReflectionAnd, ih, localAndPrefix, dite_eq_left (Nat.lt_of_succ_le hk),
      List.map_append, gal_reflection_and_step_eq, List.append_assoc]

/-- Build the executable reflection word. The reverse traversal emits
the fixed inverse gates and restores each work wire. -/
@[expose] def galNativeZeroReflection (n : ℕ) : List (GalReflectionOpcode (n+(n-1))) :=
  if h0 : n = 0 then [] else if h1 : n = 1 then
    [.phasePi (reflectionDataWire n ⟨0,by omega⟩)]
  else
    let conj := galReflectionAnd n (n-1) le_rfl []
    galReflectionFlips n n le_rfl
      (conj.map .copy ++ [.phasePi (reflectionWorkWire n ⟨n-2,by omega⟩)] ++
      conj.reverse.map .adjointCopy ++ galReflectionFlips n n le_rfl
        [.flip (reflectionWorkWire n ⟨0,by omega⟩),
          .phasePi (reflectionWorkWire n ⟨0,by omega⟩), .flip (reflectionWorkWire n ⟨0,by omega⟩)])

/-- The executable low-level word projects exactly to the locked
clean-work reflection program, including the zero- and one-wire cases. -/
theorem gal_native_zero_reflection_eq (n : ℕ) :
    (galNativeZeroReflection n).map galReflectionOpcodeMatrix = localZeroReflectionSteps n := by
  by_cases h0 : n = 0
  · simp [galNativeZeroReflection,localZeroReflectionSteps,h0]
  by_cases h1 : n = 1
  · simp [galNativeZeroReflection,localZeroReflectionSteps,h1,galReflectionOpcodeMatrix]
  simp only [galNativeZeroReflection,localZeroReflectionSteps,dite_eq_right h0,dite_eq_right h1]
  have conj : (galReflectionAnd n (n-1) le_rfl []).map galCopyGateMatrix = localAndSteps n := by
    simp [gal_reflection_and_eq,localAndSteps]
  simp only [gal_reflection_flips_eq, reflectionDataFlips, List.map_append, List.map_cons,
    List.map_nil, List.map_map, List.map_reverse, galReflectionOpcodeMatrix]
  rw [← conj]
  simp only [reflectionAdjoint, List.map_reverse, List.map_map, Function.comp_def,
    galReflectionOpcodeMatrix, List.append_assoc]

/-- The actually emitted gates implement the seed reflection on
every clean input and have the exact gate count in the allocated
`n + (n-1)` wire space. -/
theorem gal_native_zero_reflection_resources (n : ℕ) (ψ : QState (Reg n)) :
    let code := galNativeZeroReflection n
    let gates := code.map galReflectionOpcodeMatrix
    reflectionLegal gates ∧ code.length = localReflectionCost n ∧
      Run (1 : Matrix (Reg (n+(n-1))) (Reg (n+(n-1))) ℂ)
        (reflectionCompile gates) (reflectionEmbed n ψ) =
        reflectionEmbed n (ApplyGate (ReflectionAbout (outerProduct (Ket (fun _ : Fin n => false)))) ψ) := by
  obtain ⟨legal,_,len,run⟩ := local_zero_reflection_clean_semantics_and_cost n
  dsimp only
  rw [gal_native_zero_reflection_eq]
  have count := (congrArg List.length (gal_native_zero_reflection_eq n)).trans len
  rw [List.length_map] at count
  exact ⟨legal,count,run ψ⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
