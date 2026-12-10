module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinLookupSandwich
public import Qatlib.Concepts.LocalMachine.LocalTransport.ControlledQueryCircuit
public import Qatlib.Foundations.PureStateMath.Tensor
import Mathlib.Tactic.NormNum

/-!
# Scratch restoration for controlled material-oracle words


The logical algorithm can use controlled XOR queries. This compiler
replaces each control query by two queries to the original table, with a
public copy between them. All control and counter registers are spectators
of the original query. The same scratch is reset after every replacement.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- A counter, a control bit, and the original query register. -/
abbrev GalLogicalQuerySpace (K I A D : Type) := K × (Bool × RoutedWordSpace I A D)

/-- One temporary answer word is available during controlled access. -/
abbrev GalScratchQuerySpace (K I A D : Type) := GalLogicalQuerySpace K I A D × (D → Bool)

instance galLogicalDecidableEq (K I A D : Type) [DecidableEq K] [DecidableEq I]
    [DecidableEq A] [Fintype D] : DecidableEq (GalLogicalQuerySpace K I A D) :=
  @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ (@instDecidableEqProd _ _ inferInstance
      (@instDecidableEqProd _ _ inferInstance Fintype.decidablePiFintype)) inferInstance))

instance galScratchDecidableEq (K I A D : Type) [DecidableEq K] [DecidableEq I]
    [DecidableEq A] [Fintype D] : DecidableEq (GalScratchQuerySpace K I A D) :=
  @instDecidableEqProd _ _ (galLogicalDecidableEq K I A D) Fintype.decidablePiFintype

private def logicalToggle {K I A D : Type} (table : A → D → Bool)
    (x : GalLogicalQuerySpace K I A D) : GalLogicalQuerySpace K I A D :=
  (x.1,x.2.1,if x.2.1 then galWordToggle table x.2.2 else x.2.2)

private theorem logicalToggle_involutive {K I A D : Type} (table : A → D → Bool) :
    Function.Involutive (logicalToggle (K := K) (I := I) table) := by
  intro x
  rcases x with ⟨k,c,p⟩
  cases c
  · rfl
  · exact congrArg (fun z => (k,true,z)) (galWordToggle_involutive table p)

/-- Query the original address and XOR the returned word into scratch.
This operation has no control on whether the unknown table is read. -/
@[expose] def galScratchToggle {K I A D : Type} (table : A → D → Bool)
    (x : GalScratchQuerySpace K I A D) : GalScratchQuerySpace K I A D :=
  (x.1,fun j => x.2 j ^^ table x.1.2.2.1.2.1 j)

private theorem galScratchToggle_involutive {K I A D : Type} (table : A → D → Bool) :
    Function.Involutive (galScratchToggle (K := K) (I := I) table) := by
  rintro ⟨x,scratch⟩
  change (x, fun j => (scratch j ^^ table x.2.2.1.2.1 j) ^^ table x.2.2.1.2.1 j) = (x,scratch)
  congr 1
  funext j
  cases scratch j <;> cases table x.2.2.1.2.1 j <;> rfl

/-- The scratch copy is public. It changes the logical answer bits
only on the true control branch. -/
@[expose] def galScratchCopy {K I A D : Type}
    (x : GalScratchQuerySpace K I A D) : GalScratchQuerySpace K I A D :=
  let ⟨⟨counter,c,⟨⟨i,a,w⟩,flag⟩⟩,scratch⟩ := x
  ((counter,c,((i,a,fun j => w j ^^ (c && scratch j)),flag)),scratch)

private theorem galScratchCopy_involutive {K I A D : Type} :
    Function.Involutive (@galScratchCopy K I A D) := by
  rintro ⟨⟨counter,c,⟨⟨i,a,w⟩,flag⟩⟩,scratch⟩
  have h : (fun j => (w j ^^ (c && scratch j)) ^^ (c && scratch j)) = w := by
    funext j
    cases w j <;> cases (c && scratch j) <;> rfl
  change ((counter,c,((i,a,fun j => (w j ^^ (c && scratch j)) ^^ (c && scratch j)),flag)),scratch) = _
  rw [h]

/-- The counter is a spectator of the original controlled-copy macro. -/
@[expose] def galScratchCopyLayout (K I A D : Type) :
    GalScratchQuerySpace K I A D ≃ ControlledRoutedWordSpace (K × I) A D where
  toFun x :=
    let ⟨⟨counter,c,⟨⟨i,a,w⟩,flag⟩⟩,scratch⟩ := x
    (((c,(counter,i),w),a,scratch),flag)
  invFun x :=
    let ⟨⟨⟨c,⟨counter,i⟩,w⟩,a,scratch⟩,flag⟩ := x
    ((counter,c,((i,a,w),flag)),scratch)
  left_inv := by rintro ⟨⟨counter,c,⟨⟨i,a,w⟩,flag⟩⟩,scratch⟩; rfl
  right_inv := by rintro ⟨⟨⟨c,⟨counter,i⟩,w⟩,a,scratch⟩,flag⟩; rfl

/-- The copy used after lowering is exactly the macro implemented by
the elementary controlled-copy stream. -/
theorem gal_scratch_copy_layout (K I A D : Type) (x : GalScratchQuerySpace K I A D) :
    galScratchCopyLayout K I A D (galScratchCopy x) =
      galWordControlledCopy (galScratchCopyLayout K I A D x) := by
  rcases x with ⟨⟨counter,c,⟨⟨i,a,w⟩,flag⟩⟩,scratch⟩
  rfl

/-- The only input-dependent matrix allowed after lowering. -/
@[expose] noncomputable def galScratchOracle {K I A D : Type}
    [DecidableEq K] [DecidableEq I] [DecidableEq A] [Fintype D] (table : A → D → Bool) :
    Matrix (GalScratchQuerySpace K I A D) (GalScratchQuerySpace K I A D) ℂ :=
  permMatrix (galScratchToggle table)

/-- The original, uniform word for one controlled query. -/
@[expose] noncomputable def galScratchControlledWord {K I A D : Type}
    [DecidableEq K] [DecidableEq I] [DecidableEq A] [Fintype D] :
    List (AdjointStep (GalScratchQuerySpace K I A D)) :=
  [.backward,.gate (permMatrix galScratchCopy),.forward]

private theorem scratch_controlled_legal {K I A D : Type}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] :
    WellFormedAdjointCircuit (galScratchControlledWord (K := K) (I := I) (A := A) (D := D)) := by
  intro V hV
  simp only [galScratchControlledWord,List.mem_cons,List.mem_nil_iff,or_false] at hV
  rcases hV with h | h | h
  · cases h
  · cases h
    exact permMatrix_unitary galScratchCopy_involutive
  · cases h

variable {K I A D : Type}
  [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

/-- Add scratch initialized to all zeros, retaining the entire logical state. -/
@[expose] def galScratchSeed :
    GalLogicalQuerySpace K I A D ↪ GalScratchQuerySpace K I A D :=
  ⟨fun x => (x,fun _ => false),fun _ _ h => congrArg Prod.fst h⟩

/-- The clean-input frame for the physical word. -/
@[expose] noncomputable def galScratchFrame :
    Matrix (GalScratchQuerySpace K I A D) (GalLogicalQuerySpace K I A D) ℂ :=
  adaptiveCoordinateMatrix galScratchSeed

private theorem scratch_eval_basis (table : A → D → Bool) (x : GalLogicalQuerySpace K I A D) :
    ApplyGate (evaluate (galScratchOracle table) galScratchControlledWord)
      (Qatlib.Foundations.PureStateMath.Ket (galScratchSeed x)) =
      Qatlib.Foundations.PureStateMath.Ket (galScratchSeed (logicalToggle table x)) := by
  have hτ := galScratchToggle_involutive (K := K) (I := I) table
  have e : evaluate (galScratchOracle (K := K) (I := I) table) galScratchControlledWord =
      permMatrix (galScratchToggle table) * (permMatrix galScratchCopy * permMatrix (galScratchToggle table)) := by
    simp only [galScratchOracle,galScratchControlledWord,evaluate,instructionMatrix,Matrix.mul_one,
      permMatrix_conjTranspose hτ]
  rw [e,applyGate_mul,applyGate_mul,applyGate_permMatrix_ket hτ,
    applyGate_permMatrix_ket galScratchCopy_involutive,applyGate_permMatrix_ket hτ]
  congr 1
  rcases x with ⟨counter,c,⟨⟨i,a,w⟩,flag⟩⟩
  change galScratchToggle table
    (galScratchCopy (galScratchToggle table ((counter,c,((i,a,w),flag)),fun _ => false))) =
    (logicalToggle table (counter,c,((i,a,w),flag)),fun _ => false)
  cases c <;> simp [galScratchToggle,galScratchCopy,logicalToggle,galWordToggle]

omit [Fintype K] [Fintype I] [Fintype A] [DecidableEq D] in
private theorem scratch_frame_entry (x : GalScratchQuerySpace K I A D)
    (j : GalLogicalQuerySpace K I A D) :
    galScratchFrame x j = if x = galScratchSeed j then 1 else 0 := by
  change (if galScratchSeed j = x then (1 : ℂ) else 0) = _
  by_cases h : x = galScratchSeed j
  · simp only [ite_eq_left h,ite_eq_left h.symm]
  · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]

/-- The clean-input frame appends a single all-zero answer word without
changing any logical amplitude. -/
theorem gal_scratch_frame_tensor (ψ : QState (GalLogicalQuerySpace K I A D)) :
    galScratchFrame *ᵥ ψ = TensorState ψ (Qatlib.Foundations.PureStateMath.Ket (fun _ : D => false)) := by
  funext x
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single x.1]
  · by_cases h : x.2 = (fun _ => false)
    · have e : x = galScratchSeed x.1 := Prod.ext rfl h
      simp only [scratch_frame_entry,ite_eq_left e,one_mul,TensorState,
        Qatlib.Foundations.PureStateMath.Ket,ite_eq_left h,mul_one]
    · have e : x ≠ galScratchSeed x.1 := fun he => h (congrArg Prod.snd he)
      simp only [scratch_frame_entry,ite_eq_right e,zero_mul,TensorState,
        Qatlib.Foundations.PureStateMath.Ket,ite_eq_right h,mul_zero]
  · intro r _ hr
    have h : x ≠ galScratchSeed r := fun e => hr (congrArg Prod.fst e).symm
    simp only [scratch_frame_entry,ite_eq_right h,zero_mul]
  · simp

private theorem scratch_mul_column (U : Matrix (GalScratchQuerySpace K I A D)
    (GalScratchQuerySpace K I A D) ℂ) (x : GalScratchQuerySpace K I A D)
    (j : GalLogicalQuerySpace K I A D) :
    (U * galScratchFrame (K := K) (I := I) (A := A) (D := D)) x j = U x (galScratchSeed j) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (galScratchSeed j)]
  · simp [scratch_frame_entry]
  · intro r _ hr
    simp only [scratch_frame_entry,ite_eq_right hr,mul_zero]
  · simp

private theorem scratch_column_mul (U : Matrix (GalLogicalQuerySpace K I A D)
    (GalLogicalQuerySpace K I A D) ℂ) (x : GalScratchQuerySpace K I A D)
    (j : GalLogicalQuerySpace K I A D) :
    (galScratchFrame (K := K) (I := I) (A := A) (D := D) * U) x j =
      if x.2 = (fun _ => false) then U x.1 j else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single x.1]
  · by_cases h : x.2 = (fun _ => false)
    · have e : x = galScratchSeed x.1 := Prod.ext rfl h
      simp only [scratch_frame_entry,ite_eq_left e,ite_eq_left h,one_mul]
    · have e : x ≠ galScratchSeed x.1 := fun he => h (congrArg Prod.snd he)
      simp only [scratch_frame_entry,ite_eq_right e,ite_eq_right h,zero_mul]
  · intro r _ hr
    have h : x ≠ galScratchSeed r := fun e => hr (congrArg Prod.fst e).symm
    simp only [scratch_frame_entry,ite_eq_right h,zero_mul]
  · simp

private theorem scratch_gate_frame (U : Matrix (GalLogicalQuerySpace K I A D)
    (GalLogicalQuerySpace K I A D) ℂ) :
    TensorGate U (1 : Matrix (D → Bool) (D → Bool) ℂ) * galScratchFrame (K := K) (I := I) (A := A) (D := D) =
      galScratchFrame (K := K) (I := I) (A := A) (D := D) * U := by
  ext x j
  rw [scratch_mul_column,scratch_column_mul]
  change U x.1 j * (1 : Matrix (D → Bool) (D → Bool) ℂ) x.2 (fun _ => false) = _
  by_cases h : x.2 = (fun _ => false) <;> simp [Matrix.one_apply,h]

private theorem scratch_oracle_frame (table : A → D → Bool) :
    evaluate (galScratchOracle (K := K) (I := I) table) galScratchControlledWord * galScratchFrame =
      galScratchFrame * permMatrix (logicalToggle table) := by
  ext x j
  rw [scratch_mul_column,scratch_column_mul]
  have h := congrFun (scratch_eval_basis table j) x
  rw [show ApplyGate (evaluate (galScratchOracle table) galScratchControlledWord)
      (Qatlib.Foundations.PureStateMath.Ket (galScratchSeed j)) x =
      (evaluate (galScratchOracle table) galScratchControlledWord) x (galScratchSeed j) by
        exact mulVec_ket_apply _ _ _] at h
  rw [h]
  change (if x = galScratchSeed (logicalToggle table j) then (1 : ℂ) else 0) = _
  unfold permMatrix
  simp only [Matrix.of_apply]
  by_cases hc : x.2 = (fun _ => false)
  · have e : x = galScratchSeed (logicalToggle table j) ↔ x.1 = logicalToggle table j :=
      ⟨congrArg Prod.fst,fun b => Prod.ext b hc⟩
    simp only [hc,ite_true,e]
  · have no : x ≠ galScratchSeed (logicalToggle table j) := fun e => hc (congrArg Prod.snd e)
    simp only [ite_eq_right hc,ite_eq_right no]

omit [Fintype K] [Fintype I] [Fintype A] [DecidableEq D] in
private theorem gal_logical_controlled_is_counter_oracle (table : A → D → Bool) :
    permMatrix (logicalToggle (K := K) (I := I) table) =
      TensorGate (1 : Matrix K K ℂ) (controlOracle (galWordOracle (I := I) table)) := by
  ext ⟨k,c,x⟩ ⟨l,b,y⟩
  cases c <;> cases b <;> by_cases e : k = l <;>
    simp [logicalToggle,permMatrix,TensorGate,controlOracle,select,galWordOracle,Matrix.one_apply,e]

/-- The compiler emits an actual scratch query word for either control
query instruction and lifts each known gate on the clean scratch bank. -/
@[expose] noncomputable def galLowerControlWord :
    List (AdjointStep (GalLogicalQuerySpace K I A D)) →
      List (AdjointStep (GalScratchQuerySpace K I A D))
  | [] => []
  | .gate V :: vs => .gate (TensorGate V 1) :: galLowerControlWord vs
  | .forward :: vs => galScratchControlledWord ++ galLowerControlWord vs
  | .backward :: vs => galScratchControlledWord ++ galLowerControlWord vs

set_option maxHeartbeats 1000000 in
/-- The paid implementation acts identically on the logical state,
proves clean scratch restoration at every instruction and charges the
literal number of original query tokens. -/
theorem gal_lower_control_correct (table : A → D → Bool)
    (word : List (AdjointStep (GalLogicalQuerySpace K I A D)))
    (legal : WellFormedAdjointCircuit word) :
    let code := galLowerControlWord word
    WellFormedAdjointCircuit code ∧ adjointQueryCount code = 2 * adjointQueryCount word ∧
      adjointGateCount code = adjointGateCount word + adjointQueryCount word ∧
      evaluate (galScratchOracle table) code * galScratchFrame =
        galScratchFrame * evaluate
          (TensorGate (1 : Matrix K K ℂ) (controlOracle (galWordOracle (I := I) table))) word := by
  rw [← gal_logical_controlled_is_counter_oracle]
  induction word with
  | nil =>
    refine ⟨by simp [galLowerControlWord,WellFormedAdjointCircuit],rfl,rfl,?_⟩
    let E : Matrix (GalScratchQuerySpace K I A D) (GalLogicalQuerySpace K I A D) ℂ := galScratchFrame
    change (1 : Matrix (GalScratchQuerySpace K I A D) (GalScratchQuerySpace K I A D) ℂ) * E =
      E * (1 : Matrix (GalLogicalQuerySpace K I A D) (GalLogicalQuerySpace K I A D) ℂ)
    rw [Matrix.one_mul,Matrix.mul_one]
  | cons step tail ih =>
    have ht : WellFormedAdjointCircuit tail := fun _ hg => legal _ (List.mem_cons_of_mem _ hg)
    obtain ⟨tailLegal,tailQuery,tailGate,tailFrame⟩ := ih ht
    cases step with
    | gate V =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro W hW
        simp only [galLowerControlWord,List.mem_cons] at hW
        rcases hW with h | h
        · cases h
          exact tensorGate_unitary (legal V (List.mem_cons_self ..)) (Submonoid.one_mem _)
        · exact tailLegal _ h
      · simpa only [galLowerControlWord,adjointQueryCount] using tailQuery
      · simp only [galLowerControlWord,adjointGateCount,adjointQueryCount]
        omega
      · simp only [galLowerControlWord,evaluate,instructionMatrix]
        rw [Matrix.mul_assoc,tailFrame,← Matrix.mul_assoc, scratch_gate_frame,Matrix.mul_assoc]
    | forward =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro W hW
        rcases List.mem_append.mp hW with a | b
        · exact scratch_controlled_legal _ a
        · exact tailLegal _ b
      · simp only [galLowerControlWord,adjointQueryCount_append,adjointQueryCount]
        change 2 + adjointQueryCount (galLowerControlWord tail) = _
        omega
      · simp only [galLowerControlWord,adjointGateCount_append,adjointGateCount,adjointQueryCount]
        change 1 + adjointGateCount (galLowerControlWord tail) = _
        omega
      · simp only [galLowerControlWord,evaluate_append,evaluate,instructionMatrix]
        rw [Matrix.mul_assoc,tailFrame,← Matrix.mul_assoc,scratch_oracle_frame,Matrix.mul_assoc]
    | backward =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro W hW
        rcases List.mem_append.mp hW with a | b
        · exact scratch_controlled_legal _ a
        · exact tailLegal _ b
      · simp only [galLowerControlWord,adjointQueryCount_append,adjointQueryCount]
        change 2 + adjointQueryCount (galLowerControlWord tail) = _
        omega
      · simp only [galLowerControlWord,adjointGateCount_append,adjointGateCount,adjointQueryCount]
        change 1 + adjointGateCount (galLowerControlWord tail) = _
        omega
      · simp only [galLowerControlWord,evaluate_append,evaluate,instructionMatrix,
          permMatrix_conjTranspose (logicalToggle_involutive table)]
        rw [Matrix.mul_assoc,tailFrame,← Matrix.mul_assoc,scratch_oracle_frame,Matrix.mul_assoc]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
