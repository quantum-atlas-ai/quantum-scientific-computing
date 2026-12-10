module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinRawJointCounter
public import Qatlib.Concepts.QftPreparation.LocalQFTImplementation

/-!
# Elementary Fourier bookends for the scheduled counter


The scheduled grid is exactly a binary register. Emit its Fourier word
from the wire count, and leave an arbitrary spectator register unchanged.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Build the first `k` rows in front of the continuation. The append
visits only the current row and the next iteration retains the suffix. -/
@[expose] def galFourierRows (n : ℕ) :
    (k : ℕ) → k ≤ n → List (LocalQFTGate n) → List (LocalQFTGate n)
  | 0, _, tail => tail
  | k+1, hk, tail =>
    galFourierRows n k (Nat.le_of_succ_le hk)
      (localQFTRow n k (Nat.lt_of_succ_le hk) ++ tail)

private theorem gal_fourier_rows_eq (n k : ℕ) (hk : k ≤ n) (tail : List (LocalQFTGate n)) :
    galFourierRows n k hk tail = localQFTRows n k ++ tail := by
  induction k generalizing tail with
  | zero => rfl
  | succ k ih =>
    rw [galFourierRows, ih, localQFTRows_succ n k (Nat.lt_of_succ_le hk), List.append_assoc]

/-- Emit the swaps of the first `k` outer wire pairs. -/
@[expose] def galFourierSwaps (n : ℕ) :
    (k : ℕ) → k ≤ n/2 → List (LocalQFTGate n) → List (LocalQFTGate n)
  | 0, _, tail => tail
  | k+1, hk, tail =>
    galFourierSwaps n k (Nat.le_of_succ_le hk)
      (.swap ⟨k, by omega⟩ ⟨n-1-k, by omega⟩ :: tail)

private theorem gal_fourier_swaps_eq (n k : ℕ) (hk : k ≤ n/2) (tail : List (LocalQFTGate n)) :
    galFourierSwaps n k hk tail = localQFTSwapPrefix n k ++ tail := by
  induction k generalizing tail with
  | zero => rfl
  | succ k ih =>
    rw [galFourierSwaps, ih, localQFTSwapPrefix_succ n k hk, List.append_assoc]
    rfl

/-- Fourier instructions in execution order, with no append of an
already constructed prefix. Select the adjoint by reversing the word
and negating each dyadic phase in one traversal. -/
@[expose] def galFourierCode (n : ℕ) (inverse : Bool) : List (LocalQFTGate n) :=
  let forward := galFourierRows n n le_rfl (galFourierSwaps n (n/2) le_rfl [])
  if inverse then forward.foldl (fun tail gate => localGateAdjoint gate :: tail) [] else forward

private theorem gal_fold_adjoint {n : ℕ} (xs tail : List (LocalQFTGate n)) :
    xs.foldl (fun acc gate => localGateAdjoint gate :: acc) tail =
      xs.reverse.map localGateAdjoint ++ tail := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.append_assoc]
    rfl

/-- The emitted word is the local Fourier program, or
its exact reverse adjoint, on the binary counter wires. -/
theorem gal_fourier_code_eq (n : ℕ) (inverse : Bool) :
    galFourierCode n inverse =
      if inverse then localProgramAdjoint (localQFT n) else localQFT n := by
  unfold galFourierCode
  rw [gal_fourier_rows_eq, gal_fourier_swaps_eq, List.append_nil]
  dsimp only
  rw [gal_fold_adjoint]
  cases inverse <;> simp [localQFT, localQFTSwaps, localProgramAdjoint, List.map_reverse]

/-- Number and semantics of the literal operations used for each of
the two Fourier bookends of a scheduled Galerkin counter. -/
theorem gal_fourier_code_semantics (n : ℕ) (inverse : Bool) :
    let F := relabelGate (bitVecEquiv n).symm (QFTMatrix (2^n))
    localProgramMatrix (galFourierCode n inverse) = (if inverse then Fᴴ else F) ∧
      (galFourierCode n inverse).length = n+n*(n-1)/2+n/2 := by
  have ⟨a,b,c⟩ := localQFT_class_counts n
  have len : (localQFT n).length = n+n*(n-1)/2+n/2 := by
    rw [length_eq_countP_add, a,b,c]
  rw [gal_fourier_code_eq]
  cases inverse
  · exact ⟨(localQFT_exact_positive_matrix n).1,len⟩
  · exact ⟨(localQFT_exact_positive_matrix n).2, by
      simpa [localProgramAdjoint] using len⟩

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Interpret a local instruction on the binary counter, with the
work and raw lookup registers as spectators. -/
@[expose] noncomputable def galCounterFourierStep {n : ℕ} (g : LocalQFTGate n) :
    AdjointStep (Fin (2^n) × H) :=
  .gate (TensorGate (relabelGate (bitVecEquiv n) (localGateMatrix g)) (1 : Matrix H H ℂ))

/-- Translate the execution order to the product convention of the
actual raw counter word. -/
@[expose] noncomputable def galCounterFourierWord (n : ℕ) (inverse : Bool) :
    List (AdjointStep (Fin (2^n) × H)) :=
  (galFourierCode n inverse).reverse.map galCounterFourierStep

private theorem gal_counter_fourier_eval (n : ℕ) (gates : List (LocalQFTGate n))
    (oracle : Matrix (Fin (2^n) × H) (Fin (2^n) × H) ℂ) :
    evaluate oracle (gates.reverse.map galCounterFourierStep) =
      TensorGate (relabelGate (bitVecEquiv n) (localProgramMatrix gates)) (1 : Matrix H H ℂ) := by
  induction gates with
  | nil => simp [evaluate, tensorGate_one, relabelGate, Matrix.submatrix_one_equiv]
  | cons gate rest ih =>
    rw [List.reverse_cons, List.map_append, evaluate_append, ih]
    simp only [List.map_singleton, galCounterFourierStep, evaluate, instructionMatrix,
      Matrix.mul_one, localProgramMatrix_cons, relabelGate_mul, tensorGate_mul]

/-- The counter-local word has exactly the physical Fourier macro's
matrix, including the unchanged query workspace. -/
theorem gal_counter_fourier_word (n : ℕ) (inverse : Bool)
    (oracle : Matrix (Fin (2^n) × H) (Fin (2^n) × H) ℂ) :
    evaluate oracle (galCounterFourierWord n inverse) =
      TensorGate (if inverse then (QFTMatrix (2^n))ᴴ else QFTMatrix (2^n))
        (1 : Matrix H H ℂ) := by
  rw [galCounterFourierWord, gal_counter_fourier_eval, (gal_fourier_code_semantics n inverse).1]
  cases inverse <;> simp [relabelGate, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Matrix.conjTranspose_submatrix, Function.comp_def] <;> rfl

omit [Fintype H] in
private theorem gal_counter_fourier_counts (n : ℕ) (gates : List (LocalQFTGate n)) :
    adjointQueryCount (H := Fin (2^n) × H) (gates.map galCounterFourierStep) = 0 ∧
      adjointGateCount (H := Fin (2^n) × H) (gates.map galCounterFourierStep) = gates.length := by
  induction gates with
  | nil => exact ⟨rfl,rfl⟩
  | cons gate rest ih =>
    simp [galCounterFourierStep, adjointQueryCount, adjointGateCount, ih]

omit [Fintype H] in
/-- Physical Fourier compilation adds no oracle calls and charges
every emitted instruction. -/
theorem gal_counter_fourier_resources (n : ℕ) (inverse : Bool) :
    adjointQueryCount (H := Fin (2^n) × H) (galCounterFourierWord n inverse) = 0 ∧
    adjointGateCount (H := Fin (2^n) × H) (galCounterFourierWord n inverse) =
      n+n*(n-1)/2+n/2 := by
  unfold galCounterFourierWord
  obtain ⟨q,g⟩ := gal_counter_fourier_counts (H := H) n (galFourierCode n inverse).reverse
  exact ⟨q,g.trans (List.length_reverse.trans (gal_fourier_code_semantics n inverse).2)⟩

/-- Emit threshold blocks in adjoint-word order. A threshold label
stores its public cutoff, and `none` stands for one subroutine call. -/
@[expose] def galThresholdSchedule : ℕ → ℕ → List (Option ℕ) → List (Option ℕ)
  | 0, _, tail => tail
  | n+1, k, tail =>
      galThresholdSchedule n (k+1) (some k :: none :: some k :: tail)

private theorem gal_threshold_schedule_last (n k : ℕ) (tail : List (Option ℕ)) :
    galThresholdSchedule (n+1) k tail =
      some (k+n) :: none :: some (k+n) :: galThresholdSchedule n k tail := by
  induction n generalizing k tail with
  | zero => rfl
  | succ n ih =>
    rw [galThresholdSchedule, ih (k+1)]
    simp only [galThresholdSchedule, Nat.succ_add, Nat.add_succ]

variable {T : Type} [DecidableEq T]

private noncomputable def galThresholdStep (M : ℕ) :
    Option ℕ → AdjointStep (Fin M × (Bool × T))
  | some k => .gate (permMatrix (phaseThresholdFlip M k))
  | none => .forward

private theorem gal_threshold_schedule_compile (M n : ℕ) :
    (galThresholdSchedule n 0 []).map (galThresholdStep (T := T) M) =
      phaseCompileCircuit (phaseThresholdLoop (I := T) M n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gal_threshold_schedule_last, Nat.zero_add, phaseThresholdLoop]
    simp only [List.map_cons, ih, phaseCompileCircuit, List.reverse_append,
      phaseThresholdBlock, List.map_append]
    rfl

variable {I A D : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype D] [DecidableEq D]

noncomputable def galCounterMiddle (n : ℕ)
    (prep : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) : List (AdjointStep (GalRawCounter (2^n) I A D)) :=
  substituteAdjointCircuit (TokenPreservingAmplitudeEstimation.body (2^n) prep seed marked)
    ((galThresholdSchedule (2^n-1) 0 []).map (galThresholdStep (2^n)))

private theorem gal_raw_counter_split (n : ℕ) (prep : List (AdjointStep (RoutedWordSpace I A D)))
    (seed : RoutedWordSpace I A D) (marked : Finset (RoutedWordSpace I A D)) :
    galRawCounterWord (2^n) prep seed marked =
      [.gate (TensorGate (QFTMatrix (2^n))ᴴ (1 : Matrix (Bool × RoutedWordSpace I A D) _ ℂ))] ++
      galCounterMiddle n prep seed marked ++
      [.gate (TensorGate (QFTMatrix (2^n)) (1 : Matrix (Bool × RoutedWordSpace I A D) _ ℂ))] ++
      TokenPreservingAmplitudeEstimation.initWord (2^n) prep := by
  simp [galRawCounterWord, TokenPreservingAmplitudeEstimation.instructions,
    TokenPreservingAmplitudeEstimation.qpeWord, TokenPreservingAmplitudeEstimation.outer,
    countedPhaseCircuit, gal_threshold_schedule_compile, phaseCompileCircuit, phaseForwardStep, galCounterMiddle,
    substituteAdjointCircuit, List.reverse_append, List.append_assoc]

/-- The raw counter with both Fourier operations replaced by their
literal local words. The original threshold and state-preparation
instructions between the bookends retain their existing semantics. -/
@[expose] noncomputable def galFourierCounterWord (n : ℕ)
    (prep : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) : List (AdjointStep (GalRawCounter (2^n) I A D)) :=
  galCounterFourierWord n true ++ galCounterMiddle n prep seed marked ++
    galCounterFourierWord n false ++ TokenPreservingAmplitudeEstimation.initWord (2^n) prep

/-- Only the two Fourier bookends are refined. Original queries,
counter labels, and every measured Born event are preserved. -/
theorem gal_fourier_counter_eval (n : ℕ) (prep : List (AdjointStep (RoutedWordSpace I A D)))
    (seed : RoutedWordSpace I A D) (marked : Finset (RoutedWordSpace I A D))
    (oracle : Matrix (GalRawCounter (2^n) I A D) (GalRawCounter (2^n) I A D) ℂ) :
    evaluate oracle (galFourierCounterWord n prep seed marked) =
      evaluate oracle (galRawCounterWord (2^n) prep seed marked) := by
  rw [gal_raw_counter_split, galFourierCounterWord]
  simp only [evaluate_append, gal_counter_fourier_word, Bool.false_eq_true, ite_true,
    ite_false, evaluate, instructionMatrix, Matrix.mul_one]

/-- Count the original counter queries and both actual local Fourier
words. The latter replace precisely the two Fourier matrix entries in
the previous public-operation account. -/
theorem gal_fourier_counter_resources (n : ℕ) (prep : List (AdjointStep (RoutedWordSpace I A D)))
    (seed : RoutedWordSpace I A D) (marked : Finset (RoutedWordSpace I A D))
    (legal : WellFormedAdjointCircuit prep) :
    let M := 2^n
    let F := n+n*(n-1)/2+n/2
    let word := galFourierCounterWord n prep seed marked
    adjointQueryCount word = (2*M-1)*adjointQueryCount prep ∧
    adjointGateCount word = (2*M-1)*adjointGateCount prep + 4*(M-1) + 2*F := by
  obtain ⟨_,q,g⟩ := gal_raw_counter_resources (2^n) (by positivity) prep seed marked legal
  rw [gal_raw_counter_split n] at q g
  have ⟨iq,ig⟩ := gal_counter_fourier_resources (H := Bool × RoutedWordSpace I A D) n true
  have ⟨fq,fg⟩ := gal_counter_fourier_resources (H := Bool × RoutedWordSpace I A D) n false
  dsimp only
  unfold galFourierCounterWord
  simp only [adjointQueryCount_append, adjointQueryCount, adjointGateCount_append, adjointGateCount]
    at q g ⊢
  constructor
  · rw [iq,fq]
    exact q
  · rw [ig,fg]
    omega

/-- Replace both Fourier macros when the numerical grid has exactly
the supplied binary width. Other grids retain the original counter. -/
@[expose] noncomputable def galRefinedCounterWord (grid bits : ℕ)
    (prep : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) : List (AdjointStep (GalRawCounter grid I A D)) :=
  if eq : 2^bits = grid then eq ▸ galFourierCounterWord bits prep seed marked
  else galRawCounterWord grid prep seed marked

/-- Both Fourier operations are charged at the width used by the
actual binary code on a matching grid. -/
@[expose] def galCounterFourierCost (grid bits : ℕ) : ℕ :=
  if 2^bits = grid then 2*(bits+bits*(bits-1)/2+bits/2) else 2

/-- Fourier refinement preserves the whole counter operator. -/
theorem gal_refined_counter_eval (grid bits : ℕ) (prep : List (AdjointStep (RoutedWordSpace I A D)))
    (seed : RoutedWordSpace I A D) (marked : Finset (RoutedWordSpace I A D))
    (oracle : Matrix (GalRawCounter grid I A D) (GalRawCounter grid I A D) ℂ) :
    evaluate oracle (galRefinedCounterWord grid bits prep seed marked) =
      evaluate oracle (galRawCounterWord grid prep seed marked) := by
  by_cases eq : 2^bits = grid
  · subst grid
    simpa only [galRefinedCounterWord, dite_true, eq_rec_constant] using
      gal_fourier_counter_eval bits prep seed marked oracle
  · rw [galRefinedCounterWord, dite_eq_right eq]

/-- Count the queries and the precise Fourier contribution on the
same emitted word, for both supported grid choices. -/
theorem gal_refined_counter_resources (grid bits : ℕ) (hg : 0 < grid)
    (prep : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (legal : WellFormedAdjointCircuit prep) :
    let word := galRefinedCounterWord grid bits prep seed marked
    adjointQueryCount word = (2*grid-1)*adjointQueryCount prep ∧
    adjointGateCount word = (2*grid-1)*adjointGateCount prep + 4*(grid-1) + galCounterFourierCost grid bits := by
  by_cases eq : 2^bits = grid
  · subst grid
    simpa only [galRefinedCounterWord, galCounterFourierCost, dite_true, ite_true, eq_rec_constant] using
      gal_fourier_counter_resources bits prep seed marked legal
  · simpa only [galRefinedCounterWord, galCounterFourierCost, dite_eq_right eq, ite_eq_right eq] using
      (gal_raw_counter_resources grid hg prep seed marked legal).2

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
