module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.RawGalerkinOracle
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.AdaptiveQueryPurification
public import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
import Mathlib.Tactic.NormNum

/-!
# Actual query word for a public gradient sandwich


The result is a matrix-macro block formula. Preparation is a public
unitary transporting the input frame to the gradient frame. The middle
operation is the original routed XOR lookup, with an explicit inverse.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Embed labels with the real address, word and flag registers clean. -/
@[expose] def galSeedEmbedding {I A D : Type} (empty : A) : I ↪ RoutedWordSpace I A D :=
  ⟨galWordSeed empty, fun _ _ h => congrArg (fun p : RoutedWordSpace I A D => p.1.1) h⟩

/-- The clean frame of the original material circuit. -/
@[expose] noncomputable def galSeedFrame {I A D : Type} [DecidableEq I] [DecidableEq A]
    [Fintype D] (empty : A) : Matrix (RoutedWordSpace I A D) I ℂ :=
  adaptiveCoordinateMatrix (galSeedEmbedding empty)

/-- The diagonal insertion in the clean frame is the decoded value from
the original word oracle, at each routed label. -/
theorem gal_word_lookup_diagonal {I A D : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D] (table : A → D → Bool) (empty : A) (address : I → A)
    (decode : I → (D → Bool) → ℝ) (bounded : ∀ i, |decode i (table (address i))| ≤ 1) :
    let F := galSeedFrame (I := I) (D := D) empty
    Fᴴ * evaluate (galWordOracle table) (galWordLookup empty address decode) * F =
      diagonal (fun i => (decode i (table (address i)) : ℂ)) := by
  let F := galSeedFrame (I := I) (D := D) empty
  let U := evaluate (galWordOracle table) (galWordLookup empty address decode)
  have entry (p : RoutedWordSpace I A D) (i : I) :
      F p i = if p = galWordSeed empty i then 1 else 0 := by
    change (if galWordSeed empty i = p then (1 : ℂ) else 0) = _
    by_cases h : galWordSeed empty i = p
    · simp only [ite_eq_left h, ite_eq_left h.symm]
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
  ext i j
  change (Fᴴ * U * F) i j = _
  have left (p : RoutedWordSpace I A D) : (Fᴴ * U) i p = U (galWordSeed empty i) p := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (galWordSeed empty i)]
    · simp [Matrix.conjTranspose_apply,entry]
    · intro r _ hr
      simp [Matrix.conjTranspose_apply,entry,hr]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (galWordSeed empty j)]
  · rw [entry, ite_eq_left (rfl : galWordSeed empty j = galWordSeed empty j), mul_one, left]
    have h := gal_word_lookup_corner table empty address decode j i (bounded j)
    rw [mulVec_ket_apply] at h
    rw [Matrix.diagonal_apply]
    by_cases eq : i = j
    · subst j
      simpa only [ite_eq_left rfl] using h
    · simpa only [ite_eq_right eq] using h
  · intro r _ hr
    simp [entry,hr]
  · simp

/-- The actual product-order word for preparing the public gradient,
applying the paid lookup, and reversing preparation. -/
@[expose] noncomputable def galSandwichWord {I A D : Type} [DecidableEq I] [DecidableEq A]
    [Fintype D]
    (V : Matrix (RoutedWordSpace I A D) (RoutedWordSpace I A D) ℂ)
    (empty : A) (address : I → A) (decode : I → (D → Bool) → ℝ) :
    List (AdjointStep (RoutedWordSpace I A D)) :=
  .gate Vᴴ :: (galWordLookup empty address decode ++ [.gate V])

/-- The public preparation is charged as a forward and inverse gate
macro. The oracle instructions are the two calls from the routed lookup. -/
theorem gal_sandwich_resources {I A D : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype D] [DecidableEq D]
    (V : Matrix (RoutedWordSpace I A D) (RoutedWordSpace I A D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (RoutedWordSpace I A D) ℂ)
    (empty : A) (address : I → A) (decode : I → (D → Bool) → ℝ) :
    WellFormedAdjointCircuit (galSandwichWord V empty address decode) ∧
      adjointQueryCount (galSandwichWord V empty address decode) = 2 ∧
      adjointGateCount (galSandwichWord V empty address decode) = 5 := by
  have legal := (gal_word_lookup_resources empty address decode).1
  refine ⟨?_,rfl,rfl⟩
  · intro W hW
    simp only [galSandwichWord, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hW
    rcases hW with a | a | a
    · cases a
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem hV
    · exact legal W a
    · cases a
      exact hV

/-- Compression of the actual counted word gives the material
perturbation sandwich, uniformly over all words on the original blocks. -/
theorem gal_lookup_sandwich_block {I A D J : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (table : A → D → Bool) (empty : A) (address : I → A) (decode : I → (D → Bool) → ℝ)
    (F : Matrix I J ℂ) (E : Matrix (RoutedWordSpace I A D) J ℂ)
    (V : Matrix (RoutedWordSpace I A D) (RoutedWordSpace I A D) ℂ)
    (hFrame : V*E = (galSeedFrame (I := I) (D := D) empty * F :
      Matrix (RoutedWordSpace I A D) J ℂ)) (bounded : ∀ i, |decode i (table (address i))| ≤ 1) :
    Eᴴ * evaluate (galWordOracle table) (galSandwichWord V empty address decode) * E =
      Fᴴ * diagonal (fun i => (decode i (table (address i)) : ℂ)) * F := by
  have heval : evaluate (galWordOracle table) (galSandwichWord V empty address decode) =
      Vᴴ * (evaluate (galWordOracle table) (galWordLookup empty address decode) * V) := by
    simp only [galSandwichWord,evaluate,instructionMatrix,evaluate_append,Matrix.mul_one]
  have block := gal_word_lookup_diagonal table empty address decode bounded
  dsimp only at block
  let seed : Matrix (RoutedWordSpace I A D) I ℂ := galSeedFrame empty
  change V*E = seed * F at hFrame
  change seedᴴ * _ * seed = _ at block
  calc
    _ = (V*E)ᴴ * evaluate (galWordOracle table) (galWordLookup empty address decode) * (V*E) := by
      rw [heval, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = Fᴴ * (seedᴴ * evaluate (galWordOracle table)
          (galWordLookup empty address decode) * seed) * F := by
      rw [hFrame, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [block]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
