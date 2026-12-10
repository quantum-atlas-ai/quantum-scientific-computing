module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPaidReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseTotal
public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedFrequencySum
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalBinComparison
public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentMergeStability
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurEnvelope
public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRecursionStability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The generated readout is tested against the physical quantities directly.
The strict separation uses actual integer outputs rather than agreement
with a distinct finite-precision Schur replay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhysicalWindow

open scoped BigOperators
open GridEndToEnd GridOracle GridCircuit PaidModalReadout
open PhysicalModalLoads (driveEigenvalue)
open PublicSegmentSeed (Code setup)
open GeneratedModalReadout (gathered)
open PublicGridCoefficients (precision shiftRun)
open ModalFinalStability
open SizedSignedRuntime (evaluate)
open PublicSegmentSchedule (width)

noncomputable section

def target (k : ℕ) : ℝ := 1/(2^24*((k : ℝ)+2))

/-- The local accuracy contract involves only the prefix through the
    contact summation, together with the separate analytic bin error.
    It has no equation to an independent rounded output. -/
structure PrefixAccuracy (k : ℕ) (J X A B : ℝ) where
  ν : Code k
  β : Code k
  s : Code k
  a : ModalBitReadout.Output (width k)
  symbol_returned : (PublicSegmentSeed.symbol k (setup k).value 1).value = some ν
  eigenvalue_returned : (shiftRun (2*k) ν).value = some β
  scale_returned : (shiftRun k (setup k).value.one).value = some s
  modes_returned : (gathered k (setup k).value β).value = some a
  bitError : ℝ
  binError : ℝ
  representativeAverage : ℝ
  envelope : ℝ
  wordEnvelope : ℤ
  bit_nonnegative : 0 ≤ bitError
  bit_small : bitError ≤ 1/8
  bin_nonnegative : 0 ≤ binError
  bin_small : binError < 1
  bin_relative : |representativeAverage-A| ≤ binError*A
  contact_nonnegative : 0 ≤ A
  sampled_nonnegative : 0 ≤ representativeAverage
  beta_margin : 2 ≤ B
  envelope_one : 1 ≤ envelope
  mixed_bounded : |X| ≤ envelope
  sampled_bounded : |representativeAverage| ≤ envelope
  beta_bounded : |B| ≤ envelope
  word_envelope_one : 1 ≤ wordEnvelope
  drive_word : |evaluate a.drive.code| ≤ wordEnvelope
  mixed_word : |evaluate a.mixed.code| ≤ wordEnvelope
  contact_word : |evaluate a.contactSum.code| ≤ wordEnvelope
  beta_word : |evaluate β.code| ≤ wordEnvelope
  scale_word : |evaluate s.code| ≤ wordEnvelope
  word_margin : 16*wordEnvelope^3 < (2 : ℤ)^(width k)
  drive_error : |realCode (precision k+1) (evaluate a.drive.code)-J| ≤ bitError
  mixed_error : |realCode (precision k+1) (evaluate a.mixed.code)-X| ≤ bitError
  contact_error :
    |realCode (precision k+1) (evaluate a.contactSum.code)/(2 : ℝ)^k-representativeAverage| ≤ bitError
  beta_error : |realCode (precision k+1) (evaluate β.code)-B| ≤ bitError
  target_margin : 1/(2 : ℝ)^(precision k+1)+
    (1+3*(2*(envelope+1))+2*(2*(envelope+1))^2)*((8*envelope+9)*bitError)+
    (binError/(1-binError))*(4*X^2/(B*(1+4*A))) < target k

/-- The checked final quotient is positive and fits once the generated
    prefix satisfies the component accuracy bounds. The returned words
    lie strictly inside the two physical windows. -/
theorem actual_window (k : ℕ) (hk : 6 ≤ k) (J X A B : ℝ) (h : PrefixAccuracy k J X A B) :
    ∃ out : Code k × Code k,
      (GeneratedModalReadout.execute k).value = some out ∧
      |realCode (precision k+1) (evaluate out.1.code)-J| < target k ∧
      |realCode (precision k+1) (evaluate out.2.code)-rankValue J X A B| < target k := by
  let n : ℕ := 2^k
  let bits := precision k+1
  let b := realCode bits (evaluate h.β.code)
  let a := realCode bits (evaluate h.a.contactSum.code)/(n : ℝ)
  have hs : evaluate h.s.code = (n : ℤ)*(2 : ℤ)^bits := by
    rw [GeneratedModalReplay.grid_scale k h.s h.scale_returned]
    norm_cast
  have hn : 0 < n := Nat.two_pow_pos _
  have hsr : 0 < evaluate h.s.code := by rw [hs]; positivity
  have ha : |a-h.representativeAverage| ≤ h.bitError := by
    dsimp only [a,n,bits]
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact h.contact_error
  have hb : |b-B| ≤ h.bitError := h.beta_error
  have hD := (denominator_margin h.representativeAverage B a b h.bitError h.sampled_nonnegative
    h.beta_margin h.bit_small ha hb).2
  have hd : 0 < evaluate h.β.code*(evaluate h.s.code+4*evaluate h.a.contactSum.code) := by
    have hden : 0 < b*(1+4*a) := (by norm_num : (0 : ℝ) < 1/2).trans_le hD
    have he : ((evaluate h.β.code*(evaluate h.s.code+4*evaluate h.a.contactSum.code) : ℤ) : ℝ) =
        ((n : ℝ)*(2 : ℝ)^bits*(2 : ℝ)^bits)*(b*(1+4*a)) := by
      dsimp only [a,b,realCode]
      rw [hs]
      push_cast
      field_simp
    have hd' : 0 < ((evaluate h.β.code*(evaluate h.s.code+4*evaluate h.a.contactSum.code) : ℤ) : ℝ) := by
      rw [he]
      exact mul_pos (by positivity) hden
    exact_mod_cast hd'
  obtain ⟨out,ho⟩ := finish_exists h.s h.β h.a h.wordEnvelope h.word_envelope_one hsr hd
    h.scale_word h.beta_word h.drive_word h.mixed_word h.contact_word h.word_margin
  refine ⟨out,?_,?_⟩
  · unfold GeneratedModalReadout.execute
    rw [ite_eq_right (by omega),chain_eq _ _ _ h.symbol_returned,chain_eq _ _ _ h.eigenvalue_returned,
      chain_eq _ _ _ h.scale_returned,chain_eq _ _ _ h.modes_returned]
    exact ho
  · have he := output_window n hn h.s h.β h.a out J X A B h.representativeAverage h.bitError
      h.envelope h.binError (target k) hs ho h.envelope_one h.bit_nonnegative h.bit_small
      h.contact_nonnegative h.sampled_nonnegative h.beta_margin h.mixed_bounded h.sampled_bounded
      h.beta_bounded h.drive_error h.mixed_error ha hb h.bin_nonnegative h.bin_small
      h.bin_relative h.target_margin
    exact he

/-- Integrate the direct strict window with the shared raw-XOR
    separation, where the budget threshold precedes all hidden inputs. -/
theorem raw_search {E : Type*} {S : Type} [AddCommGroup E] [Module ℝ E] [Fintype S] :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ {n : ℕ} [NeZero n] (dyadic : n = 2^k)
      (strip : StripSolve n E) (solves : ∀ m, ContactSolve strip m)
      (modal : ModalSolves strip solves)
      (_accuracy : PrefixAccuracy k ((modal.pivots 0).read .drive .drive)
        ((modal.pivots 0).read .mixed .contact)
        ((∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ)) (driveEigenvalue n))
      (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
      (_hquery : ∀ s, (trees s).depth ≤ q) (_nonneg : ∀ s, 0 ≤ weight s)
      (_total : ∑ s, weight s = 1)
      (_empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
      (_hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)),
      ∃ out : Code k × Code k,
        let y₀ := realCode (precision k+1) (evaluate out.1.code)
        let y₁ := realCode (precision k+1) (evaluate out.2.code)
        let J₀ := strip.observe (strip.inv strip.load)
        let J₁ := fun m => strip.observe (solves m).solution
        let rounds := publicRounds n
        (GeneratedModalReadout.execute k).value = some out ∧
        |y₀-J₀| < target k ∧
        (∀ m, |y₁-J₁ m| < target k ∧
          ¬ y₀ < (J₀+J₁ m)/2 ∧ y₁ < (J₀+J₁ m)/2 ∧
          2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
        (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
        (program k rounds).count .rawXor = 2*rounds+1 ∧
        (GeneratedModalReadout.execute k).work+(program k rounds).length < q := by
  obtain ⟨threshold,hbound⟩ := GeneratedModalReadout.eventual_total
  refine ⟨max threshold 24,?_⟩
  intro k hk n inst dyadic strip solves modal haccuracy q trees weight hquery nonneg total empty hit
  have hk₂₄ : 24 ≤ k := (le_max_right _ _).trans hk
  have hn : 256 ≤ n := by
    rw [dyadic]
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ k by omega)
  obtain ⟨success,none,queries,_,_⟩ :=
    public_program_separation hn dyadic hk₂₄ q trees weight hquery nonneg total empty hit
  let J := (modal.pivots 0).read .drive .drive
  let X := (modal.pivots 0).read .mixed .contact
  let A := (∑ j, (modal.pivots j).read .contact .contact)/(n : ℝ)
  let B := driveEigenvalue n
  obtain ⟨out,hout,h₀,h₁⟩ := actual_window k (by omega) J X A B haccuracy
  obtain ⟨hJ,hmodal⟩ := modal_values (by omega) strip solves modal
  have hB : 0 ≤ B := by linarith only [haccuracy.beta_margin]
  have hbeta (m : ZMod n) : strip.observe (solves m).solution = rankValue J X A B := by
    have h := (hmodal m).2.2
    change strip.observe (solves m).solution = J-4*(X/Real.sqrt B)^2/(1+4*A) at h
    rw [h,rankValue,div_pow,Real.sq_sqrt hB,← mul_div_assoc,div_div]
  have hclass := grid_classical_lower trees weight q hquery nonneg total empty hit
  have hwork := hbound k ((le_max_left _ _).trans hk)
  rw [← dyadic] at hwork
  let y₀ := realCode (precision k+1) (evaluate out.1.code)
  let y₁ := realCode (precision k+1) (evaluate out.2.code)
  have hbase : |y₀-strip.observe (strip.inv strip.load)| < target k := by rwa [hJ]
  refine ⟨out,hout,hbase,fun m => ?_,none,queries,by omega⟩
  have hm : |y₁-strip.observe (solves m).solution| < target k := by rwa [hbeta m]
  have hgap := contact_window hn dyadic strip m (solves m)
  exact ⟨hm,(midpoint_decision (o := y₀) hgap).1 hbase.le,
    (midpoint_decision (o := y₁) hgap).2 hm.le,success m⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhysicalWindow
