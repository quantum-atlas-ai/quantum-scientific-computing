module

public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation
public import Qatlib.Concepts.QueryWordCore.QueryMachinery.Oracle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Paid coherent readout of calibrated hidden load pairs


Here one Boolean lookup chooses the coefficient of the whole opposite-sign
pair. The marked set is a fixed answer-register event. Its probability and
the query count are derived from the same evaluated instruction word.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

open Matrix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

/-- Prepare a uniform address and read its pair bit into the answer register. -/
@[expose] noncomputable def pairPreparation (n : ℕ) : List (AdjointStep (Fin n × Bool)) :=
  [.forward, .gate (TensorGate (QFTMatrix n) (1 : Matrix Bool Bool ℂ))]

/-- The success event observes the answer bit and is independent of the hidden load. -/
@[expose] def markedPairAnswer (n : ℕ) : Finset (Fin n × Bool) :=
  Finset.univ.filter fun r => r.2 = true

/-- The fixed preparation word has unitary public gates. -/
theorem pairPreparation_wellFormed (n : ℕ) (hn : 0 < n) :
    WellFormedAdjointCircuit (pairPreparation n) := by
  intro V hv
  simp [pairPreparation] at hv
  subst V
  exact tensorGate_unitary (qftMatrix_unitary hn) (Submonoid.one_mem _)

/-- Running the one-query state preparation measures the empirical marked fraction. -/
theorem pairPreparation_probability (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) :
    MeasureProb (evaluate (BitOracleOn x) (pairPreparation n) *ᵥ
      Ket ((⟨0, hn⟩ : Fin n), false)) (markedPairAnswer n) =
      ((Finset.univ.filter fun i => x i = true).card : ℝ) / n := by
  have hcast : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hzero : Ket ((⟨0, hn⟩ : Fin n), false) =
      TensorState (Ket (⟨0, hn⟩ : Fin n)) (Ket false) := by
    ext i
    rcases i with ⟨i, j⟩
    by_cases hi : i = (⟨0, hn⟩ : Fin n) <;> cases j <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, TensorState, hi]
  have hstate : evaluate (BitOracleOn x) (pairPreparation n) *ᵥ
      Ket ((⟨0, hn⟩ : Fin n), false) =
      ApplyGate (BitOracleOn x) (TensorState
        (fun _ : Fin n => (Real.sqrt (n : ℝ) : ℂ)⁻¹) (Ket false)) := by
    rw [hzero]
    simp only [pairPreparation, evaluate, instructionMatrix, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    change ApplyGate (BitOracleOn x)
      (ApplyGate (TensorGate (QFTMatrix n) (1 : Matrix Bool Bool ℂ)) _) = _
    rw [applyGate_tensorGate, applyGate_one, qftMatrix_ket_zero n hn]
  have hpoint (i : Fin n) :
      BornProb (evaluate (BitOracleOn x) (pairPreparation n) *ᵥ
        Ket ((⟨0, hn⟩ : Fin n), false)) (i, true) =
      if x i = true then 1 / (n : ℝ) else 0 := by
    rw [hstate, BornProb, applyGate_bitOracleOn]
    cases hi : x i <;>
      simp [BitFlip, hi, TensorState, Qatlib.Foundations.PureStateMath.Ket,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcast.le,
        one_div]
  simp only [MeasureProb, markedPairAnswer, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_zero, hpoint]
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The actual pair-counting circuit at a square-root resolution uses exactly
the certified raw-oracle instructions. The output estimates every bit-string's
marked fraction, regardless of its weight. -/
theorem paid_pair_counting (k : ℕ) (hk : 0 < k) (x : Fin (k*k) → Bool) :
    let n := k*k
    let P := 16*k
    let seed : Fin (k*k) × Bool := (⟨0, Nat.mul_pos hk hk⟩, false)
    let S := markedPairAnswer n
    let A := pairPreparation n
    let U := BitOracleOn x
    let w := TokenPreservingAmplitudeEstimation.instructions P A seed S
    let p := ((Finset.univ.filter fun i => x i = true).card : ℝ) / n
    adjointQueryCount w = 32*k - 1 ∧
      adjointGateCount w = (32*k - 1) + 4*(16*k - 1) + 2 ∧
      8 / Real.pi^2 ≤ MeasureProb
        (TokenPreservingAmplitudeEstimation.output P (by omega) U A seed S)
        (Finset.univ.filter fun z => |aeEstimate P z.1 - p| ≤ 1 / (2 * (k : ℝ))) := by
  dsimp only
  have hn : 0 < k*k := Nat.mul_pos hk hk
  have hp : 2 ≤ 16*k := by omega
  let seed : Fin (k*k) × Bool := (⟨0, hn⟩, false)
  let S := markedPairAnswer (k*k)
  let A := pairPreparation (k*k)
  let U := BitOracleOn x
  let p := ((Finset.univ.filter fun i => x i = true).card : ℝ) / (k*k : ℕ)
  have form := pairPreparation_wellFormed _ hn
  obtain ⟨_, hc, hg⟩ := TokenPreservingAmplitudeEstimation.resources (16*k) (by omega)
    A seed S form
  change adjointQueryCount _ = _ at hc
  have countA : adjointQueryCount A = 1 := rfl
  have gateA : adjointGateCount A = 1 := rfl
  have twice : 2*(16*k) - 1 = 32*k - 1 := by omega
  rw [countA, mul_one, twice] at hc
  rw [gateA, mul_one, twice] at hg
  refine ⟨hc, hg, ?_⟩
  have hborn := TokenPreservingAmplitudeEstimation.bhmt_actual (16*k) hp U A seed S
    (bitOracleOn_unitary x) form
  dsimp only at hborn
  have hprob : MeasureProb (evaluate U A *ᵥ Ket seed) S = p :=
    pairPreparation_probability _ hn x
  rw [hprob] at hborn
  apply hborn.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hroot : Real.sqrt (p*(1-p)) ≤ 1/2 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by norm_num, by nlinarith [sq_nonneg (p-1/2)]⟩
    have hpipos := Real.pi_pos
    have hpi := Real.pi_lt_four
    have hfirst : 2 * Real.pi * Real.sqrt (p * (1 - p)) ≤ 4 := by
      have h₁ := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2*Real.pi by positivity)
      linarith
    have hsecond : Real.pi^2 ≤ 16 * (k : ℝ) := by
      nlinarith [sq_nonneg Real.pi, mul_nonneg hpipos.le (sub_nonneg.mpr hpi.le)]
    refine hz.trans ?_
    push_cast
    have h₁ : 2*Real.pi*Real.sqrt (p*(1-p))/(16*(k : ℝ)) ≤ 1/(4*(k : ℝ)) := by
      simpa only [show (4 : ℝ) / (16 * (k : ℝ)) = 1 / (4 * (k : ℝ)) by ring] using
        div_le_div_of_nonneg_right hfirst (show 0 ≤ 16*(k : ℝ) by positivity)
    have h₂ : Real.pi^2/(16*(k : ℝ))^2 ≤ 1/(16*(k : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [mul_le_mul_of_nonneg_right hsecond (show 0 ≤ 16*(k : ℝ) by positivity)]
    have h₃ : (1 : ℝ)/(16*k) ≤ 1/(4*k) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    have he : (1 : ℝ)/(4*k) + 1/(4*k) = 1/(2*k) := by ring
    linarith
  · intro z _ _
    exact bornProb_nonneg _ _

/-- The same paid circuit returns an interval in physical units on a
calibrated load family, with a separate error budget for physical rounding. -/
theorem paid_calibrated_pair_interval (k : ℕ) (hk : 0 < k)
    (x : Fin (k*k) → Bool) (h ε physical : ℝ) (hh : 0 < h)
    (tolerance : ((k*k : ℕ) : ℝ) * (h^2/128) / (2*(k : ℝ)) ≤ ε/2)
    (rounding : |physical -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8) :
    let n := k*k
    let P := 16*k
    let seed : Fin (k*k) × Bool := (⟨0, Nat.mul_pos hk hk⟩, false)
    let S := markedPairAnswer n
    let A := pairPreparation n
    let U := BitOracleOn x
    let center := fun z : Fin P => ((k*k : ℕ) : ℝ) * (h^2/128) * aeEstimate P z
    adjointQueryCount (TokenPreservingAmplitudeEstimation.instructions P A seed S) = 32*k - 1 ∧
      8 / Real.pi^2 ≤ MeasureProb
        (TokenPreservingAmplitudeEstimation.output P (by omega) U A seed S)
        (Finset.univ.filter fun z => center z.1 - ε ≤ physical ∧ physical ≤ center z.1 + ε) := by
  dsimp only
  obtain ⟨hc, _, hsuccess⟩ := paid_pair_counting k hk x
  refine ⟨hc, hsuccess.trans ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    let scale : ℝ := ((k*k : ℕ) : ℝ) * (h^2/128)
    have hscope : (0 : ℝ) < ((k*k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hk)
    have hn : 0 < scale := by dsimp [scale]; positivity
    have hid : scale * (aeEstimate (16*k) z.1 -
        ((Finset.univ.filter fun i => x i = true).card : ℝ) / (↑(k*k : ℕ) : ℝ)) =
      scale * aeEstimate (16*k) z.1 -
        ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128) := by
      dsimp [scale]
      field_simp [hscope.ne']
    have hdev : |scale * aeEstimate (16*k) z.1 -
        ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/2 := by
      rw [← hid, abs_mul, abs_of_nonneg hn.le]
      exact (mul_le_mul_of_nonneg_left hz hn.le).trans
        (by simpa only [scale, div_eq_mul_inv, one_mul] using tolerance)
    have he : 0 ≤ ε := by
      linarith [abs_nonneg (physical - ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128))]
    change scale * aeEstimate (16*k) z.1 - ε ≤ physical ∧
      physical ≤ scale * aeEstimate (16*k) z.1 + ε
    have h₀ := abs_le.mp hdev
    have h₁ := abs_le.mp rounding
    exact ⟨by linarith, by linarith⟩
  · intro z _ _
    exact bornProb_nonneg _ _

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
