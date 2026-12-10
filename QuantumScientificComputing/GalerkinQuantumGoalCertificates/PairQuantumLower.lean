module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PaidPairReadout
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.BlockSubstitution
public import Qatlib.Foundations.BornMetrics.EventProbability
import Mathlib.Tactic

/-!
# Quantum lower bound for calibrated pair readouts


An input block repeats one free bit over several calibrated pair addresses.
The measured interval must identify the number of marked blocks, so the
Boolean acceptance polynomial of the executed circuit computes parity.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The first addresses are divided into blocks of equal size. The remaining
addresses represent known, unmarked pairs. -/
@[expose] def pairBlockEquiv (m b d : ℕ) (h : b*d ≤ m) :
    (Fin b × Fin d) ⊕ Fin (m - b*d) ≃ Fin m :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))

/-- Repeat each bit on its entire block and set every padding bit to false. -/
@[expose] def pairRepeatedInput {m b d : ℕ} (h : b*d ≤ m)
    (x : Fin b → Bool) (i : Fin m) : Bool :=
  ((pairBlockEquiv m b d h).symm i).elim (fun a => x a.1) (fun _ => false)

/-- The marked pairs are exactly the marked blocks, each repeated d times. -/
theorem pairRepeatedInput_weight {m b d : ℕ} (h : b*d ≤ m) (x : Fin b → Bool) :
    (Finset.univ.filter fun i => pairRepeatedInput h x i = true).card =
      (Finset.univ.filter fun i => x i = true).card * d := by
  classical
  have he : (∑ i : Fin m, if pairRepeatedInput h x i = true then 1 else 0) =
      ∑ a : (Fin b × Fin d) ⊕ Fin (m-b*d),
        if a.elim (fun a => x a.1) (fun _ => false) = true then 1 else 0 := by
    simpa only [pairRepeatedInput, Equiv.symm_apply_apply] using
      (Equiv.sum_comp (pairBlockEquiv m b d h)
        (fun i => if pairRepeatedInput h x i = true then (1 : ℕ) else 0)).symm
  have he' : (∑ i : Fin m, if pairRepeatedInput h x i = true then (1 : ℕ) else 0) =
      ∑ j : Fin b, if x j = true then d else 0 := by
    rw [he, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inr, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ _ : Fin d, if x j = true then (1 : ℕ) else 0) = _
    cases x j <;> simp
  simpa [Finset.sum_ite, nsmul_eq_mul] using he'

/-- A degree-preserving substitution for the concrete repeated addresses. -/
private theorem pair_repetition_polynomial {m b d : ℕ} (h : b*d ≤ m)
    (p : MvPolynomial (Fin m) ℝ) :
    ∃ q : MvPolynomial (Fin b) ℝ, q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin b → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) q =
        MvPolynomial.eval (fun i => if pairRepeatedInput h x i then 1 else 0) p := by
  let v : Fin m → MvPolynomial (Fin b) ℝ := fun i =>
    ((pairBlockEquiv m b d h).symm i).elim (fun a => MvPolynomial.X a.1) (fun _ => 0)
  refine ⟨p.eval₂ MvPolynomial.C v, affine_substitution_totalDegree p v ?_, ?_⟩
  · intro i
    dsimp [v]
    cases (pairBlockEquiv m b d h).symm i <;> simp
  · intro x
    rw [← MvPolynomial.eval_assoc]
    apply congrArg (fun a : Fin m → ℝ => MvPolynomial.eval a p)
    funext i
    unfold pairRepeatedInput
    dsimp [v]
    cases (pairBlockEquiv m b d h).symm i with
    | inl a =>
      change MvPolynomial.eval (fun j => if x j then (1 : ℝ) else 0) (MvPolynomial.X a.1) =
        (if x a.1 then 1 else 0)
      exact MvPolynomial.eval_X a.1
    | inr a =>
      change MvPolynomial.eval (fun j => if x j then (1 : ℝ) else 0) 0 = 0
      simp

/-- The contribution of w marked blocks, with d pairs in each block. -/
@[expose] noncomputable def pairBlockValue (h : ℝ) (d w : ℕ) : ℝ :=
  (w : ℝ) * d * (h^2/128)

/-- A valid decoded center determines a unique block weight when the block
spacing dominates the combined readout and calibration errors. -/
theorem pair_block_value_unique (b d : ℕ) (h ε : ℝ) (hε : 0 < ε)
    (spacing : 8 * ε ≤ (d : ℝ) * (h^2/128)) (z : ℝ)
    (w v : Fin (b+1)) (hw : |z - pairBlockValue h d w| ≤ 2*ε)
    (hv : |z - pairBlockValue h d v| ≤ 2*ε) : w = v := by
  have apart (i j : Fin (b+1)) (hij : i < j)
      (hi : |z - pairBlockValue h d i| ≤ 2*ε) (hj : |z - pairBlockValue h d j| ≤ 2*ε) : False := by
    let step : ℝ := (d : ℝ) * (h^2/128)
    have hstep : 0 ≤ step := by dsimp [step]; positivity
    have order : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have gap : step ≤ pairBlockValue h d j - pairBlockValue h d i := by
      unfold pairBlockValue
      dsimp [step] at hstep ⊢
      nlinarith [mul_le_mul_of_nonneg_right order hstep]
    have step_gt : 8*ε ≤ step := spacing
    linarith [(abs_le.mp hi).2, (abs_le.mp hj).1]
  rcases lt_trichotomy w v with h | h | h
  · exact (apart w v h hw hv).elim
  · exact h
  · exact (apart v w h hv hw).elim

/-- A uniform bounded-error circuit for the calibrated readout requires one
query for each two free block bits. The lower bound uses its actual query count. -/
theorem pair_repeated_quantum_lower (m b d : ℕ) (fit : b*d ≤ m)
    (h ε : ℝ) (hε : 0 < ε) (spacing : 8*ε ≤ (d : ℝ) * (h^2/128))
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin m) W))
    (ψ : QState (PolynomialWorkspace (Fin m) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin m) W → ℝ) (physical : (Fin m → Bool) → ℝ)
    (calibration : ∀ x, |physical x -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8)
    (correct : ∀ x : Fin m → Bool, (2 : ℝ) / 3 ≤
      MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ)
        (Finset.univ.filter fun y => |decode y - physical x| ≤ ε)) :
    b ≤ 2 * QueryCount C := by
  classical
  let E := Finset.univ.filter fun y => ∃ w : Fin (b+1), w.val % 2 = 1 ∧
    |decode y - pairBlockValue h d w| ≤ 2 * ε
  have hp := acceptance_boolean_multilinearization_preserves_run C ψ E
  obtain ⟨q, hq, eval_q⟩ := pair_repetition_polynomial fit (booleanAcceptancePolynomial C ψ E)
  have lower := parity_boolean_approximation_degree q
    (fun x => by
      let X := pairRepeatedInput fit x
      let w : Fin (b+1) := ⟨(Finset.univ.filter fun i => x i = true).card,
        Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter fun i => x i = true))⟩
      have calibrated : |physical X - pairBlockValue h d w| ≤ ε/8 := by
        have hb := calibration X
        rw [pairRepeatedInput_weight fit x] at hb
        simpa [pairBlockValue, w, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hb
      let φ := Run (TensorGate (BitOracleOn X) (1 : Matrix W W ℂ)) C ψ
      let G := Finset.univ.filter fun y => |decode y - physical X| ≤ ε
      have hφ : Normalized φ := unitary.normalized_run
        (tensorGate_unitary (bitOracleOn_unitary X) (Submonoid.one_mem _)) normalized
      have hG : (2 : ℝ)/3 ≤ MeasureProb φ G := correct X
      have hsplit : MeasureProb φ E + MeasureProb φ Eᶜ = 1 := by
        rw [← measureProb_union _ disjoint_compl_right, Finset.union_compl, measureProb_univ hφ]
      rw [eval_q x]
      have ev := hp.2.2 X
      change MvPolynomial.eval (fun i => if X i then 1 else 0)
        (booleanAcceptancePolynomial C ψ E) = MeasureProb φ E at ev
      rw [ev]
      change |MeasureProb φ E - (if w.val % 2 = 1 then 1 else 0)| ≤ 1 / 3
      have transport (y : PolynomialWorkspace (Fin m) W) (hy : y ∈ G) :
          |decode y - pairBlockValue h d w| ≤ 2*ε := by
        have hY := (Finset.mem_filter.mp hy).2
        have ht := abs_add_le (decode y - physical X) (physical X - pairBlockValue h d w)
        rw [sub_add_sub_cancel] at ht
        linarith
      by_cases hodd : w.val % 2 = 1
      · have subset : G ⊆ E := by
          intro y hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hodd, transport y hy⟩
        have hlo := hG.trans (measureProb_mono φ subset)
        have hhi := measureProb_le_one hφ E
        simp only [hodd, ite_true, abs_le]
        constructor <;> linarith
      · have subset : G ⊆ Eᶜ := by
          intro y hy
          rw [Finset.mem_compl]
          intro he
          obtain ⟨v, hv, hvy⟩ := (Finset.mem_filter.mp he).2
          have eq := pair_block_value_unique b d h ε hε spacing (decode y) v w hvy (transport y hy)
          exact hodd (eq ▸ hv)
        have hlo := hG.trans (measureProb_mono φ subset)
        have hnon := measureProb_nonneg φ E
        simp only [hodd, ite_false, sub_zero, abs_of_nonneg hnon]
        linarith)
  exact (by simpa only [Fintype.card_fin] using lower.trans (hq.trans hp.1))


/-- At fixed square-root precision, the lower bound grows as the square
root of the number of available pair addresses. -/
theorem pair_quantum_square_root_lower (k : ℕ) (hk : 1024 ≤ k)
    (h ε : ℝ) (hε : 0 < ε) (precision : ε ≤ (k : ℝ) * h^2)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin (k*k)) W))
    (ψ : QState (PolynomialWorkspace (Fin (k*k)) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin (k*k)) W → ℝ)
    (physical : (Fin (k*k) → Bool) → ℝ)
    (calibration : ∀ x, |physical x -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8)
    (correct : ∀ x : Fin (k*k) → Bool, (2 : ℝ) / 3 ≤
      MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ)
        (Finset.univ.filter fun y => |decode y - physical x| ≤ ε)) :
    k ≤ 4096 * QueryCount C := by
  let b := k / 1024
  let d := 1024*k
  have used : b*1024 ≤ k := Nat.div_mul_le_self k 1024
  have fit : b*d ≤ k*k := by
    change b*(1024*k) ≤ k*k
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right k used
  have spaced : 8*ε ≤ (d : ℝ) * (h^2/128) := by
    dsimp [d]
    push_cast
    nlinarith
  have lower := pair_repeated_quantum_lower (k*k) b d fit h ε hε spaced C ψ unitary
    normalized decode physical calibration correct
  have hb : 0 < b := Nat.div_pos hk (by decide)
  have hq := Nat.div_add_mod k 1024
  have hr := Nat.mod_lt k (by decide : 0 < 1024)
  omega

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
