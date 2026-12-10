module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripClassicalQueries
public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripCoherentQueries
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.QueryComplexity.AdversarySearch.WorkspaceQueryLowerBounds
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.BlockSubstitution
public import Qatlib.Foundations.BornMetrics.EventProbability
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Quantum precision lower bound for the crossing strip


Repeated sections encode a free Boolean word. A sufficiently accurate
resistance readout determines the weight of that word and hence its parity.
Substituting this explicit encoding into the circuit's acceptance polynomial
preserves the degree bound from the circuit's actual query instructions.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- The first addresses are divided into blocks of equal size. The remaining
addresses represent known, unmarked sections. -/
@[expose] def stripBlockEquiv (m b d : ℕ) (h : b*d ≤ m) :
    (Fin b × Fin d) ⊕ Fin (m - b*d) ≃ Fin m :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h)))

/-- Repeat each bit on its entire block and set every padding bit to false. -/
@[expose] def stripRepeatedInput {m b d : ℕ} (h : b*d ≤ m)
    (x : Fin b → Bool) (i : Fin m) : Bool :=
  ((stripBlockEquiv m b d h).symm i).elim (fun a => x a.1) (fun _ => false)

/-- The marked sections are exactly the marked blocks, each repeated d times. -/
theorem stripRepeatedInput_weight {m b d : ℕ} (h : b*d ≤ m) (x : Fin b → Bool) :
    (Finset.univ.filter fun i => stripRepeatedInput h x i = true).card =
      (Finset.univ.filter fun i => x i = true).card * d := by
  classical
  have he : (∑ i : Fin m, if stripRepeatedInput h x i = true then 1 else 0) =
      ∑ a : (Fin b × Fin d) ⊕ Fin (m-b*d),
        if a.elim (fun a => x a.1) (fun _ => false) = true then 1 else 0 := by
    simpa only [stripRepeatedInput, Equiv.symm_apply_apply] using
      (Equiv.sum_comp (stripBlockEquiv m b d h)
        (fun i => if stripRepeatedInput h x i = true then (1 : ℕ) else 0)).symm
  have he' : (∑ i : Fin m, if stripRepeatedInput h x i = true then (1 : ℕ) else 0) =
      ∑ j : Fin b, if x j = true then d else 0 := by
    rw [he, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inr, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ _ : Fin d, if x j = true then (1 : ℕ) else 0) = _
    cases x j <;> simp
  simpa [Finset.sum_ite, nsmul_eq_mul] using he'

/-- A degree-preserving substitution for the concrete repeated addresses. -/
private theorem strip_repetition_polynomial {m b d : ℕ} (h : b*d ≤ m)
    (p : MvPolynomial (Fin m) ℝ) :
    ∃ q : MvPolynomial (Fin b) ℝ, q.totalDegree ≤ p.totalDegree ∧
      ∀ x : Fin b → Bool, MvPolynomial.eval (fun i => if x i then 1 else 0) q =
        MvPolynomial.eval (fun i => if stripRepeatedInput h x i then 1 else 0) p := by
  let v : Fin m → MvPolynomial (Fin b) ℝ := fun i =>
    ((stripBlockEquiv m b d h).symm i).elim (fun a => MvPolynomial.X a.1) (fun _ => 0)
  refine ⟨p.eval₂ MvPolynomial.C v, affine_substitution_totalDegree p v ?_, ?_⟩
  · intro i
    dsimp [v]
    cases (stripBlockEquiv m b d h).symm i <;> simp
  · intro x
    rw [← MvPolynomial.eval_assoc]
    apply congrArg (fun a : Fin m → ℝ => MvPolynomial.eval a p)
    funext i
    unfold stripRepeatedInput
    dsimp [v]
    cases (stripBlockEquiv m b d h).symm i with
    | inl a =>
      change MvPolynomial.eval (fun j => if x j then (1 : ℝ) else 0) (MvPolynomial.X a.1) =
        (if x a.1 then 1 else 0)
      exact MvPolynomial.eval_X a.1
    | inr a =>
      change MvPolynomial.eval (fun j => if x j then (1 : ℝ) else 0) 0 = 0
      simp

/-- The resistance associated with a candidate weight of the free word. -/
@[expose] noncomputable def stripBlockResistance (m d w : ℕ) : ℝ :=
  1 + (m : ℝ) / 4 + (d : ℝ) * w / 12

/-- Well-separated relative readout intervals determine at most one block weight. -/
theorem strip_block_weight_unique (m b d : ℕ) (hm : 8 ≤ m) (fit : b*d ≤ m)
    (ε : ℝ) (hε : 0 < ε) (spacing : 24 * m * ε ≤ d) (z : ℝ)
    (w v : Fin (b+1))
    (hw : |z - stripBlockResistance m d w| ≤ ε * stripBlockResistance m d w)
    (hv : |z - stripBlockResistance m d v| ≤ ε * stripBlockResistance m d v) : w = v := by
  have bound (i : Fin (b+1)) : stripBlockResistance m d i ≤ (m : ℝ) / 2 := by
    have hi : i.val * d ≤ m := (Nat.mul_le_mul_right d (by omega)).trans fit
    have hi' : (d : ℝ) * (i : ℕ) ≤ m := by exact_mod_cast (mul_comm i.val d).symm ▸ hi
    have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
    unfold stripBlockResistance
    linarith
  have strict : 0 < (m : ℝ) * ε := mul_pos (by exact_mod_cast (show 0 < m by omega)) hε
  have apart (i j : Fin (b+1)) (hij : i < j)
      (hi : |z - stripBlockResistance m d i| ≤ ε * stripBlockResistance m d i)
      (hj : |z - stripBlockResistance m d j| ≤ ε * stripBlockResistance m d j) : False := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have order : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hgap : (d : ℝ) / 12 ≤
        stripBlockResistance m d j - stripBlockResistance m d i := by
      unfold stripBlockResistance
      nlinarith [mul_le_mul_of_nonneg_left order hd]
    have total := add_le_add (mul_le_mul_of_nonneg_left (bound i) hε.le)
      (mul_le_mul_of_nonneg_left (bound j) hε.le)
    have lhs := (abs_le.mp hi).2
    have rhs := (abs_le.mp hj).1
    nlinarith
  rcases lt_trichotomy w v with h | h | h
  · exact (apart w v h hw hv).elim
  · exact h
  · exact (apart v w h hv hw).elim

/-- Any actual bit-query circuit with a fixed resistance decoder that succeeds
on every symmetric strip needs at least half as many queries as free blocks.
The hardness argument only uses a subfamily of the allowed inputs. -/
theorem strip_repeated_precision_lower (m b d : ℕ) (hm : 8 ≤ m) (fit : b*d ≤ m)
    (ε : ℝ) (hε : 0 < ε) (spacing : 24 * m * ε ≤ d)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin m) W))
    (ψ : QState (PolynomialWorkspace (Fin m) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin m) W → ℝ)
    (correct : ∀ x : Fin m → Bool, (2 : ℝ) / 3 ≤
      MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ)
        (Finset.univ.filter fun y => |decode y - stripResistance m x| ≤ ε * stripResistance m x)) :
    b ≤ 2 * QueryCount C := by
  classical
  let E := Finset.univ.filter fun y => ∃ w : Fin (b+1), w.val % 2 = 1 ∧
    |decode y - stripBlockResistance m d w| ≤ ε * stripBlockResistance m d w
  have hp := acceptance_boolean_multilinearization_preserves_run C ψ E
  obtain ⟨q, hq, eval_q⟩ := strip_repetition_polynomial fit (booleanAcceptancePolynomial C ψ E)
  have lower := parity_boolean_approximation_degree q
    (fun x => by
      let X := stripRepeatedInput fit x
      let w : Fin (b+1) := ⟨(Finset.univ.filter fun i => x i = true).card,
        Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter fun i => x i = true))⟩
      have resistance : stripResistance m X = stripBlockResistance m d w := by
        rw [stripResistance_count, stripRepeatedInput_weight fit x]
        simp only [stripBlockResistance, w, Nat.cast_mul]
        ring
      let φ := Run (TensorGate (BitOracleOn X) (1 : Matrix W W ℂ)) C ψ
      let G := Finset.univ.filter fun y => |decode y - stripResistance m X| ≤ ε * stripResistance m X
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
      by_cases hodd : w.val % 2 = 1
      · have subset : G ⊆ E := by
          intro y hy
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, resistance] at hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hodd, hy⟩
        have hlo := hG.trans (measureProb_mono φ subset)
        have hhi := measureProb_le_one hφ E
        simp only [hodd, ite_true, abs_le]
        constructor <;> linarith
      · have subset : G ⊆ Eᶜ := by
          intro y hy
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, resistance] at hy
          rw [Finset.mem_compl]
          intro he
          obtain ⟨v, hv, hvy⟩ := (Finset.mem_filter.mp he).2
          have eq := strip_block_weight_unique m b d hm fit ε hε spacing (decode y) v w hvy hy
          exact hodd (eq ▸ hv)
        have hlo := hG.trans (measureProb_mono φ subset)
        have hnon := measureProb_nonneg φ E
        simp only [hodd, ite_false, sub_zero, abs_of_nonneg hnon]
        linarith)
  exact (by simpa only [Fintype.card_fin] using lower.trans (hq.trans hp.1))

/-- The repeated-section reduction yields the saturated precision term
for a single circuit and decoder required to work uniformly on the family. -/
theorem strip_quantum_precision_lower (m : ℕ) (hm : 8 ≤ m)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1/100)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin m) W))
    (ψ : QState (PolynomialWorkspace (Fin m) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin m) W → ℝ)
    (correct : ∀ x : Fin m → Bool, (2 : ℝ) / 3 ≤
      MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ)
        (Finset.univ.filter fun y => |decode y - stripResistance m x| ≤ ε * stripResistance m x)) :
    min (m : ℝ) (1/ε) ≤ 100 * (QueryCount C : ℝ) := by
  let d := ⌈(24 : ℝ) * m * ε⌉₊
  let b := m / d
  have hm' : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have harg : 0 < (24 : ℝ) * m * ε := by positivity
  have hd : 0 < d := Nat.one_le_ceil_iff.mpr harg
  have hdm : d ≤ m := Nat.ceil_le.mpr (by nlinarith)
  have fit : b*d ≤ m := Nat.div_mul_le_self m d
  have hb : 0 < b := Nat.div_pos hdm hd
  have hfloor : m < (b+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self b)
  have bound : m ≤ 2*b*d :=
    hfloor.le.trans (Nat.mul_le_mul_right d (by omega))
  have upper : (d : ℝ) < 24*m*ε+1 := Nat.ceil_lt_add_one harg.le
  have lower := strip_repeated_precision_lower m b d hm fit ε hε
    (Nat.le_ceil _) C ψ unitary normalized decode correct
  have hmin₁ : min (m : ℝ) (1/ε) ≤ m := min_le_left _ _
  have hmin₂ : min (m : ℝ) (1/ε) * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le).trans
      (by field_simp [hε.ne']; exact le_rfl)
  have hmin : 0 ≤ min (m : ℝ) (1/ε) := le_min (by positivity) (by positivity)
  have hbd : (m : ℝ) ≤ 2 * b * d := by exact_mod_cast bound
  have hcast : (b : ℝ) ≤ 2 * (QueryCount C : ℝ) := by exact_mod_cast lower
  have hprod : min (m : ℝ) (1/ε) * d ≤ 25*m := by
    have hp := mul_le_mul_of_nonneg_left upper.le hmin
    have hq := mul_le_mul_of_nonneg_left hmin₂ (show 0 ≤ (24 : ℝ)*m by positivity)
    nlinarith
  have hc := mul_le_mul_of_nonneg_right hprod (show 0 ≤ 2*(b : ℝ) by positivity)
  have hcomp := mul_le_mul_of_nonneg_left hbd hmin
  have hcancel : min (m : ℝ) (1/ε) * m ≤ (50 * b) * m := by nlinarith
  have hfinal := le_of_mul_le_mul_right hcancel (show 0 < (m : ℝ) by linarith)
  linarith

/-- The same actual query model gives the discovery term when the public
input fixes the good-edge coefficients and leaves the weak mark unknown. -/
theorem strip_quantum_discovery_lower (m : ℕ) (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R)
    (hε : ε ≤ 1/4) {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin m) W))
    (ψ : QState (PolynomialWorkspace (Fin m) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin m) W → ℝ)
    (correct : ∀ weak : Fin m → Bool,
      (weak = (fun _ => false) ∨ ∃ j, weak = singleWeak j) →
      let value := 1 + ∑ i, 1 / (4 * symmetricSection R weak (fun _ => false) i)
      (2 : ℝ) / 3 ≤ MeasureProb (Run (workspaceBitOracle weak) C ψ)
        (Finset.univ.filter fun y => |decode y - value| ≤ ε * value)) :
    Real.sqrt m ≤ 12 * (QueryCount C : ℝ) := by
  classical
  obtain ⟨hl, hh, eq₀, eq₁⟩ := strip_symmetric_visible (m := m) R ε hR hε
  let E := Finset.univ.filter fun y => 2 * (1 + (m : ℝ) / 4) < decode y
  let φ₀ := Run (1 : Matrix (PolynomialWorkspace (Fin m) W) _ ℂ) C ψ
  have nullGood := correct (fun _ => false) (Or.inl rfl)
  dsimp only at nullGood
  rw [workspaceBitOracle_null, eq₀] at nullGood
  have nullLarge : (2 : ℝ) / 3 ≤ MeasureProb φ₀ Eᶜ := nullGood.trans
    (measureProb_mono φ₀ (by
      intro y hy
      have upper := (abs_le.mp (Finset.mem_filter.mp hy).2).2
      rw [Finset.mem_compl, Finset.mem_filter]
      rintro ⟨_, he⟩
      nlinarith))
  have normal₀ := unitary.normalized_run (Submonoid.one_mem (Matrix.unitaryGroup
    (PolynomialWorkspace (Fin m) W) ℂ)) normalized
  have eq : MeasureProb φ₀ E + MeasureProb φ₀ Eᶜ = 1 := by
    rw [← measureProb_union _ disjoint_compl_right, Finset.union_compl, measureProb_univ normal₀]
  have nullSmall : MeasureProb φ₀ E ≤ 1/3 := by linarith
  have markLarge (j : Fin m) : (2 : ℝ) / 3 ≤
      MeasureProb (Run (workspaceBitOracle (singleWeak j)) C ψ) E := by
    have good := correct (singleWeak j) (Or.inr ⟨j,rfl⟩)
    dsimp only at good
    rw [eq₁ j] at good
    apply good.trans (measureProb_mono _ ?_)
    intro y hy
    have lower := (abs_le.mp (Finset.mem_filter.mp hy).2).1
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    nlinarith
  have bound := workspace_decision_query_lower_bound C ψ E unitary normalized nullSmall
    (fun j => by
      change (2 : ℝ) / 3 ≤ MeasureProb (Run (workspaceBitOracle (singleWeak j)) C ψ) E
      exact markLarge j)
  rw [Fintype.card_fin] at bound
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith only [bound]⟩

/-- Fixed public code words encode a section bit at each individual crossing. -/
@[expose] def stripHardWords {m b : ℕ} (zero one : Fin b → Bool) (x : Fin m → Bool)
    (edge : StripCrossing m) : Fin b → Bool :=
  if x edge.1 then one else zero

/-- The Boolean query keeps the original address and answer word as work, and
uses one extra clean answer bit. -/
abbrev StripBitWorkspace (I : Type) (m b : ℕ) :=
  PolynomialWorkspace (Fin m) (I × ((Bool × Bool) × (Fin b → Bool)))

/-- Move the section and the extra bit to the two Boolean-oracle registers. -/
@[expose] def stripBitLayout (I : Type) (m b : ℕ) :
    (StripRawWorkspace I (StripCrossing m) b × Bool) ≃ StripBitWorkspace I m b where
  toFun z := ((z.1.2.1.1, z.2), (z.1.1, z.1.2.1.2, z.1.2.2))
  invFun z := ((z.2.1, (z.1.1, z.2.2.1), z.2.2.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Apply the fixed word selected by the extra bit, preserving that bit. -/
@[expose] def stripBitWordFlip {I : Type} {m b : ℕ} (zero one : Fin b → Bool)
    (z : StripBitWorkspace I m b) : StripBitWorkspace I m b :=
  (z.1, z.2.1, z.2.2.1, fun k => z.2.2.2 k ^^ (if z.1.2 then one k else zero k))

/-- The public code-word XOR is a reversible gate. -/
theorem strip_bit_word_flip_involutive {I : Type} {m b : ℕ} (zero one : Fin b → Bool) :
    Function.Involutive (stripBitWordFlip (I := I) (m := m) zero one) := by
  rintro ⟨⟨i,t⟩,u,a,v⟩
  change ((i,t),u,a,fun k =>
    (v k ^^ (if t then one k else zero k)) ^^ (if t then one k else zero k)) = _
  congr 3
  funext k
  simp

/-- Relabeling both indices of a unitary by the same basis equivalence
preserves its adjoint-product identity. -/
private theorem strip_relabel_unitary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) {U : Matrix A A ℂ}
    (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    relabelGate e U ∈ Matrix.unitaryGroup B ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  change (Matrix.reindex e e U)ᴴ * Matrix.reindex e e U = 1
  have hstar : (Matrix.reindex e e U)ᴴ = Matrix.reindex e e Uᴴ := by
    ext i j
    rfl
  rw [hstar]
  have hmul := map_mul (Matrix.reindexAlgEquiv ℂ ℂ e) Uᴴ U
  simp only [Matrix.coe_reindexAlgEquiv] at hmul
  rw [← hmul, hU, ← Matrix.coe_reindexAlgEquiv ℂ ℂ e, map_one]

/-- A public unitary remains unitary after appending the scratch bit
and moving the tensor factors into the Boolean query layout. -/
private theorem strip_relabel_tensor_one {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A × Bool ≃ B) {U : Matrix A A ℂ}
    (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    relabelGate e (TensorGate U (1 : Matrix Bool Bool ℂ)) ∈ Matrix.unitaryGroup B ℂ :=
  strip_relabel_unitary e (tensorGate_unitary hU (Submonoid.one_mem _))

section RawLower
variable {I : Type} [Fintype I] [DecidableEq I] {m b : ℕ}

/-- A raw tape for the encoded subfamily can be executed using the Boolean
section oracle and public gates, with an initially zero scratch bit. -/
@[expose] noncomputable def stripWordToBit (zero one : Fin b → Bool) :
    Circuit (StripRawWorkspace I (StripCrossing m) b) → Circuit (StripBitWorkspace I m b)
  | [] => []
  | .gate U :: C => .gate (relabelGate (stripBitLayout I m b) (TensorGate U 1)) ::
      stripWordToBit zero one C
  | .query :: C => .query :: .gate (permMatrix (stripBitWordFlip zero one)) :: .query ::
      stripWordToBit zero one C

omit [Fintype I] in
/-- Each simulated raw instruction charges exactly two Boolean queries. -/
theorem strip_word_to_bit_cost (zero one : Fin b → Bool)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b)) :
    QueryCount (stripWordToBit zero one C) = 2 * QueryCount C := by
  induction C with
  | nil => rfl
  | cons step C ih =>
    cases step <;> simp [stripWordToBit, ih, Nat.mul_add]

/-- Both public gates in the simulation preserve unitarity. -/
theorem strip_word_to_bit_unitary (zero one : Fin b → Bool)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b)) (h : IsUnitaryCircuit C) :
    IsUnitaryCircuit (stripWordToBit zero one C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons step C ih =>
    cases step with
    | gate U =>
      obtain ⟨hu,hc⟩ := (isUnitaryCircuit_gate U C).mp h
      simp only [stripWordToBit, isUnitaryCircuit_gate]
      refine ⟨?_, ih hc⟩
      exact strip_relabel_tensor_one (stripBitLayout I m b) hu
    | query =>
      simp only [stripWordToBit, isUnitaryCircuit_query, isUnitaryCircuit_gate]
      exact ⟨permMatrix_unitary (strip_bit_word_flip_involutive zero one),
        ih ((isUnitaryCircuit_query C).mp h)⟩

/-- In the Boolean workspace, the oracle XORs the extra bit and leaves the
two rail bits and the raw answer word untouched. -/
theorem strip_workspace_bit_apply (x : Fin m → Bool)
    (ψ : QState (StripBitWorkspace I m b)) (z : StripBitWorkspace I m b) :
    ApplyGate (workspaceBitOracle x) ψ z = ψ (BitFlip x z.1,z.2) := by
  have eq : (workspaceBitOracle x : Matrix (StripBitWorkspace I m b) _ ℂ) =
      permMatrix (fun z : StripBitWorkspace I m b => (BitFlip x z.1,z.2)) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [workspaceBitOracle, TensorGate, Matrix.kroneckerMap_apply, BitOracleOn,
      permMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [eq]
  apply applyGate_permMatrix
  intro v
  simp only [bitFlip_involutive x v.1]

/-- The simulation preserves all final amplitudes of the actual raw tape
and cleans its one extra bit on the same run. -/
theorem strip_word_to_bit_run (zero one : Fin b → Bool) (x : Fin m → Bool)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b))
    (ψ : QState (StripRawWorkspace I (StripCrossing m) b)) :
    let e := stripBitLayout I m b
    let clean := Qatlib.Foundations.PureStateMath.Ket false
    Run (workspaceBitOracle x) (stripWordToBit zero one C) (relabelState e (TensorState ψ clean)) =
      relabelState e (TensorState (Run (permMatrix (stripRawFlip (stripHardWords zero one x))) C ψ) clean) := by
  dsimp only
  induction C generalizing ψ with
  | nil => rfl
  | cons step C ih =>
    cases step with
    | gate U =>
      simp only [stripWordToBit, Run, applyGate_relabelGate, applyGate_tensorGate, applyGate_one]
      exact ih _
    | query =>
      simp only [stripWordToBit, Run]
      rw [← ih]
      congr 1
      funext z
      rw [strip_workspace_bit_apply, applyGate_permMatrix (strip_bit_word_flip_involutive zero one),
        strip_workspace_bit_apply]
      rcases z with ⟨⟨i,t⟩,u,a,w⟩
      change _ = ApplyGate (permMatrix (stripRawFlip (stripHardWords zero one x))) ψ (u,(i,a),w) *
        Qatlib.Foundations.PureStateMath.Ket false t
      rw [applyGate_permMatrix (strip_raw_flip_involutive (stripHardWords zero one x))]
      cases hx : x i <;> cases t <;>
        simp [BitFlip,stripBitWordFlip,relabelState,stripBitLayout,TensorState,stripRawFlip,
          stripHardWords, Qatlib.Foundations.PureStateMath.Ket,hx]

/-- Observing the raw components gives exactly the original event
probability after the paid simulation. -/
theorem strip_word_to_bit_measure (zero one : Fin b → Bool) (x : Fin m → Bool)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b))
    (ψ : QState (StripRawWorkspace I (StripCrossing m) b))
    (event : StripRawWorkspace I (StripCrossing m) b → Prop) [DecidablePred event] :
    let e := stripBitLayout I m b
    let clean := Qatlib.Foundations.PureStateMath.Ket false
    MeasureProb (Run (workspaceBitOracle x) (stripWordToBit zero one C)
      (relabelState e (TensorState ψ clean))) (Finset.univ.filter fun j => event (e.symm j).1) =
    MeasureProb (Run (permMatrix (stripRawFlip (stripHardWords zero one x))) C ψ)
      (Finset.univ.filter event) := by
  dsimp only
  rw [strip_word_to_bit_run]
  let e := stripBitLayout I m b
  have mapped : (Finset.univ.filter (fun j : StripRawWorkspace I (StripCrossing m) b × Bool =>
      event j.1)).map e.toEmbedding =
      Finset.univ.filter (fun j => event (e.symm j).1) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      change event (e.symm (e i)).1
      rwa [Equiv.symm_apply_apply]
    · intro hj
      exact ⟨e.symm j, hj, Equiv.apply_symm_apply _ _⟩
  rw [← mapped, measureProb_relabelState, strip_raw_word_measure]

end RawLower

/-- The exact physical resistance of a symmetric word table is its
calibrated series value. -/
theorem strip_hard_words_resistance {m b : ℕ} (D : ℕ) (zero one : Fin b → Bool)
    (x : Fin m → Bool)
    (pos : ∀ e, 0 < stripWordWeight D (stripHardWords zero one x e)) :
    stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (stripHardWords zero one x e)) pos) =
      1 + ∑ i, 1 / (4 * stripWordWeight D (if x i then one else zero)) := by
  let a : Fin m → ℝ := fun i => stripWordWeight D (if x i then one else zero)
  have hw : (fun e : StripCrossing m => stripWordWeight D (stripHardWords zero one x e)) =
      (fun e : StripCrossing m => a e.1) := by
    funext e
    rfl
  have ha (i : Fin m) : 0 < a i := by simpa only [congrFun hw] using pos (i,false,false)
  have eq : ∀ (weights : StripCrossing m → ℝ) (p : ∀ e, 0 < weights e),
      weights = (fun e => a e.1) →
      stripPortDrop (asymmetricStripSolve weights p) = 1 + ∑ i, 1/(4*a i) := by
    rintro _ _ rfl
    exact asymmetric_strip_symmetric_port a ha
  exact eq _ pos hw

/-- A uniform resistance decoder in the raw XOR word model must pay the
discovery and saturated precision costs of the corresponding Boolean families.
The same raw tape, initial state and readout are used in both reductions. -/
theorem strip_raw_quantum_lower {I : Type} [Fintype I] [DecidableEq I]
    {m b : ℕ} (hm : 8 ≤ m) (D : ℕ) (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R)
    (hε : 0 < ε) (hmax : ε ≤ 1/100)
    (strong reduced weak : Fin b → Bool)
    (strongVal : stripWordWeight D strong = 1) (reducedVal : stripWordWeight D reduced = 3/4)
    (weakVal : stripWordWeight D weak = 1/R)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b))
    (ψ : QState (StripRawWorkspace I (StripCrossing m) b))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : StripRawWorkspace I (StripCrossing m) b → ℝ)
    (precise : ∀ x (pos : ∀ e, 0 < stripWordWeight D (stripHardWords strong reduced x e)),
      let raw := stripHardWords strong reduced x
      let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
      (2 : ℝ)/3 ≤ MeasureProb (Run (permMatrix (stripRawFlip raw)) C ψ)
        (Finset.univ.filter fun y => |decode y - value| ≤ ε * value))
    (discover : ∀ x, (x = (fun _ => false) ∨ ∃ j, x = singleWeak j) →
      ∀ (pos : ∀ e, 0 < stripWordWeight D (stripHardWords strong weak x e)),
      let raw := stripHardWords strong weak x
      let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
      (2 : ℝ)/3 ≤ MeasureProb (Run (permMatrix (stripRawFlip raw)) C ψ)
        (Finset.univ.filter fun y => |decode y - value| ≤ ε * value)) :
    min (m : ℝ) (1/ε) ≤ 200 * (QueryCount C : ℝ) ∧
      Real.sqrt m ≤ 24 * (QueryCount C : ℝ) := by
  classical
  let e := stripBitLayout I m b
  let input := relabelState e (TensorState ψ (Qatlib.Foundations.PureStateMath.Ket false))
  let output := fun y : StripBitWorkspace I m b => decode (e.symm y).1
  have norm : Normalized input := normalized_relabelState e
    (normalized_tensorState normalized (normalized_ket false))
  constructor
  · have bound := strip_quantum_precision_lower m hm ε hε hmax (stripWordToBit strong reduced C)
      input (strip_word_to_bit_unitary strong reduced C unitary) norm output (by
        intro x
        have hp (a : StripCrossing m) :
            0 < stripWordWeight D (stripHardWords strong reduced x a) := by
          cases h : x a.1 <;> norm_num [stripHardWords,h,strongVal,reducedVal]
        have hcal := strip_hard_words_resistance D strong reduced x hp
        have hvalue : (1 + ∑ i, 1/(4*stripWordWeight D (if x i then reduced else strong))) =
            stripResistance m x := by
          unfold stripResistance
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          cases x i <;> simp [strongVal,reducedVal]
        have p := precise x hp
        dsimp only at p
        rw [hcal,hvalue] at p
        rw [show TensorGate (BitOracleOn x) (1 : Matrix _ _ ℂ) = workspaceBitOracle x from rfl]
        exact p.trans_eq (strip_word_to_bit_measure strong reduced x C ψ
          (fun z => |decode z - stripResistance m x| ≤ ε * stripResistance m x)).symm)
    rw [strip_word_to_bit_cost, Nat.cast_mul, Nat.cast_ofNat] at bound
    linarith
  · have bound := strip_quantum_discovery_lower m R ε hR (by linarith)
      (stripWordToBit strong weak C) input (strip_word_to_bit_unitary strong weak C unitary)
      norm output (by
        intro x hx
        have Rpos : 0 < R := lt_of_lt_of_le (by positivity) hR
        have hp (a : StripCrossing m) :
            0 < stripWordWeight D (stripHardWords strong weak x a) := by
          cases h : x a.1 <;> simp [stripHardWords,h,strongVal,weakVal,Rpos]
        have hcal := strip_hard_words_resistance D strong weak x hp
        let value := 1 + ∑ i, 1/(4*symmetricSection R x (fun _ => false) i)
        have hvalue : (1 + ∑ i, 1/(4*stripWordWeight D (if x i then weak else strong))) = value := by
          unfold value
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          cases h : x i <;> simp [symmetricSection,h,strongVal,weakVal]
        have p := discover x hx hp
        dsimp only at p
        rw [hcal,hvalue] at p
        exact p.trans_eq (strip_word_to_bit_measure strong weak x C ψ
          (fun z => |decode z - value| ≤ ε * value)).symm)
    rw [strip_word_to_bit_cost, Nat.cast_mul, Nat.cast_ofNat] at bound
    linarith

/-- A classical adaptive algorithm branches on the full word returned at
each physical crossing. -/
inductive StripRawTree (m b : ℕ) (Y : Type)
  | halt : Y → StripRawTree m b Y
  | ask : StripCrossing m → ((Fin b → Bool) → StripRawTree m b Y) → StripRawTree m b Y

/-- Execute a classical raw word query tree and count visited query nodes. -/
@[expose] def runStripRawTree {m b : ℕ} {Y : Type} (raw : StripCrossing m → Fin b → Bool) :
    StripRawTree m b Y → Y × ℕ
  | .halt y => (y, 0)
  | .ask e next =>
    let r := runStripRawTree raw (next (raw e))
    (r.1, r.2+1)

/-- On encoded Boolean inputs, a classical raw query visits exactly one
Boolean query in the simulated tree. -/
@[expose] def stripRawTreeToBit {m b : ℕ} {Y : Type} (zero one : Fin b → Bool) :
    StripRawTree m b Y → BoolQueryTree (Fin m) Y
  | .halt y => .halt y
  | .ask e next =>
    .ask e.1 (stripRawTreeToBit zero one (next zero)) (stripRawTreeToBit zero one (next one))

/-- The selected branch and the count are both preserved by the classical
simulation, including arbitrary adaptive and repeated queries. -/
theorem strip_raw_tree_to_bit_run {m b : ℕ} {Y : Type} (zero one : Fin b → Bool)
    (x : Fin m → Bool) (tree : StripRawTree m b Y) :
    BoolQueryTree.Run x (stripRawTreeToBit zero one tree) =
      runStripRawTree (stripHardWords zero one x) tree := by
  induction tree with
  | halt y => rfl
  | ask e next ih =>
    cases h : x e.1 <;> simp [stripRawTreeToBit,BoolQueryTree.Run,runStripRawTree,stripHardWords,h,ih]

/-- A finite-seed randomized classical algorithm in the same raw word
model must make linearly many queries in the visible regime. -/
theorem strip_raw_classical_lower {m b : ℕ} {Ω : Type} [Fintype Ω]
    (D : ℕ) (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R) (hε : ε ≤ 1/4)
    (strong weak : Fin b → Bool) (strongVal : stripWordWeight D strong = 1)
    (weakVal : stripWordWeight D weak = 1/R)
    (weight : Ω → ℝ) (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (tree : Ω → StripRawTree m b ℝ) (T : ℕ)
    (budget : ∀ s, (runStripRawTree (stripHardWords strong weak (fun _ => false)) (tree s)).2 ≤ T)
    (correct : ∀ x, (x = (fun _ => false) ∨ ∃ j, x = singleWeak j) →
      ∀ (pos : ∀ e, 0 < stripWordWeight D (stripHardWords strong weak x e)),
      let raw := stripHardWords strong weak x
      let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
      (2 : ℝ)/3 ≤ ∑ s,
        if |(runStripRawTree raw (tree s)).1 - value| ≤ ε*value then weight s else 0) :
    (m : ℝ)/3 ≤ T := by
  apply strip_symmetric_classical_lower weight nonneg total (fun s => stripRawTreeToBit strong weak (tree s)) T
    (fun s => (congrArg Prod.snd (strip_raw_tree_to_bit_run strong weak (fun _ => false) (tree s))).le.trans
      (budget s)) R ε hR hε
  intro x hx
  have Rpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hp (a : StripCrossing m) : 0 < stripWordWeight D (stripHardWords strong weak x a) := by
    cases h : x a.1 <;> simp [stripHardWords,h,strongVal,weakVal,Rpos]
  have hcal := strip_hard_words_resistance D strong weak x hp
  have hvalue :
      (1 + ∑ i, 1/(4*stripWordWeight D (if x i then weak else strong))) =
        1 + ∑ i, 1/(4*symmetricSection R x (fun _ => false) i) := by
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp [symmetricSection,h,strongVal,weakVal]
  have p := correct x hx hp
  dsimp only at p ⊢
  rw [hcal,hvalue] at p
  simpa only [strip_raw_tree_to_bit_run] using p

/-- The independently weighted raw promise used by both the upper and
lower bounds. The weak classification is computed from the actual word. -/
@[expose] def stripRawPromise {m b : ℕ} (D : ℕ) (R : ℝ)
    (raw : StripCrossing m → Fin b → Bool) : Prop :=
  (Finset.univ.filter fun i => stripWordWeak D (raw (i,false,false)) = true).card ≤ 1 ∧
    (∀ e, stripWordWeak D (raw (e.1,false,false)) = true → stripWordWeight D (raw e) = 1/R) ∧
    (∀ e, stripWordWeak D (raw (e.1,false,false)) = false →
      (3/4 : ℝ) ≤ stripWordWeight D (raw e) ∧ stripWordWeight D (raw e) ≤ 1)

/-- Any word in the good weight interval fails the actual weak comparator. -/
private theorem strip_good_word_mark {b D : ℕ} (hD : 0 < D) (word : Fin b → Bool)
    (h : (3/4 : ℝ) ≤ stripWordWeight D word) : stripWordWeak D word = false := by
  cases e : stripWordWeak D word
  · rfl
  · have lt := (strip_word_weak_iff hD word).1 e
    linarith

/-- The precision hard family has no weak section and satisfies the
full independent-crossover promise. -/
theorem strip_raw_precision_promised {m b D : ℕ} (hD : 0 < D) (R : ℝ)
    (strong reduced : Fin b → Bool)
    (hs : stripWordWeight D strong = 1) (hr : stripWordWeight D reduced = 3/4)
    (x : Fin m → Bool) : stripRawPromise D R (stripHardWords strong reduced x) := by
  let raw := stripHardWords strong reduced x
  have val (e : StripCrossing m) :
      (3/4 : ℝ) ≤ stripWordWeight D (raw e) ∧ stripWordWeight D (raw e) ≤ 1 := by
    cases hx : x e.1 <;> norm_num [raw,stripHardWords,hx,hs,hr]
  have marker (i : Fin m) : stripWordWeak D (raw (i,false,false)) = false :=
    strip_good_word_mark hD _ (val (i,false,false)).1
  refine ⟨?_, fun e he => ?_, fun e _ => val e⟩
  · change (Finset.univ.filter fun i => stripWordWeak D (raw (i,false,false)) = true).card ≤ 1
    simp [marker]
  · rw [marker] at he
    contradiction

/-- The discovery hard family has the weak sections encoded by the
supplied mask, whose size is at most one. -/
theorem strip_raw_discovery_promised {m b D : ℕ} (hD : 0 < D) (R : ℝ) (hR : 4 ≤ R)
    (strong weak : Fin b → Bool)
    (hs : stripWordWeight D strong = 1) (hw : stripWordWeight D weak = 1/R)
    (x : Fin m → Bool) (single : x = (fun _ => false) ∨ ∃ j, x = singleWeak j) :
    stripRawPromise D R (stripHardWords strong weak x) := by
  let raw := stripHardWords strong weak x
  have goodWord : stripWordWeak D strong = false := strip_good_word_mark hD strong (by rw [hs]; norm_num)
  have weakWord : stripWordWeak D weak = true := (strip_word_weak_iff hD weak).2 (by
    rw [hw, div_lt_iff₀ (by linarith : 0 < R)]
    linarith)
  have marker (i : Fin m) : stripWordWeak D (raw (i,false,false)) = x i := by
    cases hx : x i <;> simp [raw,stripHardWords,hx,goodWord,weakWord]
  change (Finset.univ.filter fun i => stripWordWeak D (raw (i,false,false)) = true).card ≤ 1 ∧ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [marker]
    rcases single with h | ⟨j,h⟩
    · simp [h]
    · have eq : (Finset.univ.filter fun i => x i = true) = {j} := by
        ext i
        simp [h,singleWeak]
      simp [eq]
  · intro e he
    rw [marker] at he
    simpa [raw,stripHardWords,he] using hw
  · intro e he
    rw [marker] at he
    norm_num [raw,stripHardWords,he,hs]

/-- One algorithm correct throughout the same raw promise as the coarse
upper bound must pay both the quantum discovery and precision terms. -/
theorem strip_raw_quantum_lower_on_promise {I : Type} [Fintype I] [DecidableEq I]
    {m b : ℕ} (hm : 8 ≤ m) (D : ℕ) (hD : 0 < D) (R ε : ℝ)
    (hR : 4*((m : ℝ)+4) ≤ R) (hε : 0 < ε) (hmax : ε ≤ 1/100)
    (strong reduced weak : Fin b → Bool)
    (hs : stripWordWeight D strong = 1) (hr : stripWordWeight D reduced = 3/4)
    (hw : stripWordWeight D weak = 1/R)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b))
    (ψ : QState (StripRawWorkspace I (StripCrossing m) b))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : StripRawWorkspace I (StripCrossing m) b → ℝ)
    (correct : ∀ raw, stripRawPromise D R raw →
      ∀ (pos : ∀ e, 0 < stripWordWeight D (raw e)),
      let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
      (2 : ℝ)/3 ≤ MeasureProb (Run (permMatrix (stripRawFlip raw)) C ψ)
        (Finset.univ.filter fun y => |decode y - value| ≤ ε * value)) :
    Real.sqrt m + min (m : ℝ) (1/ε) ≤ 224 * (QueryCount C : ℝ) := by
  have high : 4 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨p,q⟩ := strip_raw_quantum_lower hm D R ε hR hε hmax strong reduced weak hs hr hw
    C ψ unitary normalized decode
    (fun x => correct _ (strip_raw_precision_promised hD R strong reduced hs hr x))
    (fun x hx => correct _ (strip_raw_discovery_promised hD R high strong weak hs hw x hx))
  linarith

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
