module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLayeredCertificate
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLayerSchedule
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinLookupSandwich

/-!
# Paid initial Neumann level from the physical load word


At degree zero both settings are linear in one original load field.
The public weights are computed as the exact fitted, normalized
observation on the signed load basis. A single load rotation surrounded
by a query and its inverse encodes these weights in a true Born event.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The signed shape on the aligned fine grid of one original load
amplitude. This includes both opposite halves of a paired address. -/
@[expose] noncomputable def galProblemLoadBasis (mode : GalLoadMode) (L r : ℕ) (hr : 0 < r)
    (j : Fin L) (i : Fin ((L*mode.materials)*r)) : ℝ :=
  if galProblemLoadAddress mode L r hr i = j then
    if galProblemLoadNegative mode L r hr i then -1 else 1 else 0

theorem gal_problem_source_basis (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (field : Bool) :
    galProblemSource mode L r B hr field table =
      ∑ j, galLoadAmplitude B field (galProblemLoads table j) • galProblemLoadBasis mode L r hr j := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (galProblemLoadAddress mode L r hr i)]
  · let v := galLoadAmplitude B field (galProblemLoads table (galProblemLoadAddress mode L r hr i))
    let neg := galProblemLoadNegative mode L r hr i
    change (if neg then -v else v) = v * (if _ then (if neg then -1 else 1) else 0)
    rw [ite_eq_left rfl]
    split_ifs <;> ring
  · intro j _ hne
    simp [galProblemLoadBasis,Ne.symm hne]
  · simp

private theorem gal_assembled_load_sum {M : ℕ} {K : Type} [Fintype K]
    (coeff : K → ℝ) (field : K → Fin M → ℝ) :
    galFittedLoadColumn (∑ j, coeff j • field j) =
      ∑ j, (coeff j : ℂ) • galFittedLoadColumn (field j) := by
  ext i s
  cases s
  simp only [galFittedLoadColumn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.smul_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The fixed contribution per unit load amplitude, computed from its
actual nodal load rather than a second oracle or load lookup table. -/
@[expose] noncomputable def galInitialLevelWeight (mode : GalLoadMode) (L r : ℕ) (hr : 0 < r)
    (j : Fin L) : ℝ :=
  let M := (L*mode.materials)*r
  let S := fittedComplexWhitening M
  galColumnPair (Sᴴ*galFittedLoadColumn (galObservationField M))
    (Sᴴ*galFittedLoadColumn (galProblemLoadBasis mode L r hr j))

theorem gal_initial_level_sum (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (field : Bool) :
    galFittedLevelScore (L*mode.materials) r B hr seed (galProblemMaterial table)
      (galProblemSource mode L r B hr false table) (galProblemSource mode L r B hr true table)
      0 field =
    ∑ j, galInitialLevelWeight mode L r hr j * galLoadAmplitude B field (galProblemLoads table j) := by
  let S := fittedComplexWhitening ((L*mode.materials)*r)
  let J := Sᴴ*galFittedLoadColumn (galObservationField ((L*mode.materials)*r))
  have chosen :
      galFittedLevelScore (L*mode.materials) r B hr seed (galProblemMaterial table)
        (galProblemSource mode L r B hr false table) (galProblemSource mode L r B hr true table)
        0 field =
        galColumnPair J (Sᴴ*galFittedLoadColumn (galProblemSource mode L r B hr field table)) := by
    cases field <;> rfl
  rw [chosen, gal_problem_source_basis, gal_assembled_load_sum, Matrix.mul_sum, gal_column_pair_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.mul_smul, galInitialLevelWeight, galColumnPair, Matrix.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_comm _ _

abbrev GalLoadPayoffSpace (mode : GalLoadMode) (L B : ℕ) :=
  RoutedWordSpace (Fin L) (GalProblemAddress mode L) (GalProblemBit B)

abbrev GalLoadPayoffTail (mode : GalLoadMode) (L B : ℕ) :=
  (GalProblemAddress mode L × (GalProblemBit B → Bool)) × Bool

local instance loadPayoffTailEq (mode : GalLoadMode) (L B : ℕ) :
    DecidableEq (GalLoadPayoffTail mode L B) := by
  letI : DecidableEq (GalProblemBit B → Bool) := Fintype.decidablePiFintype
  infer_instance

@[expose] def galLoadLayout (mode : GalLoadMode) (L B : ℕ) :
    Fin L × GalLoadPayoffTail mode L B ≃ GalLoadPayoffSpace mode L B where
  toFun x := ((x.1,x.2.1),x.2.2)
  invFun x := (x.1.1,(x.1.2,x.2))
  left_inv _ := rfl
  right_inv _ := rfl

@[expose] noncomputable def galInitialPayoff (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (α : ℚ) (field : Bool) (j : Fin L) (w : GalProblemBit B → Bool) : ℝ :=
  (1+(L : ℝ)/(α : ℝ)*galInitialLevelWeight mode L r hr j *
    galLoadAmplitude B field (galProblemLoadBits w))/2

@[expose] noncomputable def galInitialLoadWord (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : GalProblemAddress mode L) (α : ℚ) (field : Bool) :
    List (AdjointStep (GalLoadPayoffSpace mode L B)) :=
  galWordLookup seed Sum.inr (fun j w => Real.sqrt (galInitialPayoff mode L r B hr α field j w)) ++
    [.gate (relabelGate (galLoadLayout mode L B) (TensorGate (QFTMatrix L) (1 : Matrix
      (GalLoadPayoffTail mode L B) (GalLoadPayoffTail mode L B) ℂ)))]

theorem gal_initial_load_word_resources (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (hL : 0 < L) (seed : GalProblemAddress mode L) (α : ℚ) (field : Bool) :
    let word := galInitialLoadWord mode L r B hr seed α field
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 4 := by
  have h := gal_word_lookup_resources seed Sum.inr
    (fun j w => Real.sqrt (galInitialPayoff mode L r B hr α field j w))
  rw [galInitialLoadWord]
  refine ⟨h.1.append ?_, by simp [h.2.1, adjointQueryCount], by simp [h.2.2, adjointGateCount]⟩
  intro V hv
  simp only [List.mem_singleton, AdjointStep.gate.injEq] at hv
  rw [hv]
  exact relabelGate_mem_unitary (tensorGate_unitary (qftMatrix_unitary hL) (Submonoid.one_mem _)) _

@[expose] def galInitialMarked (mode : GalLoadMode) (L B : ℕ) (seed : GalProblemAddress mode L) :
    Finset (GalLoadPayoffSpace mode L B) :=
  Finset.univ.map (galSeedEmbedding seed)

private theorem load_seed_frame_entry (mode : GalLoadMode) (L B : ℕ)
    (seed : GalProblemAddress mode L) (x : GalLoadPayoffSpace mode L B) (i : Fin L) :
    galSeedFrame seed x i = if x = galWordSeed seed i then 1 else 0 := by
  change (if galWordSeed seed i = x then (1 : ℂ) else 0) = _
  by_cases e : x = galWordSeed seed i
  · simp [e]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

private theorem load_seed_frame_read (mode : GalLoadMode) (L B : ℕ)
    (seed : GalProblemAddress mode L) (ψ : QState (GalLoadPayoffSpace mode L B)) (i : Fin L) :
    ((galSeedFrame seed)ᴴ *ᵥ ψ) i = ψ (galWordSeed seed i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (galWordSeed seed i)]
  · simp [Matrix.conjTranspose_apply, load_seed_frame_entry]
  · intro j _ hj
    simp [Matrix.conjTranspose_apply, load_seed_frame_entry, hj]
  · simp

set_option maxHeartbeats 1500000 in
/-- The marked probability of the actual load tape yields the signed
degree-zero scalar for either selected physical load field. -/
theorem gal_initial_load_paid_score (mode : GalLoadMode) (L r B : ℕ) (hL : 0 < L) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L)
    (α : ℚ) (hα : 0 < α)
    (weight : ∀ j, (L : ℝ)*|galInitialLevelWeight mode L r hr j| ≤ (α : ℝ)) (field : Bool) :
    ∀ table : GalProblemAddress mode L → GalProblemBit B → Bool, GalFittedProblemPromise table →
      (α : ℝ)*(2*galRawTarget (galInitialLoadWord mode L r B hr empty α field)
        (galWordSeed empty (⟨0,hL⟩ : Fin L)) (galInitialMarked mode L B empty) table-1) =
      galFittedLevelScore (L*mode.materials) r B hr seed (galProblemMaterial table)
        (galProblemSource mode L r B hr false table) (galProblemSource mode L r B hr true table)
        0 field := by
  intro table promised
  let payoff (i : Fin L) := galInitialPayoff mode L r B hr α field i (table (.inr i))
  have αpos : 0 < (α : ℝ) := by exact_mod_cast hα
  have loadCount_pos : 0 < (L : ℝ) := by exact_mod_cast hL
  have loadCount_ne : (L : ℝ) ≠ 0 := loadCount_pos.ne'
  have bounds (i : Fin L) : 0 ≤ payoff i ∧ payoff i ≤ 1 := by
    have amp : |galLoadAmplitude B field (galProblemLoadBits (table (.inr i)))| ≤ 1 :=
      promised.2.2.2 i field
    have w : |(L : ℝ)/(α : ℝ)*galInitialLevelWeight mode L r hr i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L : ℝ)/(α : ℝ))]
      rw [div_mul_eq_mul_div]
      exact (div_le_one αpos).mpr (weight i)
    have hw := (abs_le.mp (show |(L : ℝ)/(α : ℝ)*galInitialLevelWeight mode L r hr i *
        galLoadAmplitude B field (galProblemLoadBits (table (.inr i)))| ≤ 1 by
      rw [abs_mul]
      exact (mul_le_mul w amp (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
    unfold payoff galInitialPayoff
    exact ⟨by linarith, by linarith⟩
  let F : Matrix (GalLoadPayoffSpace mode L B) (Fin L) ℂ := galSeedFrame empty
  let U := evaluate (galWordOracle table) (galWordLookup empty Sum.inr
    (fun j w => Real.sqrt (galInitialPayoff mode L r B hr α field j w)))
  let U0 := relabelGate (galLoadLayout mode L B) (TensorGate (QFTMatrix L)
    (1 : Matrix (GalLoadPayoffTail mode L B) (GalLoadPayoffTail mode L B) ℂ))
  let z : Fin L := ⟨0,hL⟩
  let uniform : QState (Fin L) := fun _ => (Real.sqrt (L : ℝ) : ℂ)⁻¹
  have uniform_gate : U0 *ᵥ Ket (galWordSeed empty z) = F *ᵥ uniform := by
    ext x
    rcases x with ⟨⟨j,a,w⟩,b⟩
    rw [mulVec_ket_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · have e := congrFun (qftMatrix_ket_zero L hL) j
      change (QFTMatrix L *ᵥ Ket z) j = uniform j at e
      rw [mulVec_ket_apply] at e
      change QFTMatrix L j z = uniform j at e
      change QFTMatrix L j z * (1 : Matrix (GalLoadPayoffTail mode L B) (GalLoadPayoffTail mode L B) ℂ)
          ((a,w),b) ((empty,fun _ => false),false) = F ((j,a,w),b) j * uniform j
      simp only [e, F, load_seed_frame_entry, Matrix.one_apply]
      change uniform j * (if ((a,w),b) = ((empty,fun _ => false),false) then 1 else 0) =
        (if ((j,a,w),b) = ((j,empty,fun _ => false),false) then 1 else 0) * uniform j
      simp [mul_comm]
    · intro k _ hk
      simp only [F, load_seed_frame_entry]
      rw [ite_eq_right (fun e => hk (congrArg (fun v : GalLoadPayoffSpace mode L B => v.1.1) e).symm),
        zero_mul]
    · simp
  have clean : Fᴴ*U*F = diagonal (fun j => (Real.sqrt (payoff j) : ℂ)) :=
    gal_word_lookup_diagonal table empty Sum.inr
      (fun j w => Real.sqrt (galInitialPayoff mode L r B hr α field j w))
      (fun i => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (bounds i).2)
  have output : evaluate (galWordOracle table) (galInitialLoadWord mode L r B hr empty α field) *ᵥ
      Ket (galWordSeed empty z) = U *ᵥ (F *ᵥ uniform) := by
    unfold galInitialLoadWord
    rw [evaluate_append]
    simp only [evaluate, instructionMatrix, Matrix.mul_one]
    change (U*U0) *ᵥ Ket (galWordSeed empty z) = _
    rw [← Matrix.mulVec_mulVec, uniform_gate]
  have observation (i : Fin L) : (U *ᵥ (F *ᵥ uniform)) (galWordSeed empty i) =
      (Real.sqrt (payoff i) : ℂ) * uniform i := by
    rw [← load_seed_frame_read mode L B empty (U *ᵥ (F *ᵥ uniform)) i]
    change (Fᴴ *ᵥ (U *ᵥ (F *ᵥ uniform))) i = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, clean, Matrix.mulVec_diagonal]
  have mass : galRawTarget (galInitialLoadWord mode L r B hr empty α field)
      (galWordSeed empty z) (galInitialMarked mode L B empty) table = (∑ i, payoff i)/(L : ℝ) := by
    unfold galRawTarget galInitialMarked MeasureProb
    rw [output, Finset.sum_map, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    change ‖(U *ᵥ (F *ᵥ uniform)) (galWordSeed empty i)‖^2 = _
    rw [observation]
    simp only [uniform, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (bounds i).1,
      Real.sq_sqrt loadCount_pos.le, div_eq_mul_inv]
  rw [mass, gal_initial_level_sum]
  have form : (∑ i, payoff i) =
      ((L : ℝ)+(L : ℝ)/(α : ℝ) * ∑ i, galInitialLevelWeight mode L r hr i *
        galLoadAmplitude B field (galProblemLoads table i))/2 := by
    change (∑ i : Fin L, (1+(L : ℝ)/(α : ℝ)*galInitialLevelWeight mode L r hr i *
      galLoadAmplitude B field (galProblemLoads table i))/2) = _
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_assoc]
  rw [form]
  field_simp [loadCount_ne, αpos.ne']
  ring

/-- The initial paid word is an executable layer at the public
precision, with the same marked event in every repeated shot. -/
@[expose] noncomputable def galScheduledInitialLayer (mode : GalLoadMode) (L r B : ℕ)
    (hL : 0 < L) (hr : 0 < r) (empty : GalProblemAddress mode L) (ε α : ℚ)
    (hα : 0 < α) (field : Bool) : GalProblemLayer (Fin L) mode L B :=
  galScheduleLayer ε α hα 0 (galInitialLoadWord mode L r B hr empty α field)
    (galWordSeed empty ⟨0,hL⟩) (galInitialMarked mode L B empty)
    (gal_initial_load_word_resources mode L r B hr hL empty α field).1

theorem gal_scheduled_initial_layer (mode : GalLoadMode) (L r B : ℕ) (hL : 0 < L) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (ε α : ℚ) (hα : 0 < α)
    (weight : ∀ j, (L : ℝ)*|galInitialLevelWeight mode L r hr j| ≤ (α : ℝ)) (field : Bool) :
    let layer := galScheduledInitialLayer mode L r B hL hr empty ε α hα field
    (layer.tapes.map adjointQueryCount).sum = 322*(2*layer.grid-1) ∧
    ∀ table : GalProblemAddress mode L → GalProblemBit B → Bool, GalFittedProblemPromise table →
      layer.target table = galFittedLevelScore (L*mode.materials) r B hr seed
        (galProblemMaterial table) (galProblemSource mode L r B hr false table)
        (galProblemSource mode L r B hr true table) 0 field := by
  let layer := galScheduledInitialLayer mode L r B hL hr empty ε α hα field
  have q : adjointQueryCount layer.body = 2 :=
    (gal_initial_load_word_resources mode L r B hr hL empty α field).2.1
  refine ⟨layer.resources.1.trans ?_, gal_initial_load_paid_score mode L r B hL hr seed empty α hα weight field⟩
  rw [q, show layer.repetitions = 80 by rfl]
  ring

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
