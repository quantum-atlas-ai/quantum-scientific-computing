module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinSynchronizedSelect
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLayerSchedule

/-!
# Signed observation of synchronized branches


Uniformly prepare a selector and a sign bit. Run the paid branch on
one sign value and the public reference branch on the other. The
actual marked Born probability gives the signed mean of the overlaps.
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {G H : Type} [Fintype H] [DecidableEq H]

/-- Sign Hadamard acting on the sign bit while the selector and the
raw oracle workspace are spectators. -/
@[expose] noncomputable def galObservedMix (m : ℕ) :
    Matrix ((Fin m × Bool) × H) ((Fin m × Bool) × H) ℂ :=
  TensorGate (TensorGate (1 : Matrix (Fin m) (Fin m) ℂ) Hadamard) (1 : Matrix H H ℂ)

/-- Public preparation of the uniform selector and the sign bit. -/
@[expose] noncomputable def galObservedPrepare (m : ℕ) :
    Matrix ((Fin m × Bool) × H) ((Fin m × Bool) × H) ℂ :=
  TensorGate (TensorGate (QFTMatrix m) Hadamard) (1 : Matrix H H ℂ)

/-- The sign and selector are prepared and read on the same
synchronized paid word. -/
@[expose] noncomputable def galObservedWord {m : ℕ} (known : G → Fin m × Bool → Matrix H H ℂ)
    (code : List (GalSynchronizedInstruction G)) : List (AdjointStep ((Fin m × Bool) × H)) :=
  .gate (galObservedMix m) :: (galSynchronizedWord known code ++ [.gate (galObservedPrepare m)])

/-- Mark precisely the plus outcome, without measuring or conditioning
on the selected slot or success flags inside the branch workspace. -/
@[expose] def galObservedMarked (m : ℕ) : Finset ((Fin m × Bool) × H) :=
  Finset.univ.filter (fun x => x.1.2 = false)

omit [DecidableEq H] in
private theorem gal_obs_select_entry {m : ℕ} (U : Fin m × Bool → Matrix H H ℂ)
    (v : QState ((Fin m × Bool) × H)) (j : Fin m × Bool) (i : H) :
    (select U *ᵥ v) (j,i) = ∑ x, U j i x * v (j,x) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,select]

private theorem gal_obs_mixed_entry {m : ℕ} (v : QState ((Fin m × Bool) × H))
    (j : Fin m) (x : H) :
    (galObservedMix m *ᵥ v) ((j,false),x) =
      ((Real.sqrt 2 : ℂ)⁻¹) * (v ((j,false),x) + v ((j,true),x)) := by
  simp [galObservedMix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    TensorGate, Matrix.one_apply, hadamard_false_apply, mul_add, Finset.sum_add_distrib,
    add_comm]

private theorem gal_obs_prepared_entry {m : ℕ} (hm : 0 < m) (seed : H) (j : Fin m × Bool) (x : H) :
    (galObservedPrepare m *ᵥ Ket ((⟨0,hm⟩,false),seed)) (j,x) =
      ((Real.sqrt m : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * Ket seed x := by
  have col : (QFTMatrix m *ᵥ Ket (⟨0,hm⟩ : Fin m)) j.1 = (Real.sqrt m : ℂ)⁻¹ :=
    congrFun (qftMatrix_ket_zero m hm) j.1
  rw [Qatlib.Concepts.BlockEncoding.LinearCombination.mulVec_ket_apply] at col
  rw [Qatlib.Concepts.BlockEncoding.LinearCombination.mulVec_ket_apply]
  rcases j with ⟨j,b⟩
  simp [galObservedPrepare, tensorGate_apply, col, hadamard_apply_false, Matrix.one_apply,
    Qatlib.Foundations.PureStateMath.Ket]

private theorem gal_obs_energy (U : Matrix H H ℂ) (legal : U ∈ Matrix.unitaryGroup H ℂ)
    (seed : H) : ∑ i, ‖U i seed‖^2 = 1 := by
  have h := normalized_applyGate legal (normalized_ket seed)
  change (∑ i, ‖(U *ᵥ Ket seed) i‖^2) = 1 at h
  simpa only [Qatlib.Concepts.BlockEncoding.LinearCombination.mulVec_ket_apply] using h

private theorem gal_obs_sq (x y : ℂ) :
    ‖(x+y)/2‖^2 = (‖x‖^2 + ‖y‖^2 + 2*(star x*y).re)/4 := by
  simp only [norm_div, Complex.norm_ofNat, div_pow, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem gal_obs_state {m : ℕ} (hm : 0 < m) (seed : H) (O : Matrix H H ℂ)
    (known : G → Fin m × Bool → Matrix H H ℂ) (code : List (GalSynchronizedInstruction G))
    (j : Fin m) (x : H) :
    let branch := fun b => evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b))))
    (evaluate (parallelOracle (J := Fin m × Bool) O) (galObservedWord known code) *ᵥ
        Ket ((⟨0,hm⟩,false),seed)) ((j,false),x) =
      ((Real.sqrt m : ℂ)⁻¹) * ((branch false x seed + branch true x seed)/2) := by
  dsimp only
  simp only [galObservedWord, evaluate, instructionMatrix, evaluate_append,
    Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [gal_synchronized_word_eval, gal_obs_mixed_entry]
  have h (b : Bool) :
      ((select fun j => evaluate O (code.map (galInterpretSynchronized (fun g => known g j)))) *ᵥ
        (galObservedPrepare m *ᵥ Ket ((⟨0,hm⟩, false),seed))) ((j,b),x) =
        ((Real.sqrt m : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
          evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b)))) x seed := by
    rw [gal_obs_select_entry]
    simp_rw [gal_obs_prepared_entry hm]
    have entry := Qatlib.Concepts.BlockEncoding.LinearCombination.mulVec_ket_apply
      (evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b))))) seed x
    rw [← entry, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h false,h true]
  have root : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linear_combination ((Real.sqrt m : ℂ)⁻¹) *
    (evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,false)))) x seed +
      evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,true)))) x seed) * root

/-- Marked probability recovers the mean real overlap of the actual
two preparations read at each selector slot, with the original query
tokens paid once across that superposition. -/
theorem gal_observed_select_probability {m : ℕ} (hm : 0 < m) (seed : H) (O : Matrix H H ℂ)
    (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (known : G → Fin m × Bool → Matrix H H ℂ)
    (legal : ∀ g j, known g j ∈ Matrix.unitaryGroup H ℂ)
    (code : List (GalSynchronizedInstruction G)) :
    let branch := fun j b => evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b))))
    let run := evaluate (parallelOracle (J := Fin m × Bool) O) (galObservedWord known code) *ᵥ
      Ket ((⟨0,hm⟩,false),seed)
    2 * MeasureProb run (galObservedMarked m) - 1 =
      (∑ j : Fin m, ∑ x : H, (star (branch j false x seed) * branch j true x seed).re) / m := by
  let B := fun j b => evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b))))
  have branchLegal (j : Fin m) (b : Bool) :
      WellFormedAdjointCircuit (code.map (galInterpretSynchronized (fun g => known g (j,b)))) := by
    intro U hu
    obtain ⟨ins,_,eq⟩ := List.mem_map.mp hu
    cases ins with
    | gate a =>
      have equal : known a (j,b) = U := AdjointStep.gate.inj eq
      rw [← equal]
      exact legal a (j,b)
    | read => cases eq
    | unread => cases eq
  have en (j : Fin m) (b : Bool) : ∑ x, ‖B j b x seed‖^2 = 1 :=
    gal_obs_energy _ ((branchLegal j b).evaluate_unitary hO) _
  have hinv : ‖(Real.sqrt m : ℂ)⁻¹‖^2 = (m : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have prob :
      MeasureProb (evaluate (parallelOracle (J := Fin m × Bool) O) (galObservedWord known code) *ᵥ
        Ket ((⟨0,hm⟩,false),seed)) (galObservedMarked (H := H) m) =
      ∑ j : Fin m, (m : ℝ)⁻¹ * ((1 + ∑ x, (star (B j false x seed) * B j true x seed).re)/2) := by
    simp only [galObservedMarked, MeasureProb, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.true_eq_false, ite_false, ite_true, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [BornProb, gal_obs_state hm seed O known code, norm_mul, mul_pow, hinv, gal_obs_sq]
    rw [← Finset.mul_sum]
    congr 1
    change (∑ x, (‖B j false x seed‖^2 + ‖B j true x seed‖^2 +
      2 * (star (B j false x seed) * B j true x seed).re)/4) = _
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, en]
    ring
  dsimp only
  rw [prob]
  simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change _ = (∑ j, ∑ x, (star (B j false x seed) * B j true x seed).re) / m
  field_simp
  ring

/-- Uniform calibration errors in the slot overlaps are averaged by the
Born measurement. The selector cardinality does not amplify this error. -/
theorem gal_observed_select_error {m : ℕ} (hm : 0 < m) (seed : H) (O : Matrix H H ℂ)
    (hO : O ∈ Matrix.unitaryGroup H ℂ) (known : G → Fin m × Bool → Matrix H H ℂ)
    (legal : ∀ g j, known g j ∈ Matrix.unitaryGroup H ℂ)
    (code : List (GalSynchronizedInstruction G)) (target : Fin m → ℝ) (δ : ℝ)
    (calibration : ∀ j,
      let branch := fun b => evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b))))
      |(∑ x, (star (branch false x seed) * branch true x seed).re) - target j| ≤ δ) :
    let run := evaluate (parallelOracle (J := Fin m × Bool) O) (galObservedWord known code) *ᵥ
      Ket ((⟨0,hm⟩,false),seed)
    |(2 * MeasureProb run (galObservedMarked m) - 1) - (∑ j, target j)/m| ≤ δ := by
  dsimp only
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [gal_observed_select_probability hm seed O hO known legal code,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hmR, div_le_iff₀ hmR]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun j _ => calibration j).trans_eq (by
    simp [mul_comm])

/-- The two interference bookends increase only the public gate count. -/
theorem gal_observed_select_resources {m : ℕ} (hm : 0 < m)
    (known : G → Fin m × Bool → Matrix H H ℂ)
    (legal : ∀ g j, known g j ∈ Matrix.unitaryGroup H ℂ)
    (code : List (GalSynchronizedInstruction G)) (slot : Fin m × Bool) :
    let w := galObservedWord known code
    let b := code.map (galInterpretSynchronized (fun g => known g slot))
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = adjointQueryCount b ∧
      adjointGateCount w = adjointGateCount b + 2 := by
  obtain ⟨h,q,g⟩ := gal_synchronized_word_resources known legal code slot
  have mix : galObservedMix (H := H) m ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary) (Submonoid.one_mem _)
  have prep : galObservedPrepare (H := H) m ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (tensorGate_unitary (qftMatrix_unitary hm) hadamard_unitary) (Submonoid.one_mem _)
  dsimp only
  refine ⟨(WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
    ⟨mix,h.append ((WellFormedAdjointCircuit.gate_cons_iff _ _).mpr ⟨prep,.nil⟩)⟩,?_,?_⟩
  · simp [galObservedWord, adjointQueryCount, adjointQueryCount_append, q]
  · simp [galObservedWord, adjointGateCount, adjointGateCount_append, g]

/-- The emitted Neumann skeleton and the final interference use the
same paid oracle positions at every selector slot. -/
theorem gal_observed_neumann_resources (k : ℕ)
    (known : GalNeumannPosition → Fin (k+1) × Bool → Matrix H H ℂ)
    (legal : ∀ g j, known g j ∈ Matrix.unitaryGroup H ℂ) :
    let w := galObservedWord known (galNeumannSkeleton k)
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2*(k+1) ∧
      adjointGateCount w = 6*k+8 := by
  let j : Fin (k+1) × Bool := (0,false)
  have counts := gal_synchronized_counts_eval (fun g => known g j) (galNeumannSkeleton k) 0 0
  rw [gal_neumann_skeleton_counts, Nat.zero_add, Nat.zero_add] at counts
  obtain ⟨legalWord,queryCount,gateCount⟩ :=
    gal_observed_select_resources (Nat.zero_lt_succ k) known legal (galNeumannSkeleton k) j
  exact ⟨legalWord,queryCount.trans (congrArg Prod.fst counts.symm),
    gateCount.trans (congrArg (fun counts : ℕ × ℕ => counts.2 + 2) counts.symm)⟩

/-- A signed scalar is recovered from the measured SELECT tape once
the two branches' physical overlap has been identified at each slot.
The tangent scale includes exactly the selector cardinality. -/
theorem gal_observed_neumann_score {I : Type} [Fintype I] [DecidableEq I]
    (k : ℕ) (field : Bool) (seed : H) (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (known : G → Fin (k+1) × Bool → Matrix H H ℂ)
    (legal : ∀ g j, known g j ∈ Matrix.unitaryGroup H ℂ)
    (code : List (GalSynchronizedInstruction G)) (P D : Matrix I I ℂ)
    (g p obs : Matrix I Unit ℂ) (κ : ℝ)
    (corner : ∀ j : Fin (k+1),
      let branch := fun b => evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,b))))
      κ * (∑ x : H, (star (branch false x seed) * branch true x seed).re) =
        galColumnPair obs (galNeumannBranch P D g p k field j)) :
    let run := evaluate (parallelOracle (J := Fin (k+1) × Bool) O) (galObservedWord known code) *ᵥ
      Ket ((⟨0,Nat.zero_lt_succ k⟩,false),seed)
    (if field then ((k+1 : ℕ) : ℝ)*κ else κ) * (2 * MeasureProb run (galObservedMarked (k+1)) - 1) =
      galColumnPair obs (if field then (galFittedJetLevel P D g p k).2
        else (galFittedJetLevel P D g p k).1) := by
  dsimp only
  rw [gal_observed_select_probability (Nat.zero_lt_succ k) seed O hO known legal code]
  have hn : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  let overlap := fun j : Fin (k+1) =>
    ∑ x : H, (star (evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,false)))) x seed) *
      evaluate O (code.map (galInterpretSynchronized (fun g => known g (j,true)))) x seed).re
  change (if field then ((k+1 : ℕ) : ℝ)*κ else κ) * ((∑ j, overlap j)/_) = _
  cases field
  · change κ * ((∑ j, overlap j)/((k+1 : ℕ) : ℝ)) = _
    rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [show ∀ j, κ * overlap j = galColumnPair obs (galNeumannBranch P D g p k false j) from corner,
      gal_neumann_primal_branch P D g p k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn
  · change ((k+1 : ℕ) : ℝ)*κ * ((∑ j, overlap j)/((k+1 : ℕ) : ℝ)) = _
    rw [show ((k+1 : ℕ) : ℝ)*κ * ((∑ j, overlap j)/((k+1 : ℕ) : ℝ)) =
        κ*(∑ j, overlap j) by field_simp]
    rw [Finset.mul_sum]
    simp_rw [show ∀ j, κ * overlap j = galColumnPair obs (galNeumannBranch P D g p k true j) from corner]
    rw [← gal_column_pair_sum, gal_neumann_tangent_sum]
    rfl

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
