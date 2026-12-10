module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinJointMaterialLoad

/-!
# Public observation on the loaded material path


The observation column is embedded in the same clean nodal frame as the
paid path. A spectator bit carries the normalization component away
from the paid branch, so the overlap reads only the desired column.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MatrixAlgebra.TupleMatrices
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

private theorem gal_frame_sum (e : I ↪ H) (v : QState I) (f : H → ℂ → ℝ)
    (zero : ∀ x, f x 0 = 0) :
    (∑ x, f x ((adaptiveCoordinateMatrix e *ᵥ v) x)) = ∑ i, f (e i) (v i) := by
  calc
    _ = ∑ x ∈ Finset.univ.map e, f x ((adaptiveCoordinateMatrix e *ᵥ v) x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [adaptiveCoordinateMatrix_apply_outside]
      · exact zero x
      · intro i eq
        exact hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,eq⟩)
    _ = _ := by rw [Finset.sum_map]; simp only [adaptiveCoordinateMatrix_apply_image]

/-- The public observation scale allows a positive padding amplitude,
even when the finite observation column is zero. -/
@[expose] noncomputable def galObservationScale (obs : Matrix I Unit ℂ) : ℝ :=
  Real.sqrt (1 + ∑ i, ‖obs i ()‖^2)

omit [DecidableEq I] in
/-- The scaled observation can always be prepared at a positive scale. -/
theorem gal_observation_scale_pos (obs : Matrix I Unit ℂ) : 0 < galObservationScale obs := by
  unfold galObservationScale
  have hn : 0 ≤ ∑ i, ‖obs i ()‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Real.sqrt_pos.2 (by linarith)

/-- The true lane contains a padded basis state. The false lane
contains the scaled observation in the exact clean nodal frame. -/
noncomputable def galObservationReference (e : I ↪ H) (seed : H) (obs : Matrix I Unit ℂ) :
    QState (Bool × H) :=
  fun x => (galObservationScale obs : ℂ)⁻¹ *
    if x.1 then Qatlib.Foundations.PureStateMath.Ket seed x.2
    else (adaptiveCoordinateMatrix e *ᵥ fun i => obs i ()) x.2

/-- The padded observation is a normalized state for every public
observation column and every clean nodal embedding. -/
theorem gal_observation_reference_normalized (e : I ↪ H) (seed : H) (obs : Matrix I Unit ℂ) :
    Normalized (galObservationReference e seed obs) := by
  let τ := galObservationScale obs
  have hτ := gal_observation_scale_pos obs
  have square : τ^2 = 1 + ∑ i, ‖obs i ()‖^2 := by
    exact Real.sq_sqrt (by positivity)
  have padded : ∑ x : H, ‖Qatlib.Foundations.PureStateMath.Ket seed x‖^2 = 1 :=
    normalized_ket seed
  have clean := gal_frame_sum e (fun i => obs i ()) (fun _ z => ‖z‖^2)
    (fun _ => by simp)
  have invsq : ‖(τ : ℂ)⁻¹‖^2 = (τ^2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, inv_pow]
  unfold Normalized
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, galObservationReference,
    Bool.false_eq_true, ite_true, ite_false, norm_mul, mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum, padded, clean]
  change ‖(τ : ℂ)⁻¹‖^2 * 1 + ‖(τ : ℂ)⁻¹‖^2 * (∑ i, ‖obs i ()‖^2) = 1
  rw [invsq, ← mul_add, ← square, inv_mul_cancel₀ (pow_ne_zero _ hτ.ne')]

/-- A single public unitary prepares the normalized reference from
the same seed as the paid branch. -/
theorem gal_observation_prepare_exists (e : I ↪ H) (seed : H) (obs : Matrix I Unit ℂ) :
    ∃ V : Matrix (Bool × H) (Bool × H) ℂ, V ∈ Matrix.unitaryGroup _ ℂ ∧
      V *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,seed) = galObservationReference e seed obs := by
  let start : Unit ↪ Bool × H := ⟨fun _ => (false,seed), fun _ _ _ => Subsingleton.elim _ _⟩
  let E := adaptiveCoordinateMatrix start
  let F : Matrix (Bool × H) Unit ℂ := fun x _ => galObservationReference e seed obs x
  have gramE : Eᴴ * E = 1 := adaptiveCoordinateMatrix_gram start
  have gramF : Fᴴ * F = 1 := by
    ext i j
    cases i
    cases j
    change Inner (galObservationReference e seed obs) (galObservationReference e seed obs) = 1
    exact (normalized_iff_inner_self _).mp (gal_observation_reference_normalized e seed obs)
  have oneUnit : (1 : Matrix Unit Unit ℂ) = (@Matrix.one Unit ℂ (Classical.decEq _) _ _).one := by
    ext i j
    change (if i = j then (1 : ℂ) else 0) =
      @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0
    have decision : (inferInstance : Decidable (i = j)) = Classical.propDecidable (i = j) :=
      Subsingleton.elim _ _
    exact congrArg (fun d => @ite ℂ (i = j) d 1 0) decision
  obtain ⟨V, legal, action⟩ := adaptiveHistoryIsometries_transport
    (rectangularAction E (gramE.trans oneUnit)) (rectangularAction F (gramF.trans oneUnit))
  refine ⟨V, legal, ?_⟩
  have entry (G : Matrix (Bool × H) Unit ℂ) :
      G *ᵥ Qatlib.Foundations.PureStateMath.Ket () = fun x => G x () := by
    funext x
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  have out := congrArg (fun v : EuclideanSpace ℂ (Bool × H) => v.ofLp)
    (action (WithLp.toLp 2 (Qatlib.Foundations.PureStateMath.Ket ())))
  change V *ᵥ (E *ᵥ Qatlib.Foundations.PureStateMath.Ket ()) =
    F *ᵥ Qatlib.Foundations.PureStateMath.Ket () at out
  rw [entry,entry] at out
  have startColumn : (fun x => E x ()) = Qatlib.Foundations.PureStateMath.Ket (false,seed) := by
    funext x
    simp [E,start,adaptiveCoordinateMatrix,Qatlib.Foundations.PureStateMath.Ket,eq_comm]
  rw [startColumn] at out
  exact out

/-- The reference uses only the public observation and a clean seed. -/
noncomputable def galObservationPrepare (e : I ↪ H) (seed : H) (obs : Matrix I Unit ℂ) :
    Matrix (Bool × H) (Bool × H) ℂ :=
  Classical.choose (gal_observation_prepare_exists e seed obs)

/-- The physical reference gate prepares the padded observation. -/
theorem gal_observation_prepare (e : I ↪ H) (seed : H) (obs : Matrix I Unit ℂ) :
    galObservationPrepare e seed obs ∈ Matrix.unitaryGroup _ ℂ ∧
      galObservationPrepare e seed obs *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,seed) =
        galObservationReference e seed obs :=
  Classical.choose_spec (gal_observation_prepare_exists e seed obs)

/-- Lifting the paid word into the false lane preserves its actual
amplitudes and leaves the padding lane empty. -/
theorem gal_observation_paid_entry (O : Matrix H H ℂ) (word : List (AdjointStep H))
    (seed : H) (x : Bool × H) :
    (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (word.map galCheckpointLift) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,seed)) x =
      if x.1 then 0 else evaluate O word x.2 seed := by
  rw [gal_checkpoint_lift_eval, mulVec_ket_apply, tensorGate_apply]
  rcases x with ⟨b,x⟩
  cases b <;> simp

private theorem gal_real_scale_pair (τ : ℝ) (v w : ℂ) :
    (star ((τ : ℂ)⁻¹ * v) * w).re = τ⁻¹ * (star v * w).re := by
  rw [← Complex.ofReal_inv, star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc]
  simp [Complex.mul_re]

/-- The real overlap with the public reference reads the clean
observation column of the very same paid word. -/
theorem gal_observation_paid_overlap (e : I ↪ H) (seed : H) (obs : Matrix I Unit ℂ)
    (O : Matrix H H ℂ) (word : List (AdjointStep H)) :
    let live := evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) (word.map galCheckpointLift) *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,seed)
    let ref := galObservationPrepare e seed obs *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,seed)
    galObservationScale obs * (∑ x, (star (ref x) * live x).re) =
      galColumnPair obs ((evaluate O word).submatrix e (fun _ : Unit => seed)) := by
  dsimp only
  rw [(gal_observation_prepare e seed obs).2]
  simp_rw [gal_observation_paid_entry O word]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, galObservationReference,
    Bool.false_eq_true, ite_false, ite_true, mul_zero, Complex.zero_re,
    Finset.sum_const_zero, zero_add, gal_real_scale_pair, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (gal_observation_scale_pos obs).ne', one_mul]
  rw [gal_frame_sum e (fun i => obs i ()) (fun x z =>
    (star z * evaluate O word x seed).re) (fun _ => by simp)]
  simp only [galColumnPair, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Complex.re_sum]

omit [Fintype H] [DecidableEq H] [DecidableEq I] in
private theorem gal_column_pair_real_smul (obs v : Matrix I Unit ℂ) (a : ℝ) :
    galColumnPair obs ((a : ℂ) • v) = a * galColumnPair obs v := by
  simp [galColumnPair, Matrix.mul_smul, Matrix.smul_apply, Complex.mul_re]

local instance galObservationLoadPortEq (mode : GalLoadMode) (L r B : ℕ) :
    DecidableEq (GalFittedLoadPort mode L r B) := galProblemSpaceDecidableEq _ mode L B

/-- For every promised raw table and every direction slot, the
calibration is the overlap of the public reference and the actual paid
load/material word on the same saved-bit workspace. -/
theorem gal_joint_slot_overlap (mode : GalLoadMode) (L r B : ℕ)
    (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : ℕ) (field : Bool) (slot : Fin (k+1))
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let path := galNeumannPath k field slot
    let primitiveField := galNeumannLoadField k field slot
    let body := galJointPath mode L r B hr hL seed empty primitiveField path
    let word := body.map galCheckpointLift
    let mid := galSavedFrame (galJointMid mode L r B empty) path.length
    let start := galSavedFrame (galJointSeed mode L r B hL empty) path.length ()
    let O := galSavedOracle (galJointOracle mode L r B table) path.length
    let S := fittedComplexWhitening (L*mode.materials*r)
    let obs := Sᴴ * galFittedLoadColumn (galObservationField (L*mode.materials*r))
    let load := fun b => Sᴴ * galFittedLoadColumn (galProblemSource mode L r B hr b table)
    let P := fun b => fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table)
    let σ := galLoadScale (galFittedLoadMatrix mode L r hr)
    let ref := galObservationPrepare mid start obs *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,start)
    let live := evaluate (TensorGate (1 : Matrix Bool Bool ℂ) O) word *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,start)
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2*(k+1) ∧
      adjointGateCount word = 6*(k+1) ∧
      ((17/32 : ℝ)^k * σ * galObservationScale obs) * (∑ x, (star (ref x) * live x).re) =
        galColumnPair obs (galNeumannBranch (P false) (P true) (load false) (load true) k field slot) := by
  let path := galNeumannPath k field slot
  let b := galNeumannLoadField k field slot
  have len : path.length = k := gal_neumann_path_length k field slot
  obtain ⟨ok,q,g,corner⟩ := gal_joint_path mode L r B hr hL seed empty b path table promise
  obtain ⟨legality,queries,gates⟩ := gal_checkpoint_lift_resources _ ok
  dsimp only
  refine ⟨legality, queries.trans (q.trans (by rw [len])),
    gates.trans (g.trans (by rw [len])), ?_⟩
  rw [mul_assoc, gal_observation_paid_overlap, ← gal_column_pair_real_smul]
  rw [show ((((17/32 : ℝ)^k * galLoadScale (galFittedLoadMatrix mode L r hr)) : ℝ) : ℂ) =
      (17/32 : ℂ)^path.length * (galLoadScale (galFittedLoadMatrix mode L r hr) : ℂ) by
    rw [len]
    push_cast
    rfl]
  change galColumnPair _ (((17/32 : ℂ)^path.length * _) •
    (evaluate (galSavedOracle (galJointOracle mode L r B table) path.length)
      (galJointPath mode L r B hr hL seed empty b path)).submatrix
      (galSavedFrame (galJointMid mode L r B empty) path.length)
      (galSavedFrame (galJointSeed mode L r B hL empty) path.length)) = _
  rw [corner]
  unfold galNeumannBranch
  let D := fun a => fittedOracleDefect (L*mode.materials) r B hr seed a (galProblemMaterial table)
  let load := fun a => (fittedComplexWhitening (L*mode.materials*r))ᴴ *
    galFittedLoadColumn (galProblemSource mode L r B hr a table)
  change galColumnPair _ ((path.map D).prod * load b) =
    galColumnPair _ ((path.map (fun a => if a then D true else D false)).prod *
      (if b then load true else load false))
  have samePath : path.map D = path.map (fun a => if a then D true else D false) := by
    apply List.map_congr_left
    intro a _
    cases a <;> rfl
  rw [samePath]
  cases b <;> rfl

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
