module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedTaggedMaterial

/-!
# Multiplying physical corners with a fresh saved flag


Between two paid words, flip a fresh bit when the output leaves the
designated coordinate frame. The next word sees the original query
registers and cannot erase this bit.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {H : Type}

/-- This bit is a spectator for all subsequent queries. -/
@[expose] def galSaveClean (clean : H → Bool) (x : Bool × H) : Bool × H :=
  (x.1 ^^ !clean x.2, x.2)

/-- Recording frame membership is a reversible operation. -/
theorem gal_save_clean_involutive (clean : H → Bool) :
    Function.Involutive (galSaveClean clean) := by
  intro x
  rcases x with ⟨bit, h⟩
  cases bit <;> cases e : clean h <;> simp [galSaveClean, e]

variable [Fintype H] [DecidableEq H]

/-- Adjoin a spectator bit to one instruction. -/
@[expose] noncomputable def galCheckpointLift : AdjointStep H → AdjointStep (Bool × H)
  | .gate U => .gate (TensorGate (1 : Matrix Bool Bool ℂ) U)
  | .forward => .forward
  | .backward => .backward

/-- Both words still use the same physical oracle. Only the public
checkpoint instruction touches the additional spectator bit. -/
@[expose] noncomputable def galCheckpointWord (clean : H → Bool) (earlier later : List (AdjointStep H)) :
    List (AdjointStep (Bool × H)) :=
  later.map galCheckpointLift ++ .gate (permMatrix (galSaveClean clean)) ::
    earlier.map galCheckpointLift

/-- A lifted word acts as the original word with a spectator bit. -/
theorem gal_checkpoint_lift_eval (oracle : Matrix H H ℂ) (word : List (AdjointStep H)) :
    evaluate (TensorGate (1 : Matrix Bool Bool ℂ) oracle) (word.map galCheckpointLift) =
      TensorGate (1 : Matrix Bool Bool ℂ) (evaluate oracle word) := by
  induction word with
  | nil => exact tensorGate_one.symm
  | cons ins rest ih =>
    cases ins <;>
      simp only [evaluate, List.map_cons, instructionMatrix, galCheckpointLift, ih,
        tensorGate_conjTranspose, Matrix.conjTranspose_one, tensorGate_mul, Matrix.one_mul]

/-- The marked corner is the product with an exact intermediate frame
projection. Contributions from every dirty intermediate label vanish. -/
theorem gal_checkpoint_word_entry (clean : H → Bool) (oracle : Matrix H H ℂ)
    (earlier later : List (AdjointStep H)) (out input : H) :
    evaluate (TensorGate (1 : Matrix Bool Bool ℂ) oracle)
      (galCheckpointWord clean earlier later) (false,out) (false,input) =
    ∑ j : H, if clean j then evaluate oracle later out j * evaluate oracle earlier j input else 0 := by
  rw [galCheckpointWord, evaluate_append]
  simp only [evaluate, instructionMatrix, gal_checkpoint_lift_eval]
  rw [← Matrix.mul_assoc]
  let U := evaluate oracle later
  let V := evaluate oracle earlier
  change (TensorGate (1 : Matrix Bool Bool ℂ) U * permMatrix (galSaveClean clean) *
      TensorGate (1 : Matrix Bool Bool ℂ) V)
    (false,out) (false,input) = _
  have first (y : Bool × H) :
      (TensorGate (1 : Matrix Bool Bool ℂ) U * permMatrix (galSaveClean clean))
        (false,out) y = TensorGate (1 : Matrix Bool Bool ℂ) U (false,out) (galSaveClean clean y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (galSaveClean clean y)]
    · simp [permMatrix]
    · intro x _ hx
      simp [permMatrix, hx]
    · simp
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, first,
    tensorGate_apply, Matrix.one_apply, ite_true, one_mul, Bool.true_eq_false, ite_false,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  cases hj : clean j <;> simp [galSaveClean, hj, U, V, tensorGate_apply]

/-- Adjoining a spectator bit preserves legality and the two word counts. -/
theorem gal_checkpoint_lift_resources (word : List (AdjointStep H)) (legal : WellFormedAdjointCircuit word) :
    WellFormedAdjointCircuit (word.map galCheckpointLift) ∧
    adjointQueryCount (word.map galCheckpointLift) = adjointQueryCount word ∧
    adjointGateCount (word.map galCheckpointLift) = adjointGateCount word := by
  induction word with
  | nil => simp [WellFormedAdjointCircuit, adjointQueryCount, adjointGateCount]
  | cons ins xs ih =>
    cases ins <;> simp only [WellFormedAdjointCircuit.gate_cons_iff,
      WellFormedAdjointCircuit.forward_cons_iff, WellFormedAdjointCircuit.backward_cons_iff]
      at legal
    · obtain ⟨w,q,g⟩ := ih legal.2
      refine ⟨?_,?_,?_⟩
      · exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
          ⟨tensorGate_unitary (Submonoid.one_mem _) legal.1,w⟩
      · simp only [List.map_cons, galCheckpointLift, adjointQueryCount, q]
      · simp only [List.map_cons, galCheckpointLift, adjointGateCount, g]
    · obtain ⟨w,q,g⟩ := ih legal
      simp [galCheckpointLift, adjointQueryCount, adjointGateCount, w, q, g]
    · obtain ⟨w,q,g⟩ := ih legal
      simp [galCheckpointLift, adjointQueryCount, adjointGateCount, w, q, g]

/-- A checkpoint costs one public operation. Lifting the two words
does not change which original queries are executed. -/
theorem gal_checkpoint_word_resources (clean : H → Bool) (earlier later : List (AdjointStep H))
    (he : WellFormedAdjointCircuit earlier) (hl : WellFormedAdjointCircuit later) :
    let word := galCheckpointWord clean earlier later
    WellFormedAdjointCircuit word ∧
    adjointQueryCount word = adjointQueryCount earlier + adjointQueryCount later ∧
    adjointGateCount word = adjointGateCount earlier + adjointGateCount later + 1 := by
  obtain ⟨we,qe,ge⟩ := gal_checkpoint_lift_resources earlier he
  obtain ⟨wl,ql,gl⟩ := gal_checkpoint_lift_resources later hl
  refine ⟨wl.append ?_,?_,?_⟩
  · rw [WellFormedAdjointCircuit.gate_cons_iff]
    exact ⟨permMatrix_unitary (gal_save_clean_involutive clean),we⟩
  · simp [galCheckpointWord, adjointQueryCount_append, adjointQueryCount, qe, ql, Nat.add_comm]
  · simp [galCheckpointWord, adjointGateCount_append, adjointGateCount, ge, gl]
    omega

/-- The clean nodal frame consists of precisely the selected coordinate
labels. Its complement is saved in the fresh checkpoint bit. -/
@[expose] def galFrameCheck {J : Type} [Fintype J] (e : J ↪ H) (x : H) : Bool :=
  decide (x ∈ Finset.univ.map e)

omit [Fintype H] in
/-- The predicate recognizes exactly the image of the frame embedding. -/
theorem gal_frame_check_iff {J : Type} [Fintype J] (e : J ↪ H) (x : H) :
    galFrameCheck e x = true ↔ x ∈ Set.range e := by
  simp [galFrameCheck, Finset.mem_map, Set.mem_range]

/-- Compression to a coordinate frame selects the corresponding submatrix. -/
theorem gal_compress_coordinate {J : Type} (e : J ↪ H) (U : Matrix H H ℂ) :
    (adaptiveCoordinateMatrix e)ᴴ * U * adaptiveCoordinateMatrix e = U.submatrix e e := by
  have entry (x : H) (j : J) :
      adaptiveCoordinateMatrix e x j = (if x = e j then (1 : ℂ) else 0) := by
    simp [adaptiveCoordinateMatrix, eq_comm]
  ext i j
  have left (p : H) : ((adaptiveCoordinateMatrix e)ᴴ * U) i p = U (e i) p := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · simp [Matrix.conjTranspose_apply, entry]
    · intro x _ h
      simp [Matrix.conjTranspose_apply, entry, h]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [entry, left]
  · intro x _ h
    simp [entry, h]
  · simp

/-- The checkpoint computes multiplication of the two coordinate
compressions in the same saved-zero sector. -/
theorem gal_checkpoint_frame_product {J : Type} [Fintype J] (e : J ↪ H)
    (oracle : Matrix H H ℂ) (earlier later : List (AdjointStep H)) :
    let E := adaptiveCoordinateMatrix e
    let F := adaptiveCoordinateMatrix (e.trans ⟨fun x => (false,x), fun _ _ h => congrArg Prod.snd h⟩)
    Fᴴ * evaluate (TensorGate (1 : Matrix Bool Bool ℂ) oracle)
      (galCheckpointWord (galFrameCheck e) earlier later) * F =
      (Eᴴ * evaluate oracle later * E) * (Eᴴ * evaluate oracle earlier * E) := by
  dsimp only
  rw [gal_compress_coordinate, gal_compress_coordinate, gal_compress_coordinate]
  ext i j
  change evaluate _ _ (false,e i) (false,e j) = _
  rw [gal_checkpoint_word_entry, Matrix.mul_apply]
  simp only [galFrameCheck, decide_eq_true_eq, Matrix.submatrix_apply]
  rw [← Finset.sum_filter]
  have labels : Finset.univ.filter (fun x => x ∈ Finset.univ.map e) = Finset.univ.map e := by
    ext x
    simp
  rw [labels, Finset.sum_map]

/-- Test the tag and raw work registers: nodal label, public seed
address, zero query word, and false rotation flag. -/
@[expose] def galTaggedNodalCheck (mode : GalLoadMode) (L r B : ℕ)
    (empty : GalProblemAddress mode L) (x : GalTaggedMaterialSpace mode L r B) : Bool :=
  x.1.1.elim
    (fun _ => !x.2 && decide (empty = x.1.2.1) && decide (∀ b, false = x.1.2.2 b))
    (fun _ => false)

/-- The register checks select exactly the nodal coordinate frame. -/
theorem gal_tagged_nodal_check (mode : GalLoadMode) (L r B : ℕ) (empty : GalProblemAddress mode L) :
    galTaggedNodalCheck mode L r B empty = galFrameCheck (galTaggedMaterialInput mode L r B empty) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [gal_frame_check_iff]
  rcases x with ⟨⟨i | slot, a, w⟩, bit⟩
  · cases bit <;> simp [galTaggedNodalCheck, Set.mem_range, galTaggedMaterialInput,
      galSeedEmbedding, galWordSeed, funext_iff]
  · simp [galTaggedNodalCheck, Set.mem_range, galTaggedMaterialInput, galSeedEmbedding, galWordSeed]

/-- Disciplined composition of two actual physical material insertions
on the combined input oracle. Both directions are public choices. -/
@[expose] noncomputable def galTaggedCheckpointWord (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (first second : Bool) :
    List (AdjointStep (Bool × GalTaggedMaterialSpace mode L r B)) :=
  galCheckpointWord (galTaggedNodalCheck mode L r B empty)
    (galTaggedMaterialWord mode L r B hr seed empty first)
    (galTaggedMaterialWord mode L r B hr seed empty second)

/-- Two successive insertions have the exact ordered defect product
for the full raw-table promise, with four raw queries. In particular
the intermediate work labels cannot leave and reenter the clean frame. -/
theorem gal_tagged_checkpoint_product (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (first second : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let word := galTaggedCheckpointWord mode L r B hr seed empty first second
    let frame := adaptiveCoordinateMatrix ((galTaggedMaterialInput mode L r B empty).trans
      ⟨fun x => (false,x), fun _ _ h => congrArg Prod.snd h⟩)
    let result := ((17/32 : ℂ)^2) • (frameᴴ *
      evaluate (TensorGate (1 : Matrix Bool Bool ℂ) (galWordOracle table)) word * frame)
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 4 ∧ adjointGateCount word = 11 ∧
      result = fittedOracleDefect (L*mode.materials) r B hr seed second (galProblemMaterial table) *
        fittedOracleDefect (L*mode.materials) r B hr seed first (galProblemMaterial table) ∧
      ‖result‖ ≤ (17/32 : ℝ)^2 := by
  obtain ⟨w₁,q₁,g₁,c₁⟩ := gal_tagged_material_word mode L r B hr seed empty first table promise
  obtain ⟨w₂,q₂,g₂,c₂⟩ := gal_tagged_material_word mode L r B hr seed empty second table promise
  obtain ⟨w,q,g⟩ := gal_checkpoint_word_resources (galFrameCheck (galTaggedMaterialInput mode L r B empty))
    _ _ w₁ w₂
  dsimp only
  unfold galTaggedCheckpointWord
  rw [gal_tagged_nodal_check]
  refine ⟨w,q.trans (by rw [q₁,q₂]),g.trans (by rw [g₁,g₂]),?_⟩
  rw [gal_checkpoint_frame_product]
  have eq := congrArg₂ (· * ·) c₂ c₁
  rw [smul_mul_assoc, Matrix.mul_smul, smul_smul, ← pow_two] at eq
  refine ⟨eq,?_⟩
  rw [eq]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [pow_two]
  exact mul_le_mul (fitted_oracle_defect_norm _ r B hr seed second _ promise.1)
    (fitted_oracle_defect_norm _ r B hr seed first _ promise.1) (norm_nonneg _) (by norm_num)

/-- The clean checkpoint composes a rectangular load with later material
or observation operations. The seed and the output frame may differ. -/
theorem gal_neumann_checkpoint_rectangular {H I J K : Type}
    [Fintype H] [DecidableEq H] [Fintype I] (mid : I ↪ H)
    (input : J → H) (output : K → H) (O : Matrix H H ℂ)
    (earlier later : List (AdjointStep H)) :
    (evaluate (Qatlib.Foundations.PureStateMath.TensorGate (1 : Matrix Bool Bool ℂ) O)
      (galCheckpointWord (galFrameCheck mid) earlier later)).submatrix
        (fun i => (false,output i)) (fun j => (false,input j)) =
      ((evaluate O later).submatrix output mid) * ((evaluate O earlier).submatrix mid input) := by
  ext i j
  change evaluate _ _ (false,output i) (false,input j) = _
  rw [gal_checkpoint_word_entry, Matrix.mul_apply]
  simp only [galFrameCheck, decide_eq_true_eq, Matrix.submatrix_apply]
  rw [← Finset.sum_filter]
  have labels : Finset.univ.filter (fun x => x ∈ Finset.univ.map mid) = Finset.univ.map mid := by
    ext x
    simp
  rw [labels, Finset.sum_map]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
