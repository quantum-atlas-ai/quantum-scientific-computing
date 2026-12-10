module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinCleanCheckpoint

/-!
# Products of material insertions on the original port


Each multiplication saves one clean-frame test in a fresh bit. Any
public sequence of baseline and directional insertions thus gives the
associated ordered Neumann product on the full promise class.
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

/-- The same raw working register with a fresh bit for each multiplication. -/
@[expose] def GalCheckpointSpace (H : Type) : ℕ → Type
  | 0 => H
  | n+1 => Bool × GalCheckpointSpace H n

instance galCheckpointSpaceFintype {H : Type} [Fintype H] :
    (n : ℕ) → Fintype (GalCheckpointSpace H n)
  | 0 => inferInstanceAs (Fintype H)
  | n+1 => haveI := galCheckpointSpaceFintype (H := H) n
    inferInstanceAs (Fintype (Bool × GalCheckpointSpace H n))

/-- Compare the saved bits directly, without building a comparison closure at each depth. -/
@[expose] def galCheckpointSpaceEqDirect {H : Type} [DecidableEq H] :
    (n : ℕ) → (x y : GalCheckpointSpace H n) → Decidable (x = y)
  | 0, x, y => inferInstanceAs (Decidable (x = y))
  | n+1, x, y =>
    if h : x.1 = y.1 then
      match galCheckpointSpaceEqDirect n x.2 y.2 with
      | isTrue t => isTrue (Prod.ext h t)
      | isFalse t => isFalse (fun e => t (congrArg Prod.snd e))
    else isFalse (fun e => h (congrArg Prod.fst e))

instance galCheckpointSpaceEq {H : Type} [DecidableEq H] :
    (n : ℕ) → DecidableEq (GalCheckpointSpace H n)
  | 0 => inferInstanceAs (DecidableEq H)
  | n+1 => haveI := galCheckpointSpaceEq (H := H) n
    inferInstanceAs (DecidableEq (Bool × GalCheckpointSpace H n))

/-- Compile comparisons through the direct recursion while retaining the
definitionally compatible product instance for matrix equations. -/
@[csimp] theorem gal_checkpoint_space_eq_compile :
    @galCheckpointSpaceEq = @galCheckpointSpaceEqDirect := by
  funext H inst n x y
  exact Subsingleton.elim _ _

/-- Add one zero label per saved bit, using a direct traversal. -/
@[expose] def galSavedLabel {H : Type} (x : H) : (n : ℕ) → GalCheckpointSpace H n
  | 0 => x
  | n+1 => (false,galSavedLabel x n)

/-- Extending with zero bits preserves distinct coordinate labels. -/
theorem gal_saved_label_injective {H : Type} (n : ℕ) :
    Function.Injective (fun x : H => galSavedLabel x n) := by
  induction n with
  | zero =>
    intro x y h
    exact h
  | succ n ih =>
    intro x y e
    exact ih (congrArg Prod.snd e)

/-- Extend the selected coordinate embedding by exactly the saved-zero bits. -/
@[expose] def galSavedFrame {H J : Type} (e : J ↪ H) (n : ℕ) : J ↪ GalCheckpointSpace H n :=
  ⟨fun x => galSavedLabel (e x) n, by
    intro x y eq
    exact e.injective (gal_saved_label_injective n eq)⟩

variable {H : Type} [Fintype H] [DecidableEq H]

/-- The raw table is queried on its original register, independently of all saved bits. -/
@[expose] noncomputable def galSavedOracle (O : Matrix H H ℂ) :
    (n : ℕ) → Matrix (GalCheckpointSpace H n) (GalCheckpointSpace H n) ℂ
  | 0 => O
  | n+1 => TensorGate (1 : Matrix Bool Bool ℂ) (galSavedOracle O n)

@[expose] noncomputable def galLiftSavedWord (word : List (AdjointStep H)) :
    (n : ℕ) → List (AdjointStep (GalCheckpointSpace H n))
  | 0 => word
  | n+1 => (galLiftSavedWord word n).map galCheckpointLift

/-- Read each saved bit once, then check the original registers. -/
@[expose] def galSavedCheck (clean : H → Bool) : (n : ℕ) → GalCheckpointSpace H n → Bool
  | 0, x => clean x
  | n+1, x => !x.1 && galSavedCheck clean n x.2

omit [Fintype H] in
private theorem gal_saved_check_eq {J : Type} [Fintype J] (e : J ↪ H) (clean : H → Bool)
    (correct : clean = galFrameCheck e) (n : ℕ) :
    galSavedCheck clean n = galFrameCheck (galSavedFrame e n) := by
  induction n with
  | zero => exact correct
  | succ n ih =>
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [gal_frame_check_iff]
    rcases x with ⟨bit,h⟩
    change (!bit && galSavedCheck clean n h) = true ↔ (bit,h) ∈ Set.range (galSavedFrame e (n+1))
    rw [ih, Bool.and_eq_true, gal_frame_check_iff]
    cases bit <;> simp [galSavedFrame, galSavedLabel, Set.mem_range, Prod.mk.injEq]

private theorem gal_lift_saved_word_entry {J : Type} (e : J ↪ H) (O : Matrix H H ℂ)
    (word : List (AdjointStep H)) (n : ℕ) (i j : J) :
    evaluate (galSavedOracle O n) (galLiftSavedWord word n) (galSavedFrame e n i) (galSavedFrame e n j) =
      evaluate O word (e i) (e j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change evaluate (TensorGate (1 : Matrix Bool Bool ℂ) (galSavedOracle O n))
        ((galLiftSavedWord word n).map galCheckpointLift)
        (false,galSavedFrame e n i) (false,galSavedFrame e n j) = _
    rw [gal_checkpoint_lift_eval, tensorGate_apply, Matrix.one_apply, ite_eq_left rfl, one_mul, ih]

private theorem gal_lift_saved_word_resources (word : List (AdjointStep H))
    (legal : WellFormedAdjointCircuit word) (n : ℕ) :
    WellFormedAdjointCircuit (galLiftSavedWord word n) ∧
    adjointQueryCount (galLiftSavedWord word n) = adjointQueryCount word ∧
    adjointGateCount (galLiftSavedWord word n) = adjointGateCount word := by
  induction n with
  | zero => exact ⟨legal,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨legal',q,g⟩ := gal_checkpoint_lift_resources _ ih.1
    exact ⟨legal',q.trans ih.2.1,g.trans ih.2.2⟩

/-- Compose any public list of paid words. The first list entry is
applied last, as in the matrix product convention. -/
@[expose] noncomputable def galCheckpointChain {K : Type} (clean : H → Bool)
    (body : K → List (AdjointStep H)) :
    (path : List K) → List (AdjointStep (GalCheckpointSpace H path.length))
  | [] => []
  | k::ks => galCheckpointWord (galSavedCheck clean ks.length)
    (galCheckpointChain clean body ks) (galLiftSavedWord (body k) ks.length)

/-- The zero checkpoint sector has exactly the product of the selected blocks. -/
theorem gal_checkpoint_chain_product {J K : Type} [Fintype J] [DecidableEq J] (e : J ↪ H)
    (clean : H → Bool) (correct : clean = galFrameCheck e) (O : Matrix H H ℂ)
    (body : K → List (AdjointStep H)) (path : List K) :
    let frame := galSavedFrame e path.length
    (evaluate (galSavedOracle O path.length) (galCheckpointChain clean body path)).submatrix frame frame =
      (path.map fun k => (evaluate O (body k)).submatrix e e).prod := by
  induction path with
  | nil =>
    dsimp only [List.length_nil, galSavedFrame, galSavedOracle, galCheckpointChain, List.map_nil,
      List.prod_nil, evaluate]
    ext i j
    simp [Matrix.one_apply, galSavedLabel]
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons]
    have lift :
        (evaluate (galSavedOracle O ks.length) (galLiftSavedWord (body k) ks.length)).submatrix
          (galSavedFrame e ks.length) (galSavedFrame e ks.length) = (evaluate O (body k)).submatrix e e := by
      ext i j
      exact gal_lift_saved_word_entry e O (body k) _ i j
    have step := gal_checkpoint_frame_product (galSavedFrame e ks.length)
      (galSavedOracle O ks.length) (galCheckpointChain clean body ks) (galLiftSavedWord (body k) ks.length)
    simp only [gal_compress_coordinate] at step
    rw [lift, ih] at step
    rw [galCheckpointChain, gal_saved_check_eq e clean correct]
    exact step

/-- The chain queries exactly as often as its component words and
charges one additional public gate per saved bit. -/
theorem gal_checkpoint_chain_resources {K : Type} (clean : H → Bool)
    (body : K → List (AdjointStep H)) (legal : ∀ k, WellFormedAdjointCircuit (body k)) (path : List K) :
    let w := galCheckpointChain clean body path
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = (path.map fun k => adjointQueryCount (body k)).sum ∧
    adjointGateCount w = (path.map fun k => adjointGateCount (body k) + 1).sum := by
  induction path with
  | nil => simp [galCheckpointChain, WellFormedAdjointCircuit.nil, adjointQueryCount,adjointGateCount]
  | cons k ks ih =>
    obtain ⟨w,q,g⟩ := gal_lift_saved_word_resources (body k) (legal k) ks.length
    obtain ⟨w',q',g'⟩ := gal_checkpoint_word_resources (galSavedCheck clean ks.length)
      (galCheckpointChain clean body ks) (galLiftSavedWord (body k) ks.length) ih.1 w
    refine ⟨w',q'.trans ?_,g'.trans ?_⟩
    · rw [q,ih.2.1,List.map_cons,List.sum_cons,Nat.add_comm]
    · rw [g,ih.2.2,List.map_cons,List.sum_cons]
      omega

/-- Put a paid load at the input of the material chain. The fresh
checkpoint bits describe the same clean frame at each multiplication. -/
@[expose] noncomputable def galCheckpointChainFrom {K : Type} (clean : H → Bool)
    (body : K → List (AdjointStep H)) (load : List (AdjointStep H)) :
    (path : List K) → List (AdjointStep (GalCheckpointSpace H path.length))
  | [] => load
  | k::ks => galCheckpointWord (galSavedCheck clean ks.length)
    (galCheckpointChainFrom clean body load ks) (galLiftSavedWord (body k) ks.length)

/-- The paid load and every material factor use the same oracle.
The rectangular product is the corner of the one word they execute. -/
theorem gal_checkpoint_chain_from_product {I J K : Type} [Fintype I] [DecidableEq I]
    (mid : I ↪ H) (input : J ↪ H) (clean : H → Bool) (correct : clean = galFrameCheck mid)
    (O : Matrix H H ℂ) (body : K → List (AdjointStep H)) (load : List (AdjointStep H))
    (path : List K) :
    (evaluate (galSavedOracle O path.length) (galCheckpointChainFrom clean body load path)).submatrix
      (galSavedFrame mid path.length) (galSavedFrame input path.length) =
      ((path.map fun k => (evaluate O (body k)).submatrix mid mid).prod) *
        ((evaluate O load).submatrix mid input) := by
  induction path with
  | nil =>
    simp only [List.length_nil, galSavedFrame, galSavedLabel, galSavedOracle, galCheckpointChainFrom,
      List.map_nil, List.prod_nil, Matrix.one_mul]
    rfl
  | cons k ks ih =>
    have lift :
        (evaluate (galSavedOracle O ks.length) (galLiftSavedWord (body k) ks.length)).submatrix
          (galSavedFrame mid ks.length) (galSavedFrame mid ks.length) =
            (evaluate O (body k)).submatrix mid mid := by
      ext i j
      exact gal_lift_saved_word_entry mid O (body k) _ i j
    have step := gal_neumann_checkpoint_rectangular (galSavedFrame mid ks.length)
      (galSavedFrame input ks.length) (galSavedFrame mid ks.length) (galSavedOracle O ks.length)
      (galCheckpointChainFrom clean body load ks) (galLiftSavedWord (body k) ks.length)
    rw [lift,ih,← Matrix.mul_assoc] at step
    rw [galCheckpointChainFrom, gal_saved_check_eq mid clean correct]
    exact step

/-- The combined word charges the load, all material stages, and
one checkpoint before each material stage. -/
theorem gal_checkpoint_chain_from_resources {K : Type} (clean : H → Bool)
    (body : K → List (AdjointStep H)) (load : List (AdjointStep H))
    (bodyLegal : ∀ k, WellFormedAdjointCircuit (body k)) (loadLegal : WellFormedAdjointCircuit load)
    (path : List K) :
    let w := galCheckpointChainFrom clean body load path
    WellFormedAdjointCircuit w ∧
      adjointQueryCount w = adjointQueryCount load + (path.map fun k => adjointQueryCount (body k)).sum ∧
      adjointGateCount w = adjointGateCount load + (path.map fun k => adjointGateCount (body k)+1).sum := by
  induction path with
  | nil => exact ⟨loadLegal,rfl,rfl⟩
  | cons k ks ih =>
    obtain ⟨w,q,g⟩ := gal_lift_saved_word_resources (body k) (bodyLegal k) ks.length
    obtain ⟨w',q',g'⟩ := gal_checkpoint_word_resources (galSavedCheck clean ks.length)
      (galCheckpointChainFrom clean body load ks) (galLiftSavedWord (body k) ks.length) ih.1 w
    refine ⟨w', q'.trans ?_, g'.trans ?_⟩
    · rw [q,ih.2.1,List.map_cons,List.sum_cons]
      omega
    · rw [g,ih.2.2,List.map_cons,List.sum_cons]
      omega

/-- A fixed public sequence uses the same two raw material insertions
at every degree. No knowledge of the table is used to choose its word. -/
noncomputable def galTaggedMaterialChain (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (path : List Bool) :
    List (AdjointStep (GalCheckpointSpace (GalTaggedMaterialSpace mode L r B) path.length)) :=
  galCheckpointChain (galTaggedNodalCheck mode L r B empty)
    (galTaggedMaterialWord mode L r B hr seed empty) path

/-- Any ordered product of the two fitted defects is read in the
clean corner of one paid word. The norm decays by `17/32` per
insertion and the same word costs two raw queries per insertion. -/
theorem gal_tagged_material_chain (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L)
    (path : List Bool) (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (promise : GalFittedProblemPromise table) :
    let word := galTaggedMaterialChain mode L r B hr seed empty path
    let e := galSavedFrame (galTaggedMaterialInput mode L r B empty) path.length
    let P := ((17/32 : ℂ)^path.length) •
      (evaluate (galSavedOracle (galWordOracle table) path.length) word).submatrix e e
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2*path.length ∧
    adjointGateCount word = 6*path.length ∧
    P = (path.map fun b => fittedOracleDefect (L*mode.materials) r B hr seed b
      (galProblemMaterial table)).prod ∧ ‖P‖ ≤ (17/32 : ℝ)^path.length := by
  let e := galTaggedMaterialInput mode L r B empty
  let w := galTaggedMaterialWord mode L r B hr seed empty
  let oracle := galWordOracle (I := FittedMaterialLabel (L*mode.materials*r)) table
  let P := fun b => fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table)
  let R := fun b => (evaluate oracle (w b)).submatrix e e
  have physical b := gal_tagged_material_word mode L r B hr seed empty b table promise
  have corner (b : Bool) : (17/32 : ℂ) • R b = P b := by
    have h := (physical b).2.2.2
    rw [gal_compress_coordinate] at h
    exact h
  have q (b : Bool) : adjointQueryCount (w b) = 2 := (physical b).2.1
  have g (b : Bool) : adjointGateCount (w b) = 5 := (physical b).2.2.1
  let clean := galTaggedNodalCheck mode L r B empty
  have valid : clean = galFrameCheck e := gal_tagged_nodal_check mode L r B empty
  obtain ⟨wf,rs,gs⟩ := gal_checkpoint_chain_resources clean w (fun b => (physical b).1) path
  dsimp only
  unfold galTaggedMaterialChain
  refine ⟨wf,rs.trans ?_,gs.trans ?_,?_⟩
  · simp [w, q, List.sum_replicate, Nat.mul_comm]
  · simp [w, g, List.sum_replicate, Nat.mul_comm]
  rw [gal_checkpoint_chain_product e clean valid]
  have prod (xs : List Bool) : ((17/32 : ℂ)^xs.length) • (xs.map R).prod = (xs.map P).prod := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons]
      rw [← corner b, ← ih, smul_mul_assoc, Matrix.mul_smul, smul_smul, pow_succ']
  have norm (xs : List Bool) : ‖(xs.map P).prod‖ ≤ (17/32 : ℝ)^xs.length := by
    induction xs with
    | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero] using
        (Qatlib.Concepts.BlockEncoding.Encoding.matrix_one_norm_le
          (I := FittedInterior (L*mode.materials*r)))
    | cons b bs ih =>
      simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
        (fitted_oracle_defect_norm _ r B hr seed b _ promise.1) ih (norm_nonneg _) (by norm_num))
  exact ⟨prod path,(prod path).symm ▸ norm path⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
