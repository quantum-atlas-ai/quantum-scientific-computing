module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinIndexedSelect

/-!
# A physical SELECT of the joined Neumann branches


The paid and reference branches have identical raw query positions.
The reference gates cancel every query pair before preparing the public
observation. The sign measurement interferes those two actual words.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath hiding Ket
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

local notation "qket" => Qatlib.Foundations.PureStateMath.Ket

/-- One pair of raw query tokens with public gates before, between, and after them. -/
@[expose] def galPairTags : List (GalSynchronizedInstruction Unit) :=
  [.gate (),.gate (),.unread,.gate (),.read,.gate (),.gate ()]

/-- The common shape includes the load transfer and one saved-bit
checkpoint per material insertion. -/
@[expose] def galJointTags : Nat → List (GalSynchronizedInstruction Unit)
  | 0 => .gate () :: galPairTags
  | k+1 => galPairTags ++ .gate () :: galJointTags k

private theorem gal_lift_tag_eq {X Y : Type} (f : Matrix X X ℂ → Matrix Y Y ℂ)
    (word : List (AdjointStep X)) :
    (phaseLiftWord f word).map galStepTag = word.map galStepTag := by
  induction word with
  | nil => rfl
  | cons step rest ih =>
    cases step <;> simp only [phaseLiftWord, List.map_cons, phaseLiftStep, galStepTag] at ih ⊢ <;>
      rw [ih]

private theorem gal_checkpoint_tag_eq {H : Type} (word : List (AdjointStep H)) :
    (word.map galCheckpointLift).map galStepTag = word.map galStepTag := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private theorem gal_saved_tag_eq {H : Type} (word : List (AdjointStep H)) (n : Nat) :
    (galLiftSavedWord word n).map galStepTag = word.map galStepTag := by
  induction n with
  | zero => rfl
  | succ n ih => rw [galLiftSavedWord,gal_checkpoint_tag_eq,ih]

variable (mode : GalLoadMode) (L r B : ℕ)

private theorem gal_joint_load_tags (hr : 0 < r) (hL : 0 < L)
    (empty : GalProblemAddress mode L) (field : Bool) :
    (galJointLoad mode L r B hr hL empty field).map galStepTag = .gate () :: galPairTags := by
  let K := galFittedLoadMatrix mode L r hr
  let K' := ((Real.sqrt L / galLoadScale K : ℝ) : ℂ) • K
  obtain ⟨F,U,R,V,P,shape⟩ := gal_paid_load_shape empty Sum.inr
    (fun w => galLoadAmplitude B field (galProblemLoadBits w)) K' (gal_load_scale_contraction K hL).2
  unfold galJointLoad
  rw [List.map_cons, gal_lift_tag_eq]
  change .gate () :: (galPaidLoadWord empty Sum.inr (fun w => galLoadAmplitude B field (galProblemLoadBits w))
    K' (gal_load_scale_contraction K hL).2).map galStepTag = _
  rw [shape]
  rfl

private theorem gal_joint_material_tags (hr : 0 < r) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (field : Bool) :
    (galJointMaterial mode L r B hr seed empty field).map galStepTag = galPairTags := by
  rw [galJointMaterial,gal_lift_tag_eq,galTaggedMaterialWord,galSandwichWord,galWordLookup]
  rfl

private theorem gal_joint_path_tags (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (field : Bool) (path : List Bool) :
    (galJointPath mode L r B hr hL seed empty field path).map galStepTag = galJointTags path.length := by
  induction path with
  | nil => exact gal_joint_load_tags mode L r B hr hL empty field
  | cons choice path ih =>
    rw [galJointPath,galCheckpointChainFrom,galCheckpointWord, List.map_append, List.map_cons,
      gal_checkpoint_tag_eq,gal_checkpoint_tag_eq,gal_saved_tag_eq,gal_joint_material_tags]
    rw [← galJointPath,ih]
    rfl

private theorem gal_joint_tags_identity {H : Type} [Fintype H] [DecidableEq H]
    (O : Matrix H H ℂ) (legal : O ∈ Matrix.unitaryGroup H ℂ) (k : Nat) :
    evaluate O ((galJointTags k).map (galInterpretSynchronized (fun _ => 1))) = 1 := by
  have pair :
      evaluate O (galPairTags.map (galInterpretSynchronized (fun _ => 1))) = 1 := by
    simpa only [galPairTags, List.map_cons, List.map_nil, galInterpretSynchronized,
      evaluate, instructionMatrix, Matrix.mul_one, Matrix.one_mul, ← Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp legal)
  induction k with
  | zero =>
    simp only [galJointTags,List.map_cons,galInterpretSynchronized,evaluate,instructionMatrix,
      pair, Matrix.one_mul]
  | succ k ih =>
    simp only [galJointTags,List.map_append,List.map_cons,galInterpretSynchronized,evaluate_append,
      evaluate,instructionMatrix,pair,ih,Matrix.one_mul]

private theorem gal_neutral_gate_word {H : Type} [DecidableEq H] (word : List (AdjointStep H)) :
    phaseLiftWord (fun _ => (1 : Matrix H H ℂ)) word =
      (word.map galStepTag).map (galInterpretSynchronized (fun _ => 1)) := by
  simp only [phaseLiftWord,List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private theorem gal_joined_oracle_unitary (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (n : Nat) : galSavedOracle (galJointOracle mode L r B table) n ∈ Matrix.unitaryGroup _ ℂ := by
  induction n with
  | zero =>
    exact gal_stage_gate_unitary _ _ (permMatrix_unitary (galWordToggle_involutive table))
      (permMatrix_unitary (galWordToggle_involutive table))
  | succ n ih => exact tensorGate_unitary (Submonoid.one_mem _) ih

abbrev GalJointLayerSpace (k : Nat) := Bool × GalCheckpointSpace (GalJointPort mode L r B) k

/-- The routing labels for load and material share one physical raw-word port. -/
abbrev GalJointLabel :=
  GalPreparedLoadLabel (FittedInterior (L*mode.materials*r)) L ⊕ FittedMaterialLabel (L*mode.materials*r)

/-- Compare the public stage tag and its load or material coordinates. -/
instance galJointLabelEq : DecidableEq (GalJointLabel mode L r) :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The observation lane, selector and checkpoints remain public labels
outside the raw address, answer and success registers. -/
abbrev GalObservedLayerLabel (k : Nat) :=
  (Fin (k+1) × Bool) × (Bool × GalCheckpointSpace (GalJointLabel mode L r) k)

/-- Move a public spectator into the routing label. -/
@[expose] def galRouteSpectator (W I A D : Type) :
    W × RoutedWordSpace I A D ≃ RoutedWordSpace (W × I) A D where
  toFun := fun (w,((i,a,v),b)) => (((w,i),a,v),b)
  invFun := fun (((w,i),a,v),b) => (w,((i,a,v),b))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

abbrev GalSavedRoutedPort (k : Nat) :=
  RoutedWordSpace (GalCheckpointSpace (GalJointLabel mode L r) k) (GalProblemAddress mode L) (GalProblemBit B)

/-- Pack each checkpoint directly into the public stage label. -/
@[expose] def galPackSavedPort :
    (k : Nat) → GalCheckpointSpace (GalJointPort mode L r B) k → GalSavedRoutedPort mode L r B k
  | 0, x => galStageLayout _ _ _ _ x
  | k+1, (b,x) => galRouteSpectator _ _ _ _ (b,galPackSavedPort k x)

/-- Unpack the checkpoints without any change to the raw workspace. -/
@[expose] def galUnpackSavedPort :
    (k : Nat) → GalSavedRoutedPort mode L r B k → GalCheckpointSpace (GalJointPort mode L r B) k
  | 0, x => (galStageLayout _ _ _ _).symm x
  | k+1, x =>
    let y := (galRouteSpectator Bool _ _ _).symm x
    (y.1,galUnpackSavedPort k y.2)

/-- The registered layout packs and unpacks in one pass per direction. -/
@[expose] def galJointSavedLayout (k : Nat) :
    GalCheckpointSpace (GalJointPort mode L r B) k ≃ GalSavedRoutedPort mode L r B k where
  toFun := galPackSavedPort mode L r B k
  invFun := galUnpackSavedPort mode L r B k
  left_inv := by
    induction k with
    | zero => exact (galStageLayout _ _ _ _).left_inv
    | succ k ih =>
      intro ⟨b,x⟩
      simp only [galPackSavedPort,galUnpackSavedPort,Equiv.symm_apply_apply,ih x]
  right_inv := by
    induction k with
    | zero => exact (galStageLayout _ _ _ _).right_inv
    | succ k ih =>
      intro x
      obtain ⟨⟨b,y⟩,rfl⟩ := (galRouteSpectator Bool _ _ _).surjective x
      simp only [galUnpackSavedPort,Equiv.symm_apply_apply,galPackSavedPort,ih y]

private theorem gal_saved_layout_succ (k : Nat) :
    galJointSavedLayout mode L r B (k+1) =
      ((Equiv.refl Bool).prodCongr (galJointSavedLayout mode L r B k)).trans (galRouteSpectator _ _ _ _) := by
  apply Equiv.ext
  rintro ⟨b,x⟩
  rfl

/-- The exact workspace of the physical signed preparation has only one
copy of the raw address, answer and success registers. -/
@[expose] def galPhysicalLayout (k : Nat) :
    ((Fin (k+1) × Bool) × GalJointLayerSpace mode L r B k) ≃
      RoutedWordSpace (GalObservedLayerLabel mode L r k) (GalProblemAddress mode L) (GalProblemBit B) :=
  (Equiv.refl (Fin (k+1) × Bool)).prodCongr
    (((Equiv.refl Bool).prodCongr (galJointSavedLayout mode L r B k)).trans (galRouteSpectator _ _ _ _)) |>.trans
      (galRouteSpectator _ _ _ _)

private theorem gal_checkpoint_card {I : Type} [Fintype I] (k : Nat) :
    Fintype.card (GalCheckpointSpace I k) = 2^k * Fintype.card I := by
  induction k with
  | zero => change Fintype.card I = 2^0 * _; simp
  | succ k ih =>
    change Fintype.card (Bool × GalCheckpointSpace I k) = 2^(k+1) * _
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ]
    ac_rfl

/-- The physical signed word uses one selector, one sign bit, one
observation padding bit and exactly one checkpoint bit per material
factor. The remaining basis dimension is the shared routed port. -/
theorem gal_physical_workspace_card (k : Nat) :
    Fintype.card ((Fin (k+1) × Bool) × GalJointLayerSpace mode L r B k) =
      (k+1) * 2^(k+2) * Fintype.card (GalJointPort mode L r B) := by
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,gal_checkpoint_card,pow_succ]
  ac_rfl

private noncomputable def gal_joint_slot_body (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (field : Bool) (path : List Bool)
    (k : Nat) (length : path.length = k) : List (AdjointStep (GalJointLayerSpace mode L r B k)) :=
  length ▸ (galJointPath mode L r B hr hL seed empty field path).map galCheckpointLift

private theorem gal_joint_slot_body_tags (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (field : Bool) (path : List Bool)
    (k : Nat) (length : path.length = k) :
    (gal_joint_slot_body mode L r B hr hL seed empty field path k length).map galStepTag =
      galJointTags k := by
  subst k
  rw [gal_joint_slot_body,gal_checkpoint_tag_eq,gal_joint_path_tags]

private noncomputable def gal_joint_ref (hL : 0 < L) (empty : GalProblemAddress mode L) (k : Nat) :
    Matrix (GalJointLayerSpace mode L r B k) (GalJointLayerSpace mode L r B k) ℂ :=
  let obs := (fittedComplexWhitening (L*mode.materials*r))ᴴ *
    galFittedLoadColumn (galObservationField (L*mode.materials*r))
  galObservationPrepare (galSavedFrame (galJointMid mode L r B empty) k)
    (galSavedFrame (galJointSeed mode L r B hL empty) k ()) obs

private noncomputable def gal_joint_live (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : Nat) (field : Bool) (slot : Fin (k+1)) :
    List (AdjointStep (GalJointLayerSpace mode L r B k)) :=
  gal_joint_slot_body mode L r B hr hL seed empty (galNeumannLoadField k field slot)
    (galNeumannPath k field slot) k (gal_neumann_path_length k field slot)

/-- The reference lane uses the same paired query tokens as the paid
lane and prepares the public observation after those pairs cancel. -/
noncomputable def galPhysicalBranch (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : Nat) (field : Bool) (j : Fin (k+1) × Bool) :
    List (AdjointStep (GalJointLayerSpace mode L r B k)) :=
  let paid := gal_joint_live mode L r B hr hL seed empty k field j.1
  if j.2 then .gate 1 :: paid
  else .gate (gal_joint_ref mode L r B hL empty k) :: phaseLiftWord (fun _ => 1) paid

private theorem gal_physical_branch_shape (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : Nat) (field : Bool) (j : Fin (k+1) × Bool) :
    (galPhysicalBranch mode L r B hr hL seed empty k field j).map galStepTag =
      .gate () :: galJointTags k := by
  rcases j with ⟨j,b⟩
  cases b <;> simp [galPhysicalBranch,galStepTag,gal_lift_tag_eq,gal_joint_live,gal_joint_slot_body_tags]

private def gal_slotIndex (k : ℕ) : Fin (k+1) × Bool ≃ Fin ((k+1)*2) :=
  (Equiv.prodCongr (Equiv.refl _) boolEquivFin2).trans finProdFinEquiv

private noncomputable def gal_physical_known (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : Nat) (field : Bool) :
    Nat → Fin (k+1) × Bool →
      Matrix (GalJointLayerSpace mode L r B k) (GalJointLayerSpace mode L r B k) ℂ :=
  let index := gal_slotIndex k
  let bank : Array (Array (AdjointStep (GalJointLayerSpace mode L r B k))) :=
    Array.ofFn (fun i => galStoreTape (galPhysicalBranch mode L r B hr hL seed empty k field (index.symm i)))
  fun pos slot => galIndexedGate (bank[(index slot).val]?.getD #[]) pos

private theorem gal_physical_known_eq (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : Nat) (field : Bool) (pos : Nat) (j : Fin (k+1) × Bool) :
    gal_physical_known mode L r B hr hL seed empty k field pos j =
      galIndexedGate (galStoreTape (galPhysicalBranch mode L r B hr hL seed empty k field j)) pos := by
  simp [gal_physical_known]

/-- The signed measurement uses one phased SELECT with the actual
physical branch words and one original query at each common token. -/
noncomputable def galPhysicalObservedWord (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (k : Nat) (field : Bool) :
    List (AdjointStep ((Fin (k+1) × Bool) × GalJointLayerSpace mode L r B k)) :=
  galObservedWord (gal_physical_known mode L r B hr hL seed empty k field)
    (galIndexTape (.gate () :: galJointTags k) 0)

private theorem gal_physical_branch_readback (hr : 0 < r) (hL : 0 < L)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (k : Nat)
    (field : Bool) (j : Fin (k+1) × Bool) :
    (galIndexTape (.gate () :: galJointTags k) 0).map
      (galInterpretSynchronized (fun p => gal_physical_known mode L r B hr hL seed empty k field p j)) =
        galPhysicalBranch mode L r B hr hL seed empty k field j := by
  simp_rw [gal_physical_known_eq]
  exact gal_index_tape_readback _ _ (gal_physical_branch_shape mode L r B hr hL seed empty k field j)

/-- Widen the shared raw oracle by the observation padding bit. -/
@[expose] noncomputable def galJointExtendedOracle
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (n : Nat) :
    Matrix (GalJointLayerSpace mode L r B n) (GalJointLayerSpace mode L r B n) ℂ :=
  TensorGate 1 (galSavedOracle (galJointOracle mode L r B table) n)

private theorem gal_spectator_tensor {W I J : Type} [DecidableEq W] (e : I ≃ J) (O : Matrix I I ℂ) :
    relabelGate ((Equiv.refl W).prodCongr e) (TensorGate (1 : Matrix W W ℂ) O) =
      TensorGate 1 (relabelGate e O) := by
  ext x y
  rfl

private theorem gal_relabel_comp {I J K : Type} (e : I ≃ J) (f : J ≃ K) (O : Matrix I I ℂ) :
    relabelGate (e.trans f) O = relabelGate f (relabelGate e O) := by
  ext x y
  rfl

private theorem gal_spectator_oracle {W I A D : Type} [DecidableEq W] [DecidableEq I]
    [DecidableEq A] [Fintype D] (table : A → D → Bool) :
    relabelGate (galRouteSpectator W I A D) (TensorGate 1 (galWordOracle (I := I) table)) =
      galWordOracle (I := W × I) table := by
  ext ⟨⟨⟨w,i⟩,a,v⟩,b⟩ ⟨⟨⟨w',i'⟩,a',v'⟩,b'⟩
  by_cases eq : w = w'
  · subst w'
    simp [relabelGate,galRouteSpectator,tensorGate_apply,galWordOracle,permMatrix,galWordToggle]
  · simp [relabelGate,galRouteSpectator,tensorGate_apply,galWordOracle,permMatrix,galWordToggle,eq]

private theorem gal_saved_layout_oracle (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (k : Nat) :
    relabelGate (galJointSavedLayout mode L r B k) (galSavedOracle (galJointOracle mode L r B table) k) =
      galWordOracle table := by
  induction k with
  | zero => exact gal_stage_oracle table
  | succ k ih =>
    rw [gal_saved_layout_succ,galSavedOracle,gal_relabel_comp,gal_spectator_tensor,ih,gal_spectator_oracle]

/-- The entire SELECT runs on the canonical raw-word oracle. The
selected slot, sign, saved bits and reference padding all pass through
the query as spectators. -/
theorem gal_physical_layout_oracle (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (k : Nat) :
    relabelGate (galPhysicalLayout mode L r B k) (parallelOracle (galJointExtendedOracle mode L r B table k)) =
      galWordOracle table := by
  rw [parallelOracle_eq_kronecker]
  change relabelGate _ (TensorGate (1 : Matrix (Fin (k+1) × Bool) _ ℂ) _) = _
  rw [galPhysicalLayout,gal_relabel_comp,gal_spectator_tensor,galJointExtendedOracle,
    gal_relabel_comp,gal_spectator_tensor,gal_saved_layout_oracle,gal_spectator_oracle,gal_spectator_oracle]

private theorem gal_joint_ref_legal (hL : 0 < L) (empty : GalProblemAddress mode L) (k : Nat) :
    gal_joint_ref mode L r B hL empty k ∈ Matrix.unitaryGroup _ ℂ :=
  (gal_observation_prepare _ _ _).1

private theorem gal_physical_live_calibration (hr : 0 < r) (hL : 0 < L)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (k : Nat)
    (field : Bool) (slot : Fin (k+1))
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table)
    (n : Nat) (length : (galNeumannPath k field slot).length = n) :
    let w := gal_joint_slot_body mode L r B hr hL seed empty (galNeumannLoadField k field slot)
      (galNeumannPath k field slot) n length
    let s : GalJointLayerSpace mode L r B n := (false,galSavedFrame (galJointSeed mode L r B hL empty) n ())
    let S := fittedComplexWhitening (L*mode.materials*r)
    let obs := Sᴴ * galFittedLoadColumn (galObservationField (L*mode.materials*r))
    let load := fun b => Sᴴ * galFittedLoadColumn (galProblemSource mode L r B hr b table)
    let P := fun b => fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table)
    let κ := (17/32 : ℝ)^k * galLoadScale (galFittedLoadMatrix mode L r hr) * galObservationScale obs
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2*(k+1) ∧ adjointGateCount w = 6*(k+1) ∧
      κ * (∑ x, (star (gal_joint_ref mode L r B hL empty n x s) *
        evaluate (galJointExtendedOracle mode L r B table n) w x s).re) =
        galColumnPair obs (galNeumannBranch (P false) (P true) (load false) (load true) k field slot) := by
  subst n
  simpa only [gal_joint_slot_body,gal_joint_ref,galJointExtendedOracle,mulVec_ket_apply] using
    gal_joint_slot_overlap mode L r B hr hL seed empty k field slot table promise

private theorem gal_physical_branch_legal (hr : 0 < r) (hL : 0 < L)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (k : Nat) (field : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table)
    (j : Fin (k+1) × Bool) :
    WellFormedAdjointCircuit (galPhysicalBranch mode L r B hr hL seed empty k field j) := by
  have live := (gal_physical_live_calibration mode L r B hr hL seed empty k field j.1 table promise k
    (gal_neumann_path_length k field j.1)).1
  have one : (1 : Matrix (GalJointLayerSpace mode L r B k) (GalJointLayerSpace mode L r B k) ℂ) ∈
      Matrix.unitaryGroup (GalJointLayerSpace mode L r B k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_one,Matrix.mul_one]
  rcases j with ⟨j,b⟩
  cases b
  · exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
      ⟨gal_joint_ref_legal mode L r B hL empty k,
        phaseLiftWord_wellFormed _ (fun _ _ => one) live⟩
  · change WellFormedAdjointCircuit (.gate (1 : Matrix (GalJointLayerSpace mode L r B k)
      (GalJointLayerSpace mode L r B k) ℂ) :: gal_joint_live mode L r B hr hL seed empty k field j)
    exact (WellFormedAdjointCircuit.gate_cons_iff _ _).mpr ⟨one,live⟩

private theorem gal_joint_extended_oracle_legal (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (k : Nat) : galJointExtendedOracle mode L r B table k ∈ Matrix.unitaryGroup _ ℂ :=
  tensorGate_unitary (Submonoid.one_mem _) (gal_joined_oracle_unitary mode L r B table k)

private theorem gal_physical_branch_reference (hr : 0 < r) (hL : 0 < L)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (k : Nat) (field : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (slot : Fin (k+1)) :
    evaluate (galJointExtendedOracle mode L r B table k)
        (galPhysicalBranch mode L r B hr hL seed empty k field (slot,false)) =
      gal_joint_ref mode L r B hL empty k := by
  simp only [galPhysicalBranch,Bool.false_eq_true,ite_false,evaluate,instructionMatrix,
    gal_neutral_gate_word,gal_joint_live,gal_joint_slot_body_tags]
  rw [gal_joint_tags_identity _ (gal_joint_extended_oracle_legal mode L r B table k),Matrix.mul_one]

/-- The emitted physical SELECT gives the signed Neumann-layer score of
each field on every promised table. The raw oracle and public preparation
are exactly those of the calibrated individual slots. -/
theorem gal_physical_observed_score (hr : 0 < r) (hL : 0 < L)
    (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L) (k : Nat) (field : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let w := galPhysicalObservedWord mode L r B hr hL seed empty k field
    let O := galJointExtendedOracle mode L r B table k
    let s : GalJointLayerSpace mode L r B k := (false,galSavedFrame (galJointSeed mode L r B hL empty) k ())
    let S := fittedComplexWhitening (L*mode.materials*r)
    let obs := Sᴴ * galFittedLoadColumn (galObservationField (L*mode.materials*r))
    let load := fun b => Sᴴ * galFittedLoadColumn (galProblemSource mode L r B hr b table)
    let P := fun b => fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table)
    let κ := (17/32 : ℝ)^k * galLoadScale (galFittedLoadMatrix mode L r hr) * galObservationScale obs
    let run := evaluate (parallelOracle (J := Fin (k+1) × Bool) O) w *ᵥ qket ((0,false),s)
    let jet := galFittedJetLevel (P false) (P true) (load false) (load true) k
    (if field then ((k+1 : ℕ) : ℝ)*κ else κ) * (2 * MeasureProb run (galObservedMarked (k+1)) - 1) =
      galColumnPair obs (if field then jet.2 else jet.1) ∧
      WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2*(k+1) ∧ adjointGateCount w = 6*(k+1)+3 := by
  dsimp only
  let O := galJointExtendedOracle mode L r B table k
  let known := gal_physical_known mode L r B hr hL seed empty k field
  let code := galIndexTape (.gate () :: galJointTags k) 0
  have legal (i : Nat) (j : Fin (k+1) × Bool) : known i j ∈ Matrix.unitaryGroup _ ℂ := by
    rw [show known i j = _ from gal_physical_known_eq mode L r B hr hL seed empty k field i j]
    exact gal_indexed_gate_legal _ (gal_physical_branch_legal mode L r B hr hL seed empty k field table promise j) i
  have readback (j : Fin (k+1) × Bool) :
      code.map (galInterpretSynchronized (fun p => known p j)) =
        galPhysicalBranch mode L r B hr hL seed empty k field j :=
    gal_physical_branch_readback mode L r B hr hL seed empty k field j
  refine ⟨gal_observed_neumann_score k field _ O
    (gal_joint_extended_oracle_legal mode L r B table k) known legal code _ _ _ _ _ _ ?_,?_⟩
  · intro j
    dsimp only
    simp only [readback,O,gal_physical_branch_reference]
    simp only [galPhysicalBranch,ite_true,
      evaluate,instructionMatrix,Matrix.one_mul]
    exact (gal_physical_live_calibration mode L r B hr hL seed empty k field j table promise k
      (gal_neumann_path_length k field j)).2.2.2
  · obtain ⟨ok,q,g⟩ := gal_observed_select_resources (Nat.zero_lt_succ k) known legal code (0,true)
    rw [readback] at q g
    obtain ⟨_,qc,gc,_⟩ := gal_physical_live_calibration mode L r B hr hL seed empty k field 0 table promise k
      (gal_neumann_path_length k field 0)
    refine ⟨ok,q.trans ?_,g.trans ?_⟩
    · exact qc
    · change adjointGateCount (gal_joint_live mode L r B hr hL seed empty k field 0) + 1 + 2 = _
      change adjointGateCount (gal_joint_live mode L r B hr hL seed empty k field 0) = _ at gc
      rw [gc]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
