module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinSharedWorkspace

/-!
# The loaded Neumann path


The clean load output passes to the material stage on the same address
and answer registers. One checkpoint per multiplication isolates the
nodal column of the combined paid word.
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Split the scale of a rectangular product between its two factors. -/
private theorem gal_rectangular_product_scale {X J : Type} [Fintype X] (a b : ℂ)
    (T : Matrix X X ℂ) (v : Matrix X J ℂ) :
    (a*b) • (T*v) = (a • T)*(b • v) := by
  ext i j
  change (a*b) * (∑ k, T i k * v k j) = ∑ k, (a * T i k) * (b * v k j)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

variable (mode : GalLoadMode) (L r B : ℕ)

abbrev GalFittedLoadPort := GalPreparedLoadSpace (FittedInterior (L*mode.materials*r)) L
  (GalProblemAddress mode L) (GalProblemBit B)

abbrev GalJointPort := GalFittedLoadPort mode L r B ⊕ GalTaggedMaterialSpace mode L r B

/-- Decide equality of the routed load port through its finite raw data word. -/
instance galFittedLoadPortEq : DecidableEq (GalFittedLoadPort mode L r B) :=
  galProblemSpaceDecidableEq _ mode L B

/-- The oracle examines the same address and answer registers on both tags. -/
@[expose] noncomputable def galJointOracle (table : GalProblemAddress mode L → GalProblemBit B → Bool) :
    Matrix (GalJointPort mode L r B) (GalJointPort mode L r B) ℂ :=
  galStageGate (galWordOracle table) (galWordOracle table)

/-- The nodal frame sits in the material tag of the common port. -/
@[expose] def galJointMid (empty : GalProblemAddress mode L) :
    FittedInterior (L*mode.materials*r) ↪ GalJointPort mode L r B :=
  (galTaggedMaterialInput mode L r B empty).trans Function.Embedding.inr

/-- The load starts at its clean zero address in the load tag. -/
@[expose] def galJointSeed (hL : 0 < L) (empty : GalProblemAddress mode L) :
    Unit ↪ GalJointPort mode L r B :=
  ⟨fun _ => .inl (galWordSeed empty (.inr (⟨0,hL⟩ : Fin L),true)),
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- Test the material nodal label with a clean raw query workspace. -/
@[expose] def galJointClean (empty : GalProblemAddress mode L) : GalJointPort mode L r B → Bool
  | .inl _ => false
  | .inr x => galTaggedNodalCheck mode L r B empty x

/-- The reversible checkpoint selects precisely the joined nodal frame. -/
theorem gal_joint_clean_iff (empty : GalProblemAddress mode L) :
    galJointClean mode L r B empty = galFrameCheck (galJointMid mode L r B empty) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [gal_frame_check_iff]
  cases x with
  | inl x => simp [galJointClean, galJointMid, Set.mem_range]
  | inr x =>
    rw [galJointClean, gal_tagged_nodal_check, gal_frame_check_iff]
    simp [galJointMid, Set.mem_range]

/-- The paid load in its own tag followed by the nodal transfer. -/
@[expose] noncomputable def galJointLoad (hr : 0 < r) (hL : 0 < L)
    (empty : GalProblemAddress mode L) (field : Bool) : List (AdjointStep (GalJointPort mode L r B)) :=
  let K := galFittedLoadMatrix mode L r hr
  let K' := ((Real.sqrt L / galLoadScale K : ℝ) : ℂ) • K
  let word := galPaidLoadWord empty Sum.inr (fun w => galLoadAmplitude B field (galProblemLoadBits w))
    K' (gal_load_scale_contraction K hL).2
  .gate (permMatrix galStageMove) :: phaseLiftWord (fun U => galStageGate U 1) word

/-- A paid material insertion on the common raw port. -/
@[expose] noncomputable def galJointMaterial (hr : 0 < r) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (direction : Bool) : List (AdjointStep (GalJointPort mode L r B)) :=
  phaseLiftWord (fun V => galStageGate 1 V) (galTaggedMaterialWord mode L r B hr seed empty direction)

/-- A load and a material path executed on the shared register. -/
@[expose] noncomputable def galJointPath (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (field : Bool) (path : List Bool) :
    List (AdjointStep (GalCheckpointSpace (GalJointPort mode L r B) path.length)) :=
  galCheckpointChainFrom (galJointClean mode L r B empty) (galJointMaterial mode L r B hr seed empty)
    (galJointLoad mode L r B hr hL empty field) path

/-- The two-query load produces the fitted nodal column directly
in the material frame of the same port. -/
theorem gal_joint_load (hr : 0 < r) (hL : 0 < L) (empty : GalProblemAddress mode L)
    (field : Bool) (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (promise : GalFittedProblemPromise table) :
    let word := galJointLoad mode L r B hr hL empty field
    let O := galJointOracle mode L r B table
    let mid := galJointMid mode L r B empty
    let start := galJointSeed mode L r B hL empty
    let σ := galLoadScale (galFittedLoadMatrix mode L r hr)
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 6 ∧
      (σ : ℂ) • (evaluate O word).submatrix mid start =
        (fittedComplexWhitening (L*mode.materials*r))ᴴ *
          galFittedLoadColumn (galProblemSource mode L r B hr field table) := by
  obtain ⟨legal,queries,gates,corner⟩ := gal_fitted_paid_load mode L r B hr hL empty field table promise
  have lift := phaseLiftWord_wellFormed (fun U => galStageGate U (1 : Matrix
    (GalTaggedMaterialSpace mode L r B) _ ℂ))
      (fun U hU => gal_stage_gate_unitary U 1 hU (Submonoid.one_mem _)) legal
  obtain ⟨queryCount,gateCount⟩ := phaseLiftWord_counts (fun U => galStageGate U (1 : Matrix
    (GalTaggedMaterialSpace mode L r B) _ ℂ)) _
  dsimp only
  unfold galJointLoad
  refine ⟨(WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
    ⟨permMatrix_unitary gal_stage_move_involutive,lift⟩,queryCount.trans queries,?_,?_⟩
  · rw [adjointGateCount,gateCount,gates]
  · rw [galJointOracle, evaluate, instructionMatrix, gal_stage_lift_left]
    ext i j
    cases j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, galJointMid, galJointSeed]
    change _ * (permMatrix (galStageMove (I := FittedInterior (L*mode.materials*r))
      (J := Fin L) (K := FittedGaussSlot (L*mode.materials*r)) (A := GalProblemAddress mode L)
      (D := GalProblemBit B)) * galStageGate _ _ : Matrix (GalJointPort mode L r B) _ ℂ)
      (Sum.inr (galWordSeed empty (.inl i)))
      (Sum.inl (galWordSeed empty (.inr (⟨0,hL⟩ : Fin L),true))) = _
    rw [gal_stage_move_entry]
    have entry := congrFun corner i
    simp only [Pi.smul_apply, smul_eq_mul] at entry
    rw [gal_paid_load_out_at, gal_paid_load_seed_eq, mulVec_ket_apply] at entry
    exact entry

/-- The clean material corner on the shared port retains the same
normalized defect as the original material word. -/
theorem gal_joint_material (hr : 0 < r) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (b : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let word := galJointMaterial mode L r B hr seed empty b
    let O := galJointOracle mode L r B table
    let mid := galJointMid mode L r B empty
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 5 ∧
      (17/32 : ℂ) • (evaluate O word).submatrix mid mid =
        fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table) := by
  obtain ⟨legal,queries,gates,corner⟩ := gal_tagged_material_word mode L r B hr seed empty b table promise
  rw [gal_compress_coordinate] at corner
  have lift := phaseLiftWord_wellFormed (fun V => galStageGate (1 : Matrix
    (GalFittedLoadPort mode L r B) _ ℂ) V)
      (fun V hV => gal_stage_gate_unitary 1 V (Submonoid.one_mem _) hV) legal
  obtain ⟨queryCount,gateCount⟩ := phaseLiftWord_counts (fun V => galStageGate (1 : Matrix
    (GalFittedLoadPort mode L r B) _ ℂ) V) _
  refine ⟨lift,queryCount.trans queries,gateCount.trans gates,?_⟩
  rw [galJointOracle,galJointMaterial,gal_stage_lift_right]
  exact corner

/-- The actual combined query word gives the physical ordered
Neumann term for every promised table, before scalar observation. -/
theorem gal_joint_path (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials))
    (empty : GalProblemAddress mode L) (field : Bool) (path : List Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let word := galJointPath mode L r B hr hL seed empty field path
    let mid := galSavedFrame (galJointMid mode L r B empty) path.length
    let start := galSavedFrame (galJointSeed mode L r B hL empty) path.length
    let O := galSavedOracle (galJointOracle mode L r B table) path.length
    let σ := galLoadScale (galFittedLoadMatrix mode L r hr)
    let load := (fittedComplexWhitening (L*mode.materials*r))ᴴ *
      galFittedLoadColumn (galProblemSource mode L r B hr field table)
    let P := fun b => fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table)
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2*(path.length+1) ∧
      adjointGateCount word = 6*(path.length+1) ∧
      ((17/32 : ℂ)^path.length * (σ : ℂ)) • (evaluate O word).submatrix mid start =
        (path.map P).prod * load := by
  let clean := galJointClean mode L r B empty
  let mid := galJointMid mode L r B empty
  let O := galJointOracle mode L r B table
  let body := galJointMaterial mode L r B hr seed empty
  let load := galJointLoad mode L r B hr hL empty field
  let R := fun b => (evaluate O (body b)).submatrix mid mid
  let P := fun b => fittedOracleDefect (L*mode.materials) r B hr seed b (galProblemMaterial table)
  have material b := gal_joint_material mode L r B hr seed empty b table promise
  have materialCorner (b : Bool) : (17/32 : ℂ) • R b = P b := (material b).2.2.2
  have query (b : Bool) : adjointQueryCount (body b) = 2 := (material b).2.1
  have gate (b : Bool) : adjointGateCount (body b) = 5 := (material b).2.2.1
  obtain ⟨loadLegal,loadQuery,loadGate,loadCorner⟩ := gal_joint_load mode L r B hr hL empty field table promise
  obtain ⟨legal,q,g⟩ :=
    gal_checkpoint_chain_from_resources clean body load (fun b => (material b).1) loadLegal path
  dsimp only
  unfold galJointPath
  refine ⟨legal,q.trans ?_,g.trans ?_,?_⟩
  · change adjointQueryCount load + (path.map (fun b => adjointQueryCount (body b))).sum = _
    rw [loadQuery]
    simp [query, List.sum_replicate, Nat.mul_comm]
    omega
  · change adjointGateCount load + (path.map (fun b => adjointGateCount (body b) + 1)).sum = _
    rw [loadGate]
    simp [gate, List.sum_replicate, Nat.mul_comm]
    omega
  have prod (xs : List Bool) : ((17/32 : ℂ)^xs.length) • (xs.map R).prod = (xs.map P).prod := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.length_cons,List.map_cons,List.prod_cons]
      rw [← materialCorner b, ← ih, smul_mul_assoc, Matrix.mul_smul, smul_smul, pow_succ']
  rw [gal_checkpoint_chain_from_product _ _ _ (gal_joint_clean_iff mode L r B empty)]
  change _ • ((path.map R).prod * _) = (path.map P).prod * _
  rw [gal_rectangular_product_scale, prod, loadCorner]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
