module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedProblemInput
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinLookupSandwich

/-!
# Material insertion on the combined original oracle


The same XOR oracle supplies the material coefficients and the load
amplitudes. The clean material corner equals the original fitted defect,
including for off-tag bits of the raw table.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.MatrixAlgebra.TupleMatrices
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

abbrev GalTaggedMaterialSpace (mode : GalLoadMode) (L r B : ℕ) :=
  RoutedWordSpace (FittedMaterialLabel ((L*mode.materials)*r))
    (GalProblemAddress mode L) (GalProblemBit B)

instance galTaggedMaterialSpaceDecidableEq (mode : GalLoadMode) (L r B : ℕ) :
    DecidableEq (RoutedWordSpace (FittedMaterialLabel ((L*mode.materials)*r))
      (GalProblemAddress mode L) (GalProblemBit B)) :=
  galProblemSpaceDecidableEq _ mode L B

@[expose] def galTaggedMaterialInput (mode : GalLoadMode) (L r B : ℕ)
    (empty : GalProblemAddress mode L) :
    FittedInterior ((L*mode.materials)*r) ↪ GalTaggedMaterialSpace mode L r B :=
  (Function.Embedding.inl : FittedInterior ((L*mode.materials)*r) ↪
    FittedMaterialLabel ((L*mode.materials)*r)).trans (galSeedEmbedding empty)

set_option maxHeartbeats 1500000 in
theorem gal_tagged_material_prepare_exists (mode : GalLoadMode) (L r B : ℕ)
    (empty : GalProblemAddress mode L) :
    ∃ V : Matrix (GalTaggedMaterialSpace mode L r B) (GalTaggedMaterialSpace mode L r B) ℂ,
      V ∈ Matrix.unitaryGroup _ ℂ ∧
      V * adaptiveCoordinateMatrix (galTaggedMaterialInput mode L r B empty) =
        galSeedFrame empty * fittedMaterialFrame ((L*mode.materials)*r) := by
  let M := (L*mode.materials)*r
  let X := GalTaggedMaterialSpace mode L r B
  let E : Matrix X (FittedInterior M) ℂ :=
    adaptiveCoordinateMatrix (galTaggedMaterialInput mode L r B empty)
  let S : Matrix X (FittedMaterialLabel M) ℂ := galSeedFrame empty
  let F : Matrix X (FittedInterior M) ℂ := S * fittedMaterialFrame M
  have hE : Eᴴ * E = 1 := adaptiveCoordinateMatrix_gram _
  have hF : Fᴴ * F = 1 := by
    have hS : Sᴴ*S = 1 := adaptiveCoordinateMatrix_gram (galSeedEmbedding empty)
    change (S*fittedMaterialFrame M)ᴴ * (S*fittedMaterialFrame M) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS,
      Matrix.one_mul, fitted_material_frame_gram]
  have one_eq : (1 : Matrix (FittedInterior M) (FittedInterior M) ℂ) =
      (@Matrix.one (FittedInterior M) ℂ (Classical.decEq _) _ _).one := by
    ext i j
    change (if i = j then (1 : ℂ) else 0) =
      @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0
    by_cases h : i = j
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  obtain ⟨V,hV,act⟩ := adaptiveHistoryIsometries_transport
    (rectangularAction E (hE.trans one_eq)) (rectangularAction F (hF.trans one_eq))
  refine ⟨V,hV,?_⟩
  ext i j
  have h := congrArg (fun q : EuclideanSpace ℂ X => q.ofLp i)
    (act (WithLp.toLp 2 (Qatlib.Foundations.PureStateMath.Ket j)))
  change (V *ᵥ (E *ᵥ Qatlib.Foundations.PureStateMath.Ket j)) i =
    (F *ᵥ Qatlib.Foundations.PureStateMath.Ket j) i at h
  have entry (T : Matrix X (FittedInterior M) ℂ) :
      (T *ᵥ Qatlib.Foundations.PureStateMath.Ket j) i = T i j := by
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite]
  rw [Matrix.mulVec_mulVec, entry, entry] at h
  exact h

@[expose] noncomputable def galTaggedMaterialPrepare (mode : GalLoadMode) (L r B : ℕ)
    (empty : GalProblemAddress mode L) :
    Matrix (GalTaggedMaterialSpace mode L r B) (GalTaggedMaterialSpace mode L r B) ℂ :=
  Classical.choose (gal_tagged_material_prepare_exists mode L r B empty)

@[expose] noncomputable def galTaggedMaterialWord (mode : GalLoadMode) (L r B : ℕ)
    (hr : 0 < r) (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L)
    (direction : Bool) : List (AdjointStep (GalTaggedMaterialSpace mode L r B)) :=
  galSandwichWord (galTaggedMaterialPrepare mode L r B empty) empty
    (fun l => .inl (fittedMaterialAddress (L*mode.materials) r hr seed l))
    (fun l w => fittedMaterialDecode ((L*mode.materials)*r) B direction l (fun j => w (.inl j)))

set_option maxHeartbeats 1500000 in
/-- The physical tagged word costs two reads of the same original table
that supplies the two loads. Its clean corner is precisely the defect
used in the physical recurrence. -/
theorem gal_tagged_material_word (mode : GalLoadMode) (L r B : ℕ)
    (hr : 0 < r) (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L)
    (direction : Bool) :
    ∀ table : GalProblemAddress mode L → GalProblemBit B → Bool, GalFittedProblemPromise table →
      let w := galTaggedMaterialWord mode L r B hr seed empty direction
      let E := adaptiveCoordinateMatrix (galTaggedMaterialInput mode L r B empty)
      WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2 ∧ adjointGateCount w = 5 ∧
      (17/32 : ℂ) • (Eᴴ * evaluate (galWordOracle table) w * E) =
        fittedOracleDefect (L*mode.materials) r B hr seed direction (galProblemMaterial table) := by
  intro table promise
  let N := L*mode.materials
  let F := fittedMaterialFrame (N*r)
  let addr := fittedMaterialAddress N r hr seed
  let decode := fittedMaterialDecode (N*r) B direction
  let V := galTaggedMaterialPrepare mode L r B empty
  let E := adaptiveCoordinateMatrix (galTaggedMaterialInput mode L r B empty)
  let D := fun l (w : GalProblemBit B → Bool) => decode l (fun j => w (.inl j))
  let A : FittedMaterialLabel (N*r) → GalProblemAddress mode L := fun l => Sum.inl (addr l)
  have modulus (l : FittedMaterialLabel (N*r)) : |D l (table (A l))| ≤ 1 := by
    rcases l with i | ⟨axis,cell,isNegative⟩
    · norm_num [D,decode,fittedMaterialDecode]
    · cases axis
      · norm_num [D,decode,fittedMaterialDecode]
      · obtain ⟨a,b,d,c⟩ := promise.1 (materialAddress N r hr cell.1)
        exact gal_material_decoder_bounded B (direction,cell) _ a b d c
  have v : V ∈ Matrix.unitaryGroup (GalTaggedMaterialSpace mode L r B) ℂ ∧
      V*E = galSeedFrame empty * F := Classical.choose_spec (gal_tagged_material_prepare_exists mode L r B empty)
  obtain ⟨legal,queries,gates⟩ := gal_sandwich_resources V v.1 empty A D
  have tagged := gal_lookup_sandwich_block table empty A D F E V v.2 modulus
  have original := (fitted_material_word_eval N r B hr seed direction (galProblemMaterial table) promise.1).2.2.2
  refine ⟨legal,queries,gates,?_⟩
  change (17/32 : ℂ) • (Eᴴ * evaluate (galWordOracle table) (galSandwichWord V empty A D) * E) =
    fittedOracleDefect N r B hr seed direction (galProblemMaterial table)
  unfold fittedOracleDefect
  dsimp only
  rw [tagged,original]
  rfl

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
