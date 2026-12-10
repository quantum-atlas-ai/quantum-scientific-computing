module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedGradientFrame
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinLookupSandwich
public import Qatlib.Foundations.MatrixAlgebra.TupleMatrices.IsometryAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A routed material block on the public fitted gradient frame


The reference preparation is chosen from the public geometry alone. Its
gradient label controls the lookup address and the flag rotation. The
preparation and its inverse are individual matrix macros in this model.
-/

public section
set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.MatrixAlgebra.TupleMatrices
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- An empty nodal label or one active slot in the reference quadrature. -/
abbrev FittedMaterialLabel (M : ℕ) := FittedInterior M ⊕ FittedGaussSlot M

instance fittedMaterialDecidableEq (M N B : ℕ) :
    DecidableEq (RoutedWordSpace (FittedMaterialLabel M) (Fin N) (GalMaterialBit B)) :=
  @instDecidableEqProd _ _ (@instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance Fintype.decidablePiFintype)) inferInstance

/-- The public fitted gradient frame on complex amplitudes, padded by
zero on the separate nodal label register. -/
@[expose] noncomputable def fittedMaterialFrame (M : ℕ) :
    Matrix (FittedMaterialLabel M) (FittedInterior M) ℂ :=
  fun l i => l.elim (fun _ => 0) (fun q => (fittedGradientFrame M q i : ℂ))

/-- The padded public frame is isometric on complex amplitudes. -/
theorem fitted_material_frame_gram (M : ℕ) :
    (fittedMaterialFrame M)ᴴ * fittedMaterialFrame M = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, fittedMaterialFrame, Sum.elim_inl, Sum.elim_inr,
    mul_zero, Finset.sum_const_zero, zero_add, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  have e := congrFun (congrFun (fitted_gradient_frame_gram M) i) j
  change (∑ q : FittedGaussSlot M, fittedGradientFrame M q i * fittedGradientFrame M q j) =
    (1 : Matrix (FittedInterior M) (FittedInterior M) ℝ) i j at e
  rw [e, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The nodal inputs initialize the original address and word registers. -/
@[expose] def fittedMaterialInput {M N B : ℕ} (empty : Fin N) :
    FittedInterior M ↪ RoutedWordSpace (FittedMaterialLabel M) (Fin N) (GalMaterialBit B) :=
  ⟨fun i => galWordSeed empty (.inl i), fun _ _ h =>
    Sum.inl.inj (congrArg (fun p : RoutedWordSpace (FittedMaterialLabel M) (Fin N)
      (GalMaterialBit B) => p.1.1) h)⟩

set_option maxHeartbeats 1200000 in
/-- There is an exact unitary transporting the nodal frame to the
reference gradient frame. It depends on public dimensions and seeds. -/
theorem fitted_material_prepare_exists (M N B : ℕ) (empty : Fin N) :
    ∃ V : Matrix (RoutedWordSpace (FittedMaterialLabel M) (Fin N) (GalMaterialBit B))
        (RoutedWordSpace (FittedMaterialLabel M) (Fin N) (GalMaterialBit B)) ℂ,
      V ∈ Matrix.unitaryGroup (RoutedWordSpace (FittedMaterialLabel M) (Fin N) (GalMaterialBit B)) ℂ ∧
      V * adaptiveCoordinateMatrix (fittedMaterialInput (M := M) (B := B) empty) =
        galSeedFrame (D := GalMaterialBit B) empty * fittedMaterialFrame M := by
  let H := RoutedWordSpace (FittedMaterialLabel M) (Fin N) (GalMaterialBit B)
  let _ : DecidableEq H := fittedMaterialDecidableEq M N B
  let E : Matrix H (FittedInterior M) ℂ :=
    adaptiveCoordinateMatrix (fittedMaterialInput (M := M) (B := B) empty)
  let S : Matrix H (FittedMaterialLabel M) ℂ := galSeedFrame empty
  let F : Matrix H (FittedInterior M) ℂ := S * fittedMaterialFrame M
  have hE : Eᴴ * E = 1 := adaptiveCoordinateMatrix_gram _
  have hS : Sᴴ * S = 1 := adaptiveCoordinateMatrix_gram (galSeedEmbedding empty)
  have hF : Fᴴ * F = 1 := by
    change (S * fittedMaterialFrame M)ᴴ * (S * fittedMaterialFrame M) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS,
      Matrix.one_mul, fitted_material_frame_gram]
  have one_eq : (1 : Matrix (FittedInterior M) (FittedInterior M) ℂ) =
      (@Matrix.one (FittedInterior M) ℂ (Classical.decEq _) _ _).one := by
    ext i j
    change (if i = j then (1 : ℂ) else 0) =
      @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0
    by_cases e : i = j
    · simp only [ite_eq_left e]
    · simp only [ite_eq_right e]
  obtain ⟨V,hV,act⟩ := adaptiveHistoryIsometries_transport
    (rectangularAction E (hE.trans one_eq)) (rectangularAction F (hF.trans one_eq))
  refine ⟨V,hV,?_⟩
  ext i j
  have h := congrArg (fun q : EuclideanSpace ℂ H => q.ofLp i)
    (act (WithLp.toLp 2 (Qatlib.Foundations.PureStateMath.Ket j)))
  change (V *ᵥ (E *ᵥ Qatlib.Foundations.PureStateMath.Ket j)) i =
    (F *ᵥ Qatlib.Foundations.PureStateMath.Ket j) i at h
  rw [Matrix.mulVec_mulVec] at h
  have entry (T : Matrix H (FittedInterior M) ℂ) :
      (T *ᵥ Qatlib.Foundations.PureStateMath.Ket j) i = T i j := by
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite]
  rw [entry,entry] at h
  exact h

/-- A choice of the public preparation macro for the fixed reference mesh. -/
@[expose] noncomputable def fittedMaterialPrepare (M N B : ℕ) (empty : Fin N) :=
  Classical.choose (fitted_material_prepare_exists M N B empty)

/-- Fine gradient labels independently determine the original material
address, while the unused nodal label routes to the public seed. -/
@[expose] def fittedMaterialAddress (N r : ℕ) (hr : 0 < r) (empty : Fin N)
    (l : FittedMaterialLabel (N*r)) : Fin N :=
  l.elim (fun _ => empty) (fun q => materialAddress N r hr q.2.1.1)

/-- The signed material insertion is zero on horizontal slots and the
unused nodal label. The physical perturbations use the transverse slots. -/
@[expose] noncomputable def fittedMaterialDecode (M B : ℕ) (direction : Bool)
    (l : FittedMaterialLabel M) (word : GalMaterialBit B → Bool) : ℝ :=
  l.elim (fun _ => 0) (fun q => if q.1 then galMaterialDecoder B (direction,q.2.1) word else 0)

/-- The public compiler emits the original word queries between the
reference-gradient preparation and its inverse. -/
@[expose] noncomputable def fittedMaterialWord (N r B : ℕ) (hr : 0 < r)
    (empty : Fin N) (direction : Bool) :=
  galSandwichWord (fittedMaterialPrepare (N*r) N B empty) empty
    (fittedMaterialAddress N r hr empty) (fittedMaterialDecode (N*r) B direction)

set_option maxHeartbeats 1200000 in
/-- For all material tables on the original blocks, the same word has
the claimed gradient corner and exact raw and macro operation counts. -/
theorem fitted_material_word_eval (N r B : ℕ) (hr : 0 < r) (empty : Fin N) (direction : Bool)
    (table : Fin N → GalMaterialBit B → Bool)
    (promise : ∀ j, galMaterialField B (table j) 0 ∈ Set.Icc 1 2 ∧
      |galMaterialField B (table j) 1| ≤ 1 ∧ |galMaterialField B (table j) 2| ≤ 1 ∧
      |galMaterialField B (table j) 3| ≤ 1) :
    let F := fittedMaterialFrame (N*r)
    let E := adaptiveCoordinateMatrix (fittedMaterialInput (M := N*r) (B := B) empty)
    let word := fittedMaterialWord N r B hr empty direction
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 5 ∧
      Eᴴ * evaluate (galWordOracle table) word * E =
      Fᴴ * diagonal (fun l => (fittedMaterialDecode (N*r) B direction l
        (table (fittedMaterialAddress N r hr empty l)) : ℂ)) * F := by
  dsimp only
  let addr := fittedMaterialAddress N r hr empty
  let decode := fittedMaterialDecode (N*r) B direction
  have modulus (l : FittedMaterialLabel (N*r)) : |decode l (table (addr l))| ≤ 1 := by
    rcases l with i | ⟨axis,cell,isNegative⟩
    · norm_num [decode,fittedMaterialDecode]
    · cases axis
      · norm_num [decode,fittedMaterialDecode]
      · obtain ⟨a,b,d,c⟩ := promise (materialAddress N r hr cell.1)
        exact gal_material_decoder_bounded B (direction,cell) _ a b d c
  have prepare := Classical.choose_spec (fitted_material_prepare_exists (N*r) N B empty)
  obtain ⟨well,queries,gates⟩ := gal_sandwich_resources (fittedMaterialPrepare (N*r) N B empty)
    prepare.1 empty addr decode
  exact ⟨well,queries,gates,gal_lookup_sandwich_block table empty addr decode
    (fittedMaterialFrame (N*r)) _ (fittedMaterialPrepare (N*r) N B empty) prepare.2 modulus⟩

/-- Select the physical base coefficient or the reference coefficient
plus the physical directional coefficient. Both are decoded on the
original material addresses. -/
@[expose] noncomputable def fittedTableCoefficient (N r B : ℕ) (hr : 0 < r)
    (direction : Bool) (table : Fin N → GalMaterialBit B → Bool) (c : Fin (N*r) × Fin (N*r)) : ℝ :=
  let g := galMaterialField B (table (materialAddress N r hr c.1))
  let χ : ℝ := if 2*c.2.val < N*r then 1 else 0
  let γ : ℝ := ((2 : ℝ)^26)⁻¹
  (if direction then 2 + (g 2 + γ*χ*g 3) else g 0 + γ*χ*g 1) / Real.pi^2

/-- The signed physical direction decoded from the very same material word. -/
@[expose] noncomputable def fittedTableDirection (N r B : ℕ) (hr : 0 < r)
    (table : Fin N → GalMaterialBit B → Bool) : Fin (N*r) × Fin (N*r) → ℝ :=
  fittedTableCoefficient N r B hr true table - fun _ => 2/Real.pi^2

/-- The directional defect in the paid block is the negative of the
direction in the discrete weak equation. -/
theorem fitted_table_direction_mulVec (N r B : ℕ) (hr : 0 < r)
    (table : Fin N → GalMaterialBit B → Bool) (v : FittedInterior (N*r) → ℝ) :
    (fittedReferenceMatrix (N*r) - fittedNodalMatrix (fittedTableCoefficient N r B hr true table)) *ᵥ v =
      -fittedDirection (fittedTableDirection N r B hr table) v := by
  let a : Fin (N*r) × Fin (N*r) → ℝ := fun _ => 2/Real.pi^2
  let t := fittedTableCoefficient N r B hr true table
  have h : a + fittedTableDirection N r B hr table = t := by
    change a + (t - a) = t
    abel
  have hA := fitted_stiffness_add_direction a (fittedTableDirection N r B hr table)
  rw [h] at hA
  rw [Matrix.sub_mulVec, fittedReferenceMatrix, fitted_nodal_mulVec, fitted_nodal_mulVec, hA]
  change fittedStiffness a v - (fittedStiffness a v + fittedDirection _ v) = _
  abel

/-- The exact decoder normalization turns a routed transverse rotation
into the relative stiffness defect on that physical fine cell. -/
theorem fitted_material_decode_defect (N r B : ℕ) (hr : 0 < r) (empty : Fin N) (direction : Bool)
    (table : Fin N → GalMaterialBit B → Bool) (slot : FittedGaussSlot (N*r)) :
    (17/32 : ℝ) * fittedMaterialDecode (N*r) B direction (.inr slot)
      (table (fittedMaterialAddress N r hr empty (.inr slot))) =
    fittedGaussWeight (fun _ => 2/Real.pi^2) slot -
      fittedGaussWeight (fittedTableCoefficient N r B hr direction table) slot := by
  rcases slot with ⟨axis,cell,gauss⟩
  cases axis <;> cases direction <;>
    simp only [fittedMaterialDecode, fittedMaterialAddress, Sum.elim_inr, fittedGaussWeight,
      fittedTableCoefficient, galMaterialDecoder, Bool.false_eq_true, ite_false, ite_true]
  all_goals field_simp [Real.pi_ne_zero]; ring

set_option maxHeartbeats 1200000 in
/-- The paid block in the nodal frame is exactly the preconditioned
difference of two assembled physical stiffness matrices at scale 17/32. -/
theorem fitted_material_word_physical (N r B : ℕ) (hr : 0 < r) (empty : Fin N) (direction : Bool)
    (table : Fin N → GalMaterialBit B → Bool)
    (promise : ∀ j, galMaterialField B (table j) 0 ∈ Set.Icc 1 2 ∧
      |galMaterialField B (table j) 1| ≤ 1 ∧ |galMaterialField B (table j) 2| ≤ 1 ∧
      |galMaterialField B (table j) 3| ≤ 1) :
    let E := adaptiveCoordinateMatrix (fittedMaterialInput (M := N*r) (B := B) empty)
    let word := fittedMaterialWord N r B hr empty direction
    let S := fittedWhitening (N*r)
    (17/32 : ℂ) • (Eᴴ * evaluate (galWordOracle table) word * E) =
      Matrix.map (Sᵀ * (fittedReferenceMatrix (N*r) -
        fittedNodalMatrix (fittedTableCoefficient N r B hr direction table)) * S) Complex.ofReal := by
  dsimp only
  rw [(fitted_material_word_eval N r B hr empty direction table promise).2.2.2,
    fittedReferenceMatrix, ← fitted_gradient_defect, Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.conjTranspose_apply, fittedMaterialFrame,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro slot _
  have h := congrArg Complex.ofReal (fitted_material_decode_defect N r B hr empty direction table slot)
  rw [Complex.ofReal_mul] at h
  push_cast at h
  simp only [Pi.sub_apply, Complex.ofReal_sub]
  rw [← h]
  ring

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
