module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLoadReadout
public import Qatlib.Concepts.AmplitudeCore.InvFreePhase.SubspaceUnitary
public import Qatlib.Concepts.ChannelTheory.Naimark.ContractionBorn
public import Qatlib.Concepts.CoherentSim.CoherentOAA.BlockRobustness

/-!
# A paid rectangular block for the fitted load


The public finite-element load matrix maps amplitudes at raw load
addresses to preconditioned nodal coefficients. A single routed
lookup reads the amplitudes into a clean corner, followed by a
rectangular contraction on the public geometry.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.ChannelTheory.Naimark.ContractionBorn
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MatrixAlgebra.TupleMatrices
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The public, preconditioned nodal column for each original load
address, including both halves in paired mode. -/
@[expose] noncomputable def galFittedLoadMatrix (mode : GalLoadMode) (L r : ℕ) (hr : 0 < r) :
    Matrix (FittedInterior (L*mode.materials*r)) (Fin L) ℂ :=
  fun i j => ((fittedComplexWhitening (L*mode.materials*r))ᴴ *
    galFittedLoadColumn (galProblemLoadBasis mode L r hr j)) i ()

/-- The same two fields use the same public rectangular matrix. -/
theorem gal_fitted_load_matrix_apply (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (field : Bool) :
    galFittedLoadMatrix mode L r hr *ᵥ
      (fun j => (galLoadAmplitude B field (galProblemLoads table j) : ℂ)) =
      fun i => ((fittedComplexWhitening (L*mode.materials*r))ᴴ *
        galFittedLoadColumn (galProblemSource mode L r B hr field table)) i () := by
  have h := gal_problem_source_basis mode L r B hr table field
  let coeff (j : Fin L) : ℝ := galLoadAmplitude B field (galProblemLoads table j)
  let basis := galProblemLoadBasis mode L r hr
  let S := (fittedComplexWhitening (L*mode.materials*r))ᴴ
  have load : galFittedLoadColumn (galProblemSource mode L r B hr field table) =
      ∑ j, (coeff j : ℂ) • galFittedLoadColumn (basis j) := by
    rw [h]
    ext i u
    cases u
    simp only [galFittedLoadColumn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.smul_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by
      dsimp only [coeff,basis]
      ring
  funext i
  change _ = (S*galFittedLoadColumn (galProblemSource mode L r B hr field table)) i ()
  rw [load, Matrix.mul_sum]
  simp only [galFittedLoadMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, S]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {O : Type} [Fintype O] [DecidableEq O] {L : ℕ}

/-- Public load amplitudes are represented by a single positive
normalization, chosen before either raw field is read. -/
@[expose] noncomputable def galLoadScale (K : Matrix O (Fin L) ℂ) : ℝ :=
  max (1/(L : ℝ)) (Real.sqrt L * ‖K‖)

omit [DecidableEq O] in
/-- Scaling the rectangular load matrix by the uniform preparation
factor gives a contraction. -/
theorem gal_load_scale_contraction (K : Matrix O (Fin L) ℂ) (hL : 0 < L) :
    0 < galLoadScale K ∧
      ‖((Real.sqrt L / galLoadScale K : ℝ) : ℂ) • K‖ ≤ 1 := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have pos : 0 < galLoadScale K := (by positivity : 0 < 1/(L : ℝ)).trans_le (le_max_left _ _)
  refine ⟨pos,?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_eq_mul_div]
  exact (div_le_one pos).mpr (le_max_right _ _)

abbrev GalPreparedLoadLabel (O : Type) (L : ℕ) := (O ⊕ Fin L) × Bool

private def galPreparedLoadInput (O : Type) (L : ℕ) : Fin L ↪ GalPreparedLoadLabel O L :=
  ⟨fun j => (.inr j, true), fun _ _ h => Sum.inr.inj (congrArg Prod.fst h)⟩

private def galPreparedLoadOutput (O : Type) (L : ℕ) : O ↪ GalPreparedLoadLabel O L :=
  ⟨fun i => (.inl i, false), fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)⟩

/-- Complete the public adjoint load matrix to an isometric frame
using the squared norm of the missing component. -/
private noncomputable def galLoadLeftFrame (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) :
    Matrix (GalPreparedLoadLabel O L) O ℂ :=
  fun x i => stack (hermitianDilation K) (by rwa [hermitianDilation_norm]) x (.inl i)

private theorem gal_load_left_frame_gram (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) :
    (galLoadLeftFrame K hK)ᴴ * galLoadLeftFrame K hK = 1 := by
  ext i j
  have bound : ‖hermitianDilation K‖ ≤ 1 := by rwa [hermitianDilation_norm]
  have h := congrFun (congrFun (stack_gram _ bound) (Sum.inl i)) (Sum.inl j)
  simpa only [galLoadLeftFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Sum.inl.injEq] using h

private theorem gal_load_left_frame_entry (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1)
    (i : O) (j : Fin L) :
    (galLoadLeftFrame K hK)ᴴ i (galPreparedLoadInput O L j) = K i j := by
  simp [galLoadLeftFrame, galPreparedLoadInput, stack,
    Qatlib.Concepts.ChannelTheory.Naimark.ContractionInstrument.kraus, hermitianDilation]

variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

abbrev GalPreparedLoadSpace (O : Type) (L : ℕ) (A D : Type) :=
  RoutedWordSpace (GalPreparedLoadLabel O L) A D

private theorem gal_load_prepare_exists (empty : A) (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) :
    let X := GalPreparedLoadSpace O L A D
    let E := adaptiveCoordinateMatrix ((galPreparedLoadOutput O L).trans (galSeedEmbedding (D := D) empty))
    ∃ V : Matrix X X ℂ, V ∈ Matrix.unitaryGroup X ℂ ∧
      V*E = galSeedFrame (D := D) empty * galLoadLeftFrame K hK := by
  dsimp only
  let X := GalPreparedLoadSpace O L A D
  let E : Matrix X O ℂ :=
    adaptiveCoordinateMatrix ((galPreparedLoadOutput O L).trans (galSeedEmbedding empty))
  let S : Matrix X (GalPreparedLoadLabel O L) ℂ := galSeedFrame empty
  let F := S*galLoadLeftFrame K hK
  have hE : Eᴴ*E = 1 := adaptiveCoordinateMatrix_gram _
  have hF : Fᴴ*F = 1 := by
    have hS : Sᴴ*S = 1 := adaptiveCoordinateMatrix_gram (galSeedEmbedding empty)
    dsimp only [F]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS,
      Matrix.one_mul, gal_load_left_frame_gram]
  have one_eq : (1 : Matrix O O ℂ) = (@Matrix.one O ℂ (Classical.decEq _) _ _).one := by
    ext i j
    change (if i = j then (1 : ℂ) else 0) =
      @ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0
    split_ifs <;> rfl
  obtain ⟨V,legal,act⟩ := adaptiveHistoryIsometries_transport
    (rectangularAction E (hE.trans one_eq)) (rectangularAction F (hF.trans one_eq))
  refine ⟨V,legal,?_⟩
  ext i j
  have h := congrArg (fun q : EuclideanSpace ℂ X => q.ofLp i)
    (act (WithLp.toLp 2 (Ket j)))
  change (V *ᵥ (E *ᵥ Ket j)) i = (F *ᵥ Ket j) i at h
  rw [Matrix.mulVec_mulVec] at h
  have entry (T : Matrix X O ℂ) : (T *ᵥ Ket j) i = T i j := by
    simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite]
  rw [entry,entry] at h
  exact h

private noncomputable def galLoadDecode (empty : A) (address : Fin L → A)
    (value : (D → Bool) → ℝ) :
    (GalPreparedLoadLabel O L → A) × (GalPreparedLoadLabel O L → (D → Bool) → ℝ) :=
  (fun x => x.1.elim (fun _ => empty) address,
   fun x w => x.1.elim (fun _ => 0) (fun _ => if x.2 then value w else 0))

private noncomputable def galLoadInputFrame (O : Type) [Fintype O] [DecidableEq O] (L : ℕ) (D : Type)
    [Fintype D] (empty : A) : Matrix (GalPreparedLoadSpace O L A D) (Fin L) ℂ :=
  galSeedFrame (I := GalPreparedLoadLabel O L) (D := D) empty *
    adaptiveCoordinateMatrix (galPreparedLoadInput O L)

private theorem gal_load_input_isometry (empty : A) :
    (galLoadInputFrame O L D empty)ᴴ * galLoadInputFrame O L D empty = 1 := by
  let S := galSeedFrame (I := GalPreparedLoadLabel O L) (D := D) empty
  let R := adaptiveCoordinateMatrix (galPreparedLoadInput O L)
  have hS : Sᴴ*S = 1 := adaptiveCoordinateMatrix_gram (galSeedEmbedding empty)
  have hR : Rᴴ*R = 1 := adaptiveCoordinateMatrix_gram _
  change (S*R)ᴴ*(S*R) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, Matrix.one_mul, hR]

/-- Prepare a uniform raw address, look up its signed amplitude, then
apply the public load contraction. The only input-dependent gates
in the word are the original lookup and its inverse. -/
noncomputable def galPaidLoadWord (empty : A) (address : Fin L → A) (value : (D → Bool) → ℝ)
    (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) :
    List (AdjointStep (GalPreparedLoadSpace O L A D)) :=
  let V := Classical.choose (gal_load_prepare_exists (D := D) empty K hK)
  let U := frameUnitary (galLoadInputFrame O L D empty) (QFTMatrix L)
  let rule := galLoadDecode (O := O) empty address value
  .gate Vᴴ :: (galWordLookup empty rule.1 rule.2 ++ [.gate U])

/-- Every load has the five public positions of one routed paired query. -/
theorem gal_paid_load_shape (empty : A) (address : Fin L → A) (value : (D → Bool) → ℝ)
    (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) :
    ∃ F U R V P, galPaidLoadWord empty address value K hK =
      [.gate F,.gate U,.backward,.gate R,.forward,.gate V,.gate P] := by
  unfold galPaidLoadWord galWordLookup
  exact ⟨_,_,_,_,_,rfl⟩

/-- The rectangular readout uses precisely two XOR queries and five
public matrix operations, independently of either load field. -/
theorem gal_paid_load_resources (empty : A) (address : Fin L → A) (value : (D → Bool) → ℝ)
    (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) (hL : 0 < L) :
    let w := galPaidLoadWord empty address value K hK
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2 ∧ adjointGateCount w = 5 := by
  let rule := galLoadDecode (O := O) empty address value
  have raw := (gal_word_lookup_resources empty rule.1 rule.2).1
  have left := (Classical.choose_spec (gal_load_prepare_exists (D := D) empty K hK)).1
  have right := frameUnitary_unitary (galLoadInputFrame O L D empty)
    (gal_load_input_isometry (D := D) empty) (QFTMatrix L) (qftMatrix_unitary hL)
  dsimp only
  unfold galPaidLoadWord
  refine ⟨(WellFormedAdjointCircuit.gate_cons_iff _ _).mpr
    ⟨by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem left,
      raw.append ((WellFormedAdjointCircuit.gate_cons_iff _ _).mpr ⟨right,.nil⟩)⟩,rfl,rfl⟩

/-- The designated clean nodal output frame of the preconditioned load. -/
noncomputable def galPaidLoadOut (O : Type) [DecidableEq O] (L : ℕ) (D : Type) [Fintype D] (empty : A) :
    Matrix (GalPreparedLoadSpace O L A D) O ℂ :=
  adaptiveCoordinateMatrix ((galPreparedLoadOutput O L).trans (galSeedEmbedding empty))

/-- The public starting address of the uniform loading word. -/
noncomputable def galPaidLoadSeed (O : Type) [Fintype O] [DecidableEq O] (L : ℕ) (D : Type) [Fintype D] (empty : A)
    (hL : 0 < L) : QState (GalPreparedLoadSpace O L A D) :=
  galLoadInputFrame O L D empty *ᵥ Ket (⟨0,hL⟩ : Fin L)

omit [Fintype A] [DecidableEq D] in
/-- The uniform loading word starts from the clean zero address. -/
theorem gal_paid_load_seed_eq (empty : A) (hL : 0 < L) :
    galPaidLoadSeed O L D empty hL =
      Qatlib.Foundations.PureStateMath.Ket (galWordSeed empty (.inr (⟨0,hL⟩ : Fin L),true)) := by
  unfold galPaidLoadSeed galLoadInputFrame
  rw [← Matrix.mulVec_mulVec]
  funext x
  simp [Matrix.mulVec, dotProduct, adaptiveCoordinateMatrix, galSeedFrame, galSeedEmbedding,
    galPreparedLoadInput, Qatlib.Foundations.PureStateMath.Ket, eq_comm]

/-- The adjoint load frame reads the corresponding clean nodal entry. -/
theorem gal_paid_load_out_at (empty : A) (ψ : QState (GalPreparedLoadSpace O L A D)) (i : O) :
    ((galPaidLoadOut O L D empty)ᴴ *ᵥ ψ) i =
      ψ (galWordSeed empty (.inl i,false)) := by
  simp [galPaidLoadOut, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    adaptiveCoordinateMatrix, galPreparedLoadOutput, galSeedEmbedding, eq_comm]

/-- The paid word produces the public preconditioner applied to the
same raw amplitudes, with the known factor from uniform preparation. -/
theorem gal_paid_load_corner (empty : A) (address : Fin L → A) (value : (D → Bool) → ℝ)
    (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) (hL : 0 < L) (table : A → D → Bool)
    (bounded : ∀ j, |value (table (address j))| ≤ 1) :
    (galPaidLoadOut O L D empty)ᴴ *ᵥ
      (evaluate (galWordOracle table) (galPaidLoadWord empty address value K hK) *ᵥ
        galPaidLoadSeed O L D empty hL) =
      ((Real.sqrt L : ℂ)⁻¹) • (K *ᵥ fun j => (value (table (address j)) : ℂ)) := by
  let X := GalPreparedLoadSpace O L A D
  let S : Matrix X (GalPreparedLoadLabel O L) ℂ := galSeedFrame empty
  let E := galPaidLoadOut O L D empty
  let R : Matrix (GalPreparedLoadLabel O L) (Fin L) ℂ :=
    adaptiveCoordinateMatrix (galPreparedLoadInput O L)
  let F := galLoadLeftFrame K hK
  let V := Classical.choose (gal_load_prepare_exists (D := D) empty K hK)
  let U := frameUnitary (galLoadInputFrame O L D empty) (QFTMatrix L)
  let rule := galLoadDecode (O := O) empty address value
  let words := galWordLookup empty rule.1 rule.2
  let raw := evaluate (galWordOracle table) words
  have fit : V*E = S*F := (Classical.choose_spec (gal_load_prepare_exists (D := D) empty K hK)).2
  have spread : U*(S*R) = (S*R)*QFTMatrix L :=
    frameUnitary_frame (galLoadInputFrame O L D empty) (gal_load_input_isometry (D := D) empty) _
  have bound (x : GalPreparedLoadLabel O L) : |rule.2 x (table (rule.1 x))| ≤ 1 := by
    rcases x with ⟨i | j, b⟩
    · norm_num [rule,galLoadDecode]
    · cases b
      · norm_num [rule,galLoadDecode]
      · exact bounded j
  let a := fun x => (rule.2 x (table (rule.1 x)) : ℂ)
  have lookup : Sᴴ*raw*S = diagonal a := gal_word_lookup_diagonal table empty rule.1 rule.2 bound
  have ev : evaluate (galWordOracle table) (galPaidLoadWord empty address value K hK) =
      Vᴴ*(raw*U) := by
    simp only [galPaidLoadWord, evaluate, instructionMatrix, evaluate_append, Matrix.mul_one]
    rfl
  have Rdiag : Fᴴ * diagonal a * R = K * diagonal (fun j => (value (table (address j)) : ℂ)) := by
    have entry (x : GalPreparedLoadLabel O L) (j : Fin L) :
        R x j = (if x = galPreparedLoadInput O L j then (1 : ℂ) else 0) := by
      simp [R,adaptiveCoordinateMatrix,eq_comm]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single (galPreparedLoadInput O L j)]
    · rw [Matrix.mul_diagonal, entry, ite_eq_left rfl, mul_one, gal_load_left_frame_entry]
      rfl
    · intro x _ hx
      rw [entry, ite_eq_right hx, mul_zero]
    · simp
  change Eᴴ *ᵥ (evaluate _ _ *ᵥ ((S*R) *ᵥ Ket _)) = _
  rw [ev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have product : Eᴴ * (Vᴴ * (raw * U)) * (S*R) = Fᴴ * diagonal a * R * QFTMatrix L := by
    calc
      _ = (V*E)ᴴ * raw * (U*(S*R)) := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [fit, spread, Matrix.conjTranspose_mul, ← lookup]
        simp only [Matrix.mul_assoc]
  have qft : QFTMatrix L *ᵥ Ket (⟨0,hL⟩ : Fin L) = fun _ => (Real.sqrt L : ℂ)⁻¹ :=
    qftMatrix_ket_zero L hL
  rw [product, Rdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qft]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
    ring
  · intro x _ hx
    rw [ite_eq_right (Ne.symm hx), zero_mul, mul_zero]
  · simp

/-- The norm of the actually prepared nodal corner is at most one
uniformly over all bounded words, with either sign of the amplitude. -/
theorem gal_paid_load_corner_norm (empty : A) (address : Fin L → A) (value : (D → Bool) → ℝ)
    (K : Matrix O (Fin L) ℂ) (hK : ‖K‖ ≤ 1) (hL : 0 < L) (table : A → D → Bool)
    (bounded : ∀ j, |value (table (address j))| ≤ 1) :
    ‖(WithLp.toLp 2 ((galPaidLoadOut O L D empty)ᴴ *ᵥ
      (evaluate (galWordOracle table) (galPaidLoadWord empty address value K hK) *ᵥ
        galPaidLoadSeed O L D empty hL)) : EuclideanSpace ℂ O)‖ ≤ 1 := by
  rw [gal_paid_load_corner empty address value K hK hL table bounded, WithLp.toLp_smul, norm_smul]
  let v : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 (fun j => (value (table (address j)) : ℂ))
  have input : ‖v‖ ≤ Real.sqrt L := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one]
      using (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
        (pow_le_pow_left₀ (norm_nonneg (v j)) (by simpa [v, Complex.norm_real, Real.norm_eq_abs] using bounded j) 2 :
          ‖v j‖^2 ≤ (1 : ℝ)^2)))
  have out := Matrix.l2_opNorm_mulVec K v
  have sqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos sqrt_pos]
  refine (mul_le_mul_of_nonneg_left out (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hK input (norm_nonneg _) zero_le_one)
    (by positivity)).trans_eq (by rw [one_mul, inv_mul_cancel₀ sqrt_pos.ne'])

/-- All promised ordinary and paired inputs load either preconditioned
right-hand side on the same raw port with no table-dependent
normalization or public matrix. -/
theorem gal_fitted_paid_load (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r) (hL : 0 < L)
    (empty : GalProblemAddress mode L) (field : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) (promise : GalFittedProblemPromise table) :
    let K := galFittedLoadMatrix mode L r hr
    let σ := galLoadScale K
    let K' := ((Real.sqrt L / σ : ℝ) : ℂ) • K
    let load := fun w => galLoadAmplitude B field (galProblemLoadBits w)
    let word := galPaidLoadWord empty Sum.inr load K' (gal_load_scale_contraction K hL).2
    let X := FittedInterior (L*mode.materials*r)
    let result := (galPaidLoadOut X L (GalProblemBit B) empty)ᴴ *ᵥ
      (evaluate (galWordOracle table) word *ᵥ galPaidLoadSeed X L (GalProblemBit B) empty hL)
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 5 ∧
      (σ : ℂ) • result = fun i => ((fittedComplexWhitening (L*mode.materials*r))ᴴ *
        galFittedLoadColumn (galProblemSource mode L r B hr field table)) i () := by
  dsimp only
  let K := galFittedLoadMatrix mode L r hr
  have ⟨pos,contract⟩ := gal_load_scale_contraction K hL
  obtain ⟨w,q,g⟩ := gal_paid_load_resources empty Sum.inr
    (fun bits => galLoadAmplitude B field (galProblemLoadBits bits)) _ contract hL
  refine ⟨w,q,g,?_⟩
  rw [gal_paid_load_corner _ _ _ _ _ hL table (fun j => promise.2.2.2 j field)]
  rw [Matrix.smul_mulVec, smul_smul, smul_smul]
  rw [← gal_fitted_load_matrix_apply mode L r B hr table field]
  have posL : 0 < (L : ℝ) := by exact_mod_cast hL
  have hs : ((Real.sqrt L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 posL).ne'
  have hσ : (galLoadScale K : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  have fac : (galLoadScale K : ℂ) * ((Real.sqrt L : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt L / galLoadScale K : ℝ) : ℂ) = 1 := by push_cast; field_simp
  rw [show ((galLoadScale (galFittedLoadMatrix mode L r hr) : ℝ) : ℂ) *
    ((Real.sqrt L : ℝ) : ℂ)⁻¹ *
    ((Real.sqrt L / galLoadScale (galFittedLoadMatrix mode L r hr) : ℝ) : ℂ) = 1 from fac, one_smul]
  rfl

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
