module

import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedMaterialWord
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedPhysicalLoads
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNativeCopy
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinRawJointCounter
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PaidJointReadout
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PairQuantumLower
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PairRandomizedLower
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.TensorCellEnergy
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.TransverseJump
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.WeightedTransverseExtension
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLoadReadout
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLayerSchedule
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedTaggedMaterial
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinElementaryTape
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinFourier
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinCleanCheckpoint
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinMaterialChain
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedPreconditionedLoad
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNativeReflection
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinObservedSelect
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinPhysicalSelect
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinControlledReflection
import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNativeThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Consumers of fitted interpolation, material queries and joint pair readout -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.PureStateMath
open QuantumScientificComputing.GalerkinQuantumGoalCertificates
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open scoped BigOperators Matrix.Norms.L2Operator

/-- Both directions of the actual sampled nodal reconstruction enter the
same broken gradient estimate. -/
theorem fitted_tensor_energy_contract (M : ℕ) (hM : 0 < M) (f : ℝ → ℝ → ℝ) :
    let Δ := (1 : ℝ)/M
    let left := fun c : Fin M × Fin M => c.1.val * Δ
    let bottom := fun c : Fin M × Fin M => c.2.val * Δ
    let nodal := fun i : Fin (M+1) × Fin (M+1) => f (i.1.val * Δ) (i.2.val * Δ)
    ∀ jets : ∀ c, FittedCellJet f (left c) (bottom c) Δ,
      let int := fun c => tensorCellIntegral (left c) (left c+Δ) (bottom c) (bottom c+Δ)
      (∑ c, (int c (fun x y =>
        ((jets c).dx x y - deriv (fun t => enrichedCellInterpolant nodal c t y) x)^2) +
        int c (fun x y =>
          ((jets c).dy x y - deriv (fun t => enrichedCellInterpolant nodal c x t) y)^2))) ≤
        2*Δ^2 * ∑ c, (int c (fun x y => ((jets c).dxx x y)^2) +
          int c (fun x y => ((jets c).dxy x y)^2) +
          int c (fun x y => ((jets c).dyx x y)^2) +
          int c (fun x y => ((jets c).dyy x y)^2)) :=
  enriched_tensor_global_L2 M hM f

set_option maxHeartbeats 1400000 in
/-- The same public compiler is checked against every allowed material
table and both insertions with the physical stiffness normalization. -/
theorem fitted_material_readout_contract (N r B : ℕ) (hr : 0 < r) (empty : Fin N) :
    ∀ direction,
      let word := fittedMaterialWord N r B hr empty direction
      let E := adaptiveCoordinateMatrix (fittedMaterialInput (M := N*r) (B := B) empty)
      let S := fittedWhitening (N*r)
      ∀ table : Fin N → GalMaterialBit B → Bool,
        (∀ j, galMaterialField B (table j) 0 ∈ Set.Icc 1 2 ∧
          |galMaterialField B (table j) 1| ≤ 1 ∧ |galMaterialField B (table j) 2| ≤ 1 ∧
          |galMaterialField B (table j) 3| ≤ 1) →
        WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 5 ∧
          (17/32 : ℂ) • (Eᴴ * evaluate (galWordOracle table) word * E) =
            Matrix.map (Sᵀ * (fittedReferenceMatrix (N*r) -
              fittedNodalMatrix (fittedTableCoefficient N r B hr direction table)) * S) Complex.ofReal := by
  intro direction word E S table promise
  obtain ⟨legal,queries,gates,_⟩ := fitted_material_word_eval N r B hr empty direction table promise
  exact ⟨legal,queries,gates,fitted_material_word_physical N r B hr empty direction table promise⟩

/-- Cutting the genuine infinite weighted spectrum gives the
unweighted tail estimate consumed by the fitted interpolation argument. -/
theorem fitted_weighted_tail_contract (m : ℕ) (hm : 0 < m) (x : GalWeightedSpectrum) :
    ‖galWeightedJump x‖ ≤ 384*‖x‖ ∧
      ‖galUnweightedTail m hm x‖ ≤ (((m : ℝ)/2)^(7/16 : ℝ))⁻¹*‖x‖ :=
  ⟨gal_weighted_jump_bound x,gal_weighted_spectrum_tail m hm x⟩

set_option maxHeartbeats 1800000 in
/-- Physical node columns obtained from the paid reference defects solve
the four fitted weak equations with the integrated input and observation. -/
theorem fitted_loaded_contract (N r B : ℕ) (hr : 0 < r) (empty : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (g p : Fin (N*r) → ℝ) :
    let S := fittedComplexWhitening (N*r)
    let P := fittedOracleDefect N r B hr empty false table
    let D := fittedOracleDefect N r B hr empty true table
    let A := (fittedNodalMatrix (fittedTableCoefficient N r B hr false table)).map Complex.ofReal
    let T := ((fittedReferenceMatrix (N*r)) -
      fittedNodalMatrix (fittedTableCoefficient N r B hr true table)).map Complex.ofReal
    let G := galFittedLoadColumn g
    let F := galFittedLoadColumn p
    let J := galFittedLoadColumn (galObservationField (N*r))
    let primal := galPhysicalFittedPair P D (Sᴴ*G) (Sᴴ*F)
    let dual := galPhysicalFittedPair P D (Sᴴ*J) 0
    A * (S*primal.1) = G ∧ A * (S*primal.2) = F + T * (S*primal.1) ∧
      A * (S*dual.1) = J ∧ A * (S*dual.2) = T * (S*dual.1) :=
  gal_fitted_loaded_neumann_equations N r B hr empty table promise g p

private theorem coordinate_corner_entry {I H : Type} [Fintype H] [DecidableEq H]
    (V : Matrix H H ℂ) (e : I ↪ H) (i j : I) :
    let E := adaptiveCoordinateMatrix e
    (Eᴴ * V * E) i j = V (e i) (e j) := by
  let E := adaptiveCoordinateMatrix e
  have h (x : H) (k : I) : E x k = if x = e k then 1 else 0 := by
    change (if e k = x then (1 : ℂ) else 0) = _
    by_cases eq : e k = x
    · simp only [ite_eq_left eq,ite_eq_left eq.symm]
    · simp only [ite_eq_right eq,ite_eq_right (Ne.symm eq)]
  have left (x : H) : (Eᴴ*V) i x = V (e i) x := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · simp [Matrix.conjTranspose_apply,h]
    · intro r _ hr
      simp [Matrix.conjTranspose_apply,h,hr]
    · simp
  change (Eᴴ*V*E) i j = _
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [h,ite_eq_left rfl,mul_one,left]
  · intro r _ hr
    simp only [h,ite_eq_right hr,mul_zero]
  · simp

set_option maxHeartbeats 1600000 in
private theorem physical_material_probability (N r B : ℕ) (hr : 0 < r)
    (empty : Fin N) (i j : FittedInterior (N*r)) (field : Bool)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table) :
    let e := fittedMaterialInput (M := N*r) (B := B) empty
    galRawTarget (fittedMaterialWord N r B hr empty field) (e j) {e i} table =
      ‖(1 - fittedNormalizedMatrix (fittedTableCoefficient N r B hr field table)) i j‖^2 /
        (17/32 : ℝ)^2 := by
  let e := fittedMaterialInput (M := N*r) (B := B) empty
  let E := adaptiveCoordinateMatrix e
  let V := evaluate (galWordOracle table) (fittedMaterialWord N r B hr empty field)
  unfold galRawTarget MeasureProb BornProb
  change (∑ x ∈ ({e i} : Finset _), ‖(V *ᵥ Qatlib.Foundations.PureStateMath.Ket (e j)) x‖^2) = _
  rw [Finset.sum_singleton,mulVec_ket_apply,← fitted_oracle_defect_identity N r B hr empty field table promise]
  unfold fittedOracleDefect
  change ‖V (e i) (e j)‖^2 = ‖(17/32 : ℂ) * ((Eᴴ * V * E) i j)‖^2 / (17/32 : ℝ)^2
  rw [coordinate_corner_entry V e i j,norm_mul,show ‖(17/32 : ℂ)‖ = 17/32 by norm_num [norm_div]]
  field_simp

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 512 in
/-- A fixed six-run schedule reads both fitted material entry
probabilities on the whole raw material promise, using original queries. -/
theorem fitted_joint_material_counter_contract (M : ℕ) (hM : 2 ≤ M) (N r B : ℕ) (hr : 0 < r)
    (empty : Fin N) (i j : FittedInterior (N*r)) :
    let e := fittedMaterialInput (M := N*r) (B := B) empty
    let body := fittedMaterialWord N r B hr empty
    let code := galRawJointSchedule M body (fun _ => e j) (fun _ => {e i})
    ∀ table : Fin N → GalMaterialBit B → Bool, GalRawMaterialPromise table →
      let run := fun b => galRawCounterState M (by omega) (body b) (e j) {e i} table
      let physical := fun b => ‖(1 - fittedNormalizedMatrix
        (fittedTableCoefficient N r B hr b table)) i j‖^2 / (17/32 : ℝ)^2
      (code.map adjointQueryCount).sum = 12*(2*M-1) ∧
        (code.map adjointGateCount).sum = 6*((2*M-1)*5 + 4*(M-1)+2) ∧
        (3 : ℝ)/4 ≤ MeasureProb
          (TensorState (pairTripleState (run false)) (pairTripleState (run true)))
          (Finset.univ.filter (fun x : GalRawJointOutcome M (FittedMaterialLabel (N*r)) (Fin N) (GalMaterialBit B) =>
            |(galRawJointCenter M x).1 - physical false| ≤ galCounterRadius M ∧
            |(galRawJointCenter M x).2 - physical true| ≤ galCounterRadius M)) := by
  dsimp only
  intro table promise
  have word (b : Bool) := fitted_material_word_eval N r B hr empty b table promise
  have joint := gal_raw_joint_counters M hM (fittedMaterialWord N r B hr empty)
    (fun _ => fittedMaterialInput (M := N*r) (B := B) empty j)
    (fun _ => {fittedMaterialInput (M := N*r) (B := B) empty i}) (fun b => (word b).1) table
  dsimp only at joint
  obtain ⟨queries,gates,prob⟩ := joint
  have q (b : Bool) := (word b).2.1
  have g (b : Bool) := (word b).2.2.1
  refine ⟨queries.trans ?_,gates.trans ?_,?_⟩
  · rw [q false,q true]
    ring
  · rw [g false,g true]
    ring
  · simpa only [physical_material_probability N r B hr empty i j false table promise,
      physical_material_probability N r B hr empty i j true table promise] using prob

#print axioms fitted_tensor_energy_contract
#print axioms fitted_form_derivative_energy
#print axioms fitted_material_readout_contract
#print axioms gal_controlled_word_ket
#print axioms fitted_four_discrete_solutions
#print axioms fitted_table_direction_mulVec
#print axioms gal_half_jump_compression_energy
#print axioms gal_half_jump_separated_energy
#print axioms paid_calibrated_joint_pair_intervals
#print axioms fitted_weighted_tail_contract
#print axioms gal_weighted_jump_basis
#print axioms gal_transverse_mode_energy
#print axioms gal_weighted_slice_contraction
#print axioms fitted_loaded_contract
#print axioms gal_fitted_error_from_residual
#print axioms gal_pair_load_by_parts
#print axioms gal_lower_control_correct
#print axioms gal_native_copy_raw_macro
#print axioms gal_dyadic_address_word
#print axioms fitted_joint_material_counter_contract

/-- The public circuit and tolerance select all readout grids before
the original table is provided. The same measured tape certifies both
physical outputs with the four fitted energy bounds. -/
theorem fitted_full_table_tape_contract {I : Type} [Fintype I] [DecidableEq I]
    (mode : GalLoadMode) (L r B degree : ℕ) (hr : 0 < r)
    (seed : Fin (L*mode.materials)) (ε : ℚ) (hε : 0 < ε)
    (scale : Fin degree × Bool → ℚ) (positive : ∀ j, 0 < scale j)
    (body : Fin degree × Bool → List (AdjointStep
      (RoutedWordSpace I (GalProblemAddress mode L) (GalProblemBit B))))
    (start : Fin degree × Bool → RoutedWordSpace I (GalProblemAddress mode L) (GalProblemBit B))
    (marked : Fin degree × Bool → Finset (RoutedWordSpace I (GalProblemAddress mode L) (GalProblemBit B)))
    (legal : ∀ j, WellFormedAdjointCircuit (body j))
    (calibration : GalPhysicalLayerCalibration mode L r B degree hr seed (fun j =>
      galScheduleLayer ε (scale j) (positive j) j.1.val (body j) (start j) (marked j) (legal j)))
    (ρ : ℝ)
    (normBudget : ∀ table : GalProblemAddress mode L → GalProblemBit B → Bool,
      GalFittedProblemPromise table →
      let M := L*mode.materials*r
      let S := fittedComplexWhitening M
      let g := galProblemSource mode L r B hr false table
      let p := galProblemSource mode L r B hr true table
      ‖Sᴴ*galFittedLoadColumn g‖ ≤ ρ ∧ ‖Sᴴ*galFittedLoadColumn p‖ ≤ ρ ∧
        ‖Sᴴ*galFittedLoadColumn (galObservationField M)‖ ≤ 1)
    (cutoff : (32/15 : ℝ)*((degree : ℝ)+1+17/15)*(ρ*(17/32 : ℝ)^degree) ≤ (ε : ℝ)/8)
    (mesh : ((L*mode.materials*r : ℕ) : ℝ) ^ (-(7/16 : ℝ)) ≤ (1 : ℝ)/(L*mode.coarse))
    (window : (2 : ℝ)^25*((1 : ℝ)/(L*mode.coarse))^2 ≤ (ε : ℝ)) :
    let layer := fun j : Fin degree × Bool =>
      galScheduleLayer ε (scale j) (positive j) j.1.val (body j) (start j) (marked j) (legal j)
    (∀ j, ((layer j).tapes.map adjointQueryCount).sum =
      (2*(layer j).repetitions+1)*((2*(layer j).grid-1)*adjointQueryCount (body j)) ∧
      ((layer j).tapes.map adjointGateCount).sum =
        (2*(layer j).repetitions+1)*((2*(layer j).grid-1)*adjointGateCount (body j) +
          4*((layer j).grid-1)+galCounterFourierCost (layer j).grid (layer j).bits)) ∧
    ∀ (table : GalProblemAddress mode L → GalProblemBit B → Bool), GalFittedProblemPromise table →
      let N := L*mode.materials
      let a := fittedTableCoefficient N r B hr false (galProblemMaterial table)
      let b := fittedTableDirection N r B hr (galProblemMaterial table)
      let g := galProblemSource mode L r B hr false table
      let p := galProblemSource mode L r B hr true table
      let h := (1 : ℝ)/(L*mode.coarse)
      let η := ((N*r : ℕ) : ℝ) ^ (-(7/16 : ℝ))
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (C : GalContinuousBoundary (N*r) E a b g p), GalFittedSpectralBoundary C η →
        ∃ u z t w, GalContinuousWeak C u z t w ∧
          (let nodes := galRealNodes N r B hr seed (galProblemMaterial table) g p
           ‖u - C.lift nodes.primal‖ ≤ 600*h ∧ ‖z - C.lift nodes.adjoint‖ ≤ 600*h ∧
           ‖t - C.lift nodes.tangent‖ ≤ 1800*h ∧ ‖w - C.lift nodes.adjointTangent‖ ≤ 1800*h) ∧
          (3 : ℝ)/4 ≤ SignedMean.mass (galLayeredLaw layer table) (fun record =>
            ∀ field : Bool,
              let result := galMeasuredInterval layer ε record field
              let physical := C.observation (if field then t else u)
              (result.1 : ℝ) ≤ physical ∧ physical ≤ (result.2 : ℝ)) := by
  let layer := fun j : Fin degree × Bool =>
    galScheduleLayer ε (scale j) (positive j) j.1.val (body j) (start j) (marked j) (legal j)
  have positiveR : 0 < (ε : ℝ) := by exact_mod_cast hε
  have confidence : ∑ j, (layer j).failure ≤ (1 : ℝ)/4 := by
    refine (Finset.sum_le_sum fun j _ => gal_schedule_layer_failure ε (scale j) (positive j)
      j.1.val (body j) (start j) (marked j) (legal j)).trans ?_
    exact (gal_schedule_sum_failure degree).trans (by norm_num)
  have radii (field : Bool) :
      ∑ k : Fin degree, (layer (k,field)).radius ≤ (ε : ℝ)/4 := by
    refine (Finset.sum_le_sum fun k _ => gal_schedule_layer_radius ε (scale (k,field)) hε
      (positive (k,field)) k.val (body (k,field)) (start (k,field))
      (marked (k,field)) (legal (k,field))).trans ?_
    exact (gal_schedule_sum_tolerance ε hε degree).trans (by linarith)
  refine ⟨fun j => (layer j).resources,?_⟩
  intro table promised N a b g p h η
  obtain ⟨gBound,pBound,jBound⟩ := normBudget table promised
  exact gal_measured_fitted_intervals mode L r B degree hr seed layer calibration ε confidence
    radii table promised ρ gBound pBound jBound cutoff mesh positiveR window

#print axioms fitted_full_table_tape_contract
#print axioms gal_tagged_material_word
#print axioms gal_initial_load_paid_score
#print axioms gal_scheduled_initial_layer
#print axioms GalContinuousBoundary.directional_remainder
#print axioms gal_elementary_expansion_resources
#print axioms gal_elementary_tape_measure
#print axioms gal_elementary_uniform_macro
#print axioms gal_recorded_median_comparisons

/-- The binary Fourier refinement of a scheduled shot preserves the
recorded outcome and replaces only its two Fourier operation charges. -/
theorem fitted_scheduled_fourier_contract {I A D : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (ε scale : ℚ) (positive : 0 < scale) (k : ℕ)
    (body : List (AdjointStep (RoutedWordSpace I A D))) (start : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (legal : WellFormedAdjointCircuit body)
    (table : A → D → Bool) :
    let n := galLayerPrecision ε scale k
    let layer := galScheduleLayer ε scale positive k body start marked legal
    let word := galFourierCounterWord n body start marked
    evaluate (permMatrix (galRawCounterToggle table)) word *ᵥ
      Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingAmplitudeEstimation.input
        (2^n) (by positivity) start = layer.state table ∧
    adjointQueryCount word = (2*layer.grid-1)*adjointQueryCount body ∧
    adjointGateCount word = (2*layer.grid-1)*adjointGateCount body + 4*(layer.grid-1) +
      2*(n+n*(n-1)/2+n/2) := by
  dsimp only
  refine ⟨?_,gal_fourier_counter_resources _ body start marked legal⟩
  rw [gal_fourier_counter_eval, GalCounterLayer.state_eq_raw]
  rfl

#print axioms fitted_scheduled_fourier_contract
#print axioms gal_tagged_checkpoint_product
#print axioms gal_tagged_material_chain
#print axioms gal_fitted_paid_load

example : galNeumannPath 3 true 0 = [true,false,false] ∧
    galNeumannPath 3 true 1 = [false,true,false] ∧
    galNeumannPath 3 true 2 = [false,false,true] ∧
    galNeumannPath 3 true 3 = [false,false,false] ∧ galNeumannLoadField 3 true 3 = true := by
  decide

example :
    let word := galObservedWord (H := Unit) (m := 4) (fun _ _ => 1) (galNeumannSkeleton 3)
    adjointQueryCount word = 8 ∧ adjointGateCount word = 26 :=
  (gal_observed_neumann_resources (H := Unit) 3 (fun _ _ => 1) (fun _ _ => Submonoid.one_mem _)).2

#print axioms gal_native_zero_reflection_resources
#print axioms gal_neumann_material_select
#print axioms gal_observed_neumann_resources
#print axioms gal_observed_neumann_score
#print axioms gal_observed_select_error

/-- The paid preparation has the physical score and resource counts on
the same word for both fields, including all direction slots. -/
theorem fitted_joint_positive_layer_contract (mode : GalLoadMode) (L r B k : ℕ)
    (hr : 0 < r) (hL : 0 < L) (seed : Fin (L*mode.materials)) (empty : GalProblemAddress mode L)
    (field : Bool) (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (promise : GalFittedProblemPromise table) :
    let d := k+1
    let w := galPhysicalObservedWord mode L r B hr hL seed empty d field
    let O := parallelOracle (J := Fin (d+1) × Bool) (galJointExtendedOracle mode L r B table d)
    let start := (false,galSavedFrame (galJointSeed mode L r B hL empty) d ())
    let obs := (fittedComplexWhitening (L*mode.materials*r))ᴴ *
      galFittedLoadColumn (galObservationField (L*mode.materials*r))
    let κ := (17/32 : ℝ)^d * galLoadScale (galFittedLoadMatrix mode L r hr) * galObservationScale obs
    let run := evaluate O w *ᵥ Ket ((0,false),start)
    (if field then ((d+1 : ℕ) : ℝ)*κ else κ) * (2*MeasureProb run (galObservedMarked (d+1))-1) =
        galFittedLevelScore (L*mode.materials) r B hr seed (galProblemMaterial table)
          (galProblemSource mode L r B hr false table) (galProblemSource mode L r B hr true table) d field ∧
      WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2*(k+2) ∧ adjointGateCount w = 6*(k+2)+3 := by
  exact gal_physical_observed_score mode L r B hr hL seed empty (k+1) field table promise

#print axioms gal_joint_slot_overlap
#print axioms gal_physical_observed_score
#print axioms gal_physical_layout_oracle
#print axioms gal_physical_workspace_card
#print axioms gal_native_controlled_zero_coherent
#print axioms gal_controlled_seed_matrix
#print axioms gal_native_threshold_basis
#print axioms gal_native_threshold_resources
