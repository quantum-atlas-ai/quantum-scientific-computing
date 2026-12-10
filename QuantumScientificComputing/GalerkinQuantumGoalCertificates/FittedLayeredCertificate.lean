module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedProblemInput
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedTargetLevels
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLayeredTape

/-!
# Physical interval certificate from a layered raw tape


The numerical and physical parts are joined at the actual signed Neumann
scalars. The layer-preparation contract is quantified over the original
input class before any material or load word is selected.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open scoped BigOperators Matrix.Norms.L2Operator

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

@[expose] def GalLoadMode.coarse : GalLoadMode → ℕ
  | .ordinary => 1
  | .paired => 2

abbrev GalProblemLayer (I : Type) [Fintype I] [DecidableEq I]
    (mode : GalLoadMode) (L B : ℕ) :=
  GalCounterLayer I (GalProblemAddress mode L) (GalProblemBit B)

/-- For each public degree and output setting, the signed amplitude of
the actual paid preparation is the scalar of the two-field recurrence.
This is a contract on preparation words over the complete input class. -/
@[expose] def GalPhysicalLayerCalibration {I : Type} [Fintype I] [DecidableEq I]
    (mode : GalLoadMode) (L r B degree : ℕ) (hr : 0 < r) (seed : Fin (L*mode.materials))
    (layer : Fin degree × Bool → GalProblemLayer I mode L B) : Prop :=
  ∀ table : GalProblemAddress mode L → GalProblemBit B → Bool, GalFittedProblemPromise table →
    ∀ j : Fin degree × Bool,
      (layer j).target table = galFittedLevelScore (L*mode.materials) r B hr seed
        (galProblemMaterial table) (galProblemSource mode L r B hr false table)
        (galProblemSource mode L r B hr true table) j.1.val j.2

@[expose] def galSumRationalPrefix {n : ℕ} (value : Fin n → ℚ) :
    (k : ℕ) → k ≤ n → ℚ
  | 0, _ => 0
  | k+1, h => galSumRationalPrefix value k (Nat.le_of_succ_le h) + value ⟨k,Nat.lt_of_succ_le h⟩

private theorem sumRationalPrefix_cast {n : ℕ} (value : Fin n → ℚ) (k : ℕ) (h : k ≤ n) :
    (galSumRationalPrefix value k h : ℝ) =
      ∑ i : Fin k, (value (i.castLE h) : ℝ) := by
  induction k with
  | zero => simp [galSumRationalPrefix]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [galSumRationalPrefix, Rat.cast_add, ih]
    rfl

/-- The returned pair of rational intervals reads each measured median
in its own setting. The fold uses the public depth as its clock. -/
@[expose] def galMeasuredCenter {I : Type} [Fintype I] [DecidableEq I] {mode : GalLoadMode}
    {L B degree : ℕ} (layer : Fin degree × Bool → GalProblemLayer I mode L B)
    (record : ∀ j, (layer j).Record) (field : Bool) : ℚ :=
  galSumRationalPrefix (fun k => (layer (k,field)).center (record (k,field))) degree le_rfl

theorem gal_measured_center_cast {I : Type} [Fintype I] [DecidableEq I] {mode : GalLoadMode}
    {L B degree : ℕ} (layer : Fin degree × Bool → GalProblemLayer I mode L B)
    (record : ∀ j, (layer j).Record) (field : Bool) :
    (galMeasuredCenter layer record field : ℝ) =
      ∑ k : Fin degree, ((layer (k,field)).center (record (k,field)) : ℝ) := by
  unfold galMeasuredCenter
  rw [sumRationalPrefix_cast]
  rfl

@[expose] def galMeasuredInterval {I : Type} [Fintype I] [DecidableEq I] {mode : GalLoadMode}
    {L B degree : ℕ} (layer : Fin degree × Bool → GalProblemLayer I mode L B)
    (ε : ℚ) (record : ∀ j, (layer j).Record) (field : Bool) : ℚ × ℚ :=
  let c := galMeasuredCenter layer record field
  (c-ε,c+ε)

/-- The two actual Neumann sums are simultaneously approximated on one
event of the layer tape, with explicit numerical and analytic budgets. -/
theorem gal_measured_fitted_intervals {I : Type} [Fintype I] [DecidableEq I]
    (mode : GalLoadMode) (L r B degree : ℕ) (hr : 0 < r) (seed : Fin (L*mode.materials))
    (layer : Fin degree × Bool → GalProblemLayer I mode L B)
    (calibration : GalPhysicalLayerCalibration mode L r B degree hr seed layer) (ε : ℚ)
    (confidence : ∑ j, (layer j).failure ≤ (1 : ℝ)/4)
    (radii : ∀ field : Bool, ∑ k : Fin degree, (layer (k,field)).radius ≤ (ε : ℝ)/4) :
    ∀ (table : GalProblemAddress mode L → GalProblemBit B → Bool), GalFittedProblemPromise table →
      let N := L*mode.materials
      let a := fittedTableCoefficient N r B hr false (galProblemMaterial table)
      let b := fittedTableDirection N r B hr (galProblemMaterial table)
      let g := galProblemSource mode L r B hr false table
      let p := galProblemSource mode L r B hr true table
      let S := fittedComplexWhitening (N*r)
      let h := (1 : ℝ)/(L*mode.coarse)
      let η := ((N*r : ℕ) : ℝ) ^ (-(7/16 : ℝ))
      ∀ (ρ : ℝ), ‖Sᴴ*galFittedLoadColumn g‖ ≤ ρ → ‖Sᴴ*galFittedLoadColumn p‖ ≤ ρ →
      ‖Sᴴ*galFittedLoadColumn (galObservationField (N*r))‖ ≤ 1 →
      (32/15 : ℝ)*((degree : ℝ)+1+17/15)*(ρ*(17/32 : ℝ)^degree) ≤ (ε : ℝ)/8 →
      η ≤ h → 0 < (ε : ℝ) → (2 : ℝ)^25*h^2 ≤ (ε : ℝ) →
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
  intro table promise N a b g p S h η ρ gp pp jp cutoff mesh hε window E _ _ _ C spectral
  have hN : 0 < N := Fin.pos seed
  have hM : 0 < N*r := Nat.mul_pos hN hr
  have hη : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha := gal_raw_base_le_one N r B hr (galProblemMaterial table) promise.1
  have reg := gal_fitted_regularity_of_truncations C hM ha η hη spectral
  obtain ⟨u,z,t,w,weak⟩ := C.weak_exists
  obtain ⟨eu,ez,et,ew,goal,tangent⟩ := gal_fitted_physical_energy N r B hr seed
    (galProblemMaterial table) promise.1 g p C h η hη mesh reg u z t w weak
  let values := galFittedTargets N r B hr seed (galProblemMaterial table) g p
  let exactLevel (k : Fin degree) (f : Bool) :=
    galFittedLevelScore N r B hr seed (galProblemMaterial table) g p k.val f
  have htail := gal_fitted_scalar_tail N r B hr seed (galProblemMaterial table) promise.1
    g p ρ degree gp pp jp
  have bias (f : Bool) :
      |C.observation (if f then t else u) - (if f then values.2 else values.1)| ≤ (ε : ℝ)/8 := by
    obtain ⟨gp, tp⟩ := enriched_strict_budget h (ε : ℝ) hε window
    cases f
    · exact goal.trans gp.le
    · exact tangent.trans tp.le
  refine ⟨u,z,t,w,weak,⟨eu,ez,et,ew⟩,?_⟩
  have prob := gal_layered_good_mass layer table
  refine (show (3 : ℝ)/4 ≤ 1-∑ j, (layer j).failure by linarith).trans
    (prob.trans (SignedMean.mass_mono (p := galLayeredLaw layer table) ?_))
  intro record good f
  let decoded := (galMeasuredCenter layer record f : ℝ)
  let physical := C.observation (if f then t else u)
  let fitted := if f then values.2 else values.1
  let finite := ∑ k : Fin degree, exactLevel k f
  have measured : |decoded - finite| ≤ (ε : ℝ)/4 := by
    change |(galMeasuredCenter layer record f : ℝ) - ∑ k : Fin degree, exactLevel k f| ≤ _
    rw [gal_measured_center_cast, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (radii f))
    intro k _
    have eq : exactLevel k f = (layer (k,f)).target table :=
      (calibration table promise (k,f)).symm
    rw [eq]
    exact good (k,f)
  have truncation : |fitted - finite| ≤ (ε : ℝ)/8 := (htail f).trans cutoff
  have difference : |physical - decoded| ≤ (ε : ℝ) := calc
    _ ≤ |physical-fitted| + |fitted-finite| + |finite-decoded| :=
      (abs_sub_le physical finite decoded).trans (add_le_add_left (abs_sub_le physical fitted finite) _)
    _ ≤ (ε : ℝ) := by
      rw [abs_sub_comm finite decoded]
      linarith only [bias f, truncation, measured, hε]
  change (((galMeasuredCenter layer record f - ε : ℚ) : ℝ) ≤ physical) ∧
    (physical ≤ ((galMeasuredCenter layer record f + ε : ℚ) : ℝ))
  push_cast
  exact ⟨by linarith [(abs_le.mp difference).1], by linarith [(abs_le.mp difference).2]⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
