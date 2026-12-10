module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinFourier
public import Qatlib.Concepts.MonteCarloMean.LayeredMean.NativeComposedMean
public import Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedCenteredQuantumMean
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinRationalMedian

/-!
# Paid layered tape with two rational returns


A layer repeats a definite word and decodes the labels of its own
measured counters. The same tape supplies the signed median and the
query and operation accounts. The joint law keeps independent records
for both settings and every included Neumann degree.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.LayeredMean
open Qatlib.Concepts.ProbabilityCore.Concentration.FiniteDecisionTree
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {I A D : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

local instance routedDecidableEq : DecidableEq (RoutedWordSpace I A D) := by
  letI : DecidableEq (D → Bool) := Fintype.decidablePiFintype
  infer_instance

/-- Public parameters and an actual preparation word of one experiment.
The scale is the coefficient of the signed amplitude. -/
structure GalCounterLayer (I A D : Type) [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq A] [Fintype D] [DecidableEq D] where
  grid : ℕ
  grid_ge : 2 ≤ grid
  bits : ℕ
  repetitions : ℕ
  scale : ℚ
  scale_pos : 0 < scale
  body : List (AdjointStep (RoutedWordSpace I A D))
  seed : RoutedWordSpace I A D
  marked : Finset (RoutedWordSpace I A D)
  legal : WellFormedAdjointCircuit body

namespace GalCounterLayer

/-- Every shot retains the actual counter and its post-execution work registers. -/
abbrev Shot (L : GalCounterLayer I A D) := GalRawCounter L.grid I A D
abbrev Record (L : GalCounterLayer I A D) := Fin (2*L.repetitions+1) → L.Shot

instance recordFintype (L : GalCounterLayer I A D) : Fintype L.Record :=
  inferInstanceAs (Fintype (Fin (2*L.repetitions+1) → GalRawCounter L.grid I A D))

@[expose] noncomputable def code (L : GalCounterLayer I A D) : List (AdjointStep L.Shot) :=
  galRefinedCounterWord L.grid L.bits L.body L.seed L.marked

@[expose] noncomputable def state (L : GalCounterLayer I A D) (table : A → D → Bool) :
    QState L.Shot :=
  Matrix.mulVec (evaluate (permMatrix (galRawCounterToggle table)) L.code)
    (TokenPreservingAmplitudeEstimation.input L.grid (by have := L.grid_ge; omega) L.seed)

/-- The measured state is unchanged by the word-level Fourier refinement. -/
theorem state_eq_raw (L : GalCounterLayer I A D) (table : A → D → Bool) :
    L.state table =
      galRawCounterState L.grid (by have := L.grid_ge; omega) L.body L.seed L.marked table := by
  unfold state code galRawCounterState
  rw [gal_refined_counter_eval]

theorem state_normalized (L : GalCounterLayer I A D) (table : A → D → Bool) :
    Normalized (L.state table) := by
  rw [state_eq_raw]
  exact (gal_raw_counter_success L.grid L.grid_ge L.body L.seed L.marked table L.legal).1

@[expose] noncomputable def shotLaw (L : GalCounterLayer I A D) (table : A → D → Bool) :
    FinDist L.Shot where
  prob := BornProb (L.state table)
  nonneg := fun _ => by exact sq_nonneg _
  sum_one := measureProb_univ (L.state_normalized table)

@[expose] noncomputable def recordLaw (L : GalCounterLayer I A D) (table : A → D → Bool) :
    FinDist L.Record where
  prob := (L.shotLaw table).probOf
  nonneg := fun w => Finset.prod_nonneg fun j _ => (L.shotLaw table).nonneg (w j)
  sum_one := (independentSampleLaw (fun _ => L.shotLaw table)).sum_one

@[expose] def sample (L : GalCounterLayer I A D) (x : L.Shot) : ℚ :=
  nativeAEDecode L.grid L.bits x.1

@[expose] def center (L : GalCounterLayer I A D) (x : L.Record) : ℚ :=
  L.scale * (2*(galRecordedMedian L.repetitions (List.ofFn (fun j => L.sample (x j)))).1-1)

@[expose] noncomputable def target (L : GalCounterLayer I A D) (table : A → D → Bool) : ℝ :=
  (L.scale : ℝ)*(2*galRawTarget L.body L.seed L.marked table-1)

@[expose] noncomputable def radius (L : GalCounterLayer I A D) : ℝ :=
  2*(L.scale : ℝ)*(galCounterRadius L.grid + ((2 : ℝ)⁻¹)^L.bits)

@[expose] noncomputable def failure (L : GalCounterLayer I A D) : ℝ :=
  (8/9 : ℝ)^L.repetitions

@[expose] noncomputable def tapes (L : GalCounterLayer I A D) :
    List (List (AdjointStep L.Shot)) :=
  List.replicate (2*L.repetitions+1) L.code

/-- Both costs are folds over the actual repeated words. -/
theorem resources (L : GalCounterLayer I A D) :
    let repetitions := 2*L.repetitions+1
    (L.tapes.map adjointQueryCount).sum =
      repetitions*((2*L.grid-1)*adjointQueryCount L.body) ∧
    (L.tapes.map adjointGateCount).sum =
      repetitions*((2*L.grid-1)*adjointGateCount L.body+4*(L.grid-1)+
        galCounterFourierCost L.grid L.bits) := by
  have positive : 0 < L.grid := by have := L.grid_ge; omega
  obtain ⟨q,g⟩ := gal_refined_counter_resources L.grid L.bits positive L.body L.seed L.marked L.legal
  simp only [tapes, List.map_replicate, List.sum_replicate, nsmul_eq_mul, code, q, g,
    Nat.cast_id, and_self]

set_option maxHeartbeats 1500000 in
theorem tail (L : GalCounterLayer I A D) (table : A → D → Bool) :
    SignedMean.mass (L.recordLaw table) (fun x => L.radius < |(L.center x : ℝ) - L.target table|) ≤
      L.failure := by
  let P := galRawTarget L.body L.seed L.marked table
  let R := galCounterRadius L.grid + ((2 : ℝ)⁻¹)^L.bits
  have hR : 0 ≤ R := by unfold R galCounterRadius; positivity
  let law := L.shotLaw table
  have ideal := gal_raw_counter_success L.grid L.grid_ge L.body L.seed L.marked table L.legal
  have event : (4 : ℝ)/5 ≤ SignedMean.mass law (fun x => |aeEstimate L.grid x.1-P| ≤ galCounterRadius L.grid) := by
    change (4 : ℝ)/5 ≤ MeasureProb (L.state table) _
    rw [state_eq_raw]
    exact ideal.2
  have hgood : (4 : ℝ)/5 ≤ SignedMean.mass law (fun x => |(L.sample x : ℝ)-P| ≤ R) := by
    refine event.trans (SignedMean.mass_mono (p := law)
      (E := fun x => |aeEstimate L.grid x.1-P| ≤ galCounterRadius L.grid) ?_)
    intro x hx
    have hround := (native_ae_computed_scalar_precision L.grid L.bits x.1).2.2
    calc
      _ ≤ |(L.sample x : ℝ)-aeEstimate L.grid x.1| + |aeEstimate L.grid x.1-P| :=
        abs_sub_le _ _ _
      _ ≤ R := by
        rw [show R = ((2 : ℝ)⁻¹)^L.bits + galCounterRadius L.grid by exact add_comm _ _]
        exact add_le_add hround hx
  have hbad := SignedMean.mass_complement law (fun x => |(L.sample x : ℝ)-P| ≤ R)
  simp only [not_le] at hbad
  have hmedian := SignedMean.sorted_median_failure law (fun x => (L.sample x : ℝ))
    L.repetitions P R hR (by linarith)
  change SignedMean.mass (L.recordLaw table) (fun x =>
    R < |sortedBlockMedian L.repetitions (fun j => (L.sample (x j) : ℝ))-P|) ≤ L.failure at hmedian
  refine (SignedMean.mass_mono (p := L.recordLaw table) ?_).trans hmedian
  intro x hx
  unfold center target radius at hx
  rw [gal_recorded_median_correct L.repetitions (fun j => L.sample (x j)),
    Rat.cast_mul, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one,
    nativeRationalMedian_cast] at hx
  rw [show (L.scale : ℝ)*(2*sortedBlockMedian L.repetitions (fun j => (L.sample (x j) : ℝ))-1) -
      (L.scale : ℝ)*(2*P-1) =
      2*(L.scale : ℝ)*(sortedBlockMedian L.repetitions (fun j => (L.sample (x j) : ℝ))-P) by ring,
    abs_mul, abs_of_nonneg (by exact mul_nonneg (by norm_num) (by exact_mod_cast L.scale_pos.le))] at hx
  exact lt_of_mul_lt_mul_left hx (by exact mul_nonneg (by norm_num) (by exact_mod_cast L.scale_pos.le))

end GalCounterLayer

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Product of the measured layer transcripts. Each coordinate keeps the
record type of its own counter grid and repetition count. -/
@[expose] noncomputable def galLayeredLaw (layer : K → GalCounterLayer I A D)
    (table : A → D → Bool) : FinDist (∀ j, (layer j).Record) where
  prob x := ∏ j, ((layer j).recordLaw table).prob (x j)
  nonneg x := Finset.prod_nonneg fun j _ => ((layer j).recordLaw table).nonneg (x j)
  sum_one := by
    rw [← Fintype.prod_sum]
    simp only [FinDist.sum_one, Finset.prod_const_one]

private theorem gal_tape_marginal (layer : K → GalCounterLayer I A D) (table : A → D → Bool)
    (j : K) (event : (layer j).Record → Prop) :
    SignedMean.mass (galLayeredLaw layer table) (fun x => event (x j)) =
      SignedMean.mass ((layer j).recordLaw table) event := by
  classical
  let f (k : K) (x : (layer k).Record) : ℝ :=
    ((layer k).recordLaw table).prob x *
      (if e : k = j then if event (e ▸ x) then 1 else 0 else 1)
  have he (x : ∀ j, (layer j).Record) :
      (∏ k, f k (x k)) = if event (x j) then (galLayeredLaw layer table).prob x else 0 := by
    have hprod : (∏ k : K, if e : k = j then if event (e ▸ x k) then (1 : ℝ) else 0 else 1)
        = if event (x j) then 1 else 0 := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    unfold f
    rw [Finset.prod_mul_distrib, hprod]
    by_cases h : event (x j) <;> simp [galLayeredLaw, h]
  have coord (k : K) : (∑ x, f k x) =
      if k = j then SignedMean.mass ((layer j).recordLaw table) event else 1 := by
    by_cases h : k = j
    · subst k
      simp [f, mul_ite, SignedMean.mass, Finset.sum_filter]
    · simp [f,h,FinDist.sum_one]
  unfold SignedMean.mass
  rw [Finset.sum_filter]
  simp_rw [← he]
  rw [← Fintype.prod_sum, Finset.prod_congr rfl (fun k _ => coord k)]
  rw [Finset.prod_eq_single j]
  · simp [SignedMean.mass]
  · intro b _ hb
    simp [hb]
  · simp

/-- A single event in the joint tape enforces every layer's error
simultaneously. Failure is summable with degree-dependent repetitions. -/
theorem gal_layered_good_mass (layer : K → GalCounterLayer I A D) (table : A → D → Bool) :
    1 - ∑ j, (layer j).failure ≤ SignedMean.mass (galLayeredLaw layer table) (fun x =>
      ∀ j, |((layer j).center (x j) : ℝ) - (layer j).target table| ≤ (layer j).radius) := by
  classical
  let law := galLayeredLaw layer table
  let bad := fun (j : K) (x : ∀ j, (layer j).Record) =>
    (layer j).radius < |((layer j).center (x j) : ℝ) - (layer j).target table|
  have hu : SignedMean.mass law (fun x => ∃ j, bad j x) ≤
      ∑ j, SignedMean.mass law (bad j) := by
    classical
    unfold SignedMean.mass
    exact @fintype_union_bound_mass K _ _ _ law.prob law.nonneg bad
      (fun j => Classical.decPred (bad j)) (Classical.decPred (fun x => ∃ j, bad j x))
  have hm : SignedMean.mass law (fun x => ∃ j, bad j x) ≤ ∑ j, (layer j).failure := by
    refine hu.trans (Finset.sum_le_sum fun j _ => ?_)
    have marginal := gal_tape_marginal layer table j
      (fun x => (layer j).radius < |((layer j).center x : ℝ) - (layer j).target table|)
    rw [show SignedMean.mass law (bad j) = _ from marginal]
    exact (layer j).tail table
  have hc := SignedMean.mass_complement law (fun x => ∃ j, bad j x)
  simp only [bad, not_exists, not_lt] at hc
  linarith only [hm, hc]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
