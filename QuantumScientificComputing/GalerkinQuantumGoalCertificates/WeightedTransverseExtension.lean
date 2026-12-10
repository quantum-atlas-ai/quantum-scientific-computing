module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.WeightedTransverseJump
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded extension of the weighted physical half jump


The matrix is first computed on finite cosine combinations, then
extended to the weighted square-summable positive spectrum.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Interval
open Filter Finset MeasureTheory

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The cosine frequencies that arise from differentiating positive
Dirichlet sine modes. -/
abbrev GalPositiveMode := {k : ℕ // 0 < k}

/-- The actual dyadic band of a positive mode. -/
@[expose] def galModeBand (i : GalPositiveMode) : ℕ := Nat.log 2 i.val

/-- A positive frequency lies in exactly the band indexed by its binary logarithm. -/
theorem gal_mode_mem_band_iff (i : GalPositiveMode) (l : ℕ) :
    i.val ∈ galCosBand l ↔ galModeBand i = l := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h
    exact Nat.log_eq_of_pow_le_of_lt_pow lo hi
  · rintro rfl
    exact Finset.mem_Ico.mpr ⟨
      (Nat.le_log_iff_pow_le (by decide) i.property.ne').mp le_rfl,
      (Nat.log_lt_iff_lt_pow (by decide) i.property.ne').mp (Nat.lt_succ_self _)⟩

/-- The physical matrix element in coordinates with weighted norm. -/
@[expose] noncomputable def galWeightedJumpEntry (i j : GalPositiveMode) : ℝ :=
  galBandRatio^(galModeBand j) * galHalfJump i.val j.val / galBandRatio^(galModeBand i)

private abbrev modeVals (S : Finset GalPositiveMode) : Finset ℕ :=
  S.map (Function.Embedding.subtype (fun k : ℕ => 0 < k))

private abbrev activeBands (S : Finset GalPositiveMode) : Finset ℕ := S.image galModeBand

private theorem mode_weight_pos (l : ℕ) : 0 < galBandRatio^l := by unfold galBandRatio; positivity

private theorem sum_masked_comm (A B : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ A, if i ∈ B then f i else 0) = ∑ i ∈ B, if i ∈ A then f i else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext j
  simp [and_comm]

private theorem sum_masked_bands (S : Finset GalPositiveMode) (f : ℕ → ℝ) :
    (∑ l ∈ activeBands S, ∑ k ∈ galCosBand l, if k ∈ modeVals S then f k else 0) =
      ∑ k ∈ modeVals S, f k := by
  simp_rw [sum_masked_comm (B := modeVals S)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
  have hband : galModeBand i ∈ activeBands S := Finset.mem_image_of_mem _ hi
  rw [Finset.sum_eq_single (galModeBand i)]
  · simp only [gal_mode_mem_band_iff,ite_true,Function.Embedding.subtype_apply]
  · intro l _ hl
    simpa only [Function.Embedding.subtype_apply,gal_mode_mem_band_iff] using
      (ite_eq_right (Ne.symm hl) : (if galModeBand i = l then f i.val else 0) = 0)
  · exact fun h => (h hband).elim

set_option maxHeartbeats 1200000 in
/-- Arbitrary finite projections of the exact weighted cosine matrix are
bounded by 384 in Euclidean energy, including projections within bands. -/
theorem gal_weighted_jump_finite_projection (S T : Finset GalPositiveMode)
    (x : GalPositiveMode → ℝ) :
    (∑ j ∈ T, (∑ i ∈ S, galWeightedJumpEntry i j * x i)^2) ≤
      (384 : ℝ)^2 * ∑ i ∈ S, (x i)^2 := by
  let lift (k : ℕ) : ℝ := if h : 0 < k then x ⟨k,h⟩ / galBandRatio^(Nat.log 2 k) else 0
  let input (k : ℕ) : ℝ := if k ∈ modeVals S then lift k else 0
  let output (j : ℕ) : ℝ :=
    galBandRatio^(Nat.log 2 j) * ∑ l ∈ activeBands S, ∑ k ∈ galCosBand l, galHalfJump k j * input k
  have entry (j : GalPositiveMode) :
      output j.val = ∑ i ∈ S, galWeightedJumpEntry i j * x i := by
    have h (k : ℕ) : galHalfJump k j.val * input k =
        if k ∈ modeVals S then galHalfJump k j.val * lift k else 0 := by
      by_cases hm : k ∈ modeVals S
      · simp only [input,ite_eq_left hm]
      · simp only [input,ite_eq_right hm,mul_zero]
    simp only [output,h]
    rw [sum_masked_bands, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.Embedding.subtype_apply, lift, dite_eq_left i.property, galWeightedJumpEntry,
      galModeBand]
    ring
  have rhs :
      (∑ l ∈ activeBands S, (galBandRatio^l)^2 * ∑ k ∈ galCosBand l, (input k)^2) =
      ∑ i ∈ S, (x i)^2 := by
    simp only [Finset.mul_sum]
    have h (l k : ℕ) (hk : k ∈ galCosBand l) :
        (galBandRatio^l)^2 * (input k)^2 =
          if k ∈ modeVals S then (galBandRatio^(Nat.log 2 k) * lift k)^2 else 0 := by
      have hp : 0 < k := (by positivity : 0 < (2 : ℕ)^l).trans_le (Finset.mem_Ico.mp hk).1
      have e : Nat.log 2 k = l := (gal_mode_mem_band_iff ⟨k,hp⟩ l).mp hk
      by_cases hm : k ∈ modeVals S
      · simp only [e, input, ite_eq_left hm, mul_pow]
      · simp only [input,ite_eq_right hm,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
    calc
      _ = ∑ l ∈ activeBands S, ∑ k ∈ galCosBand l,
          if k ∈ modeVals S then (galBandRatio^(Nat.log 2 k) * lift k)^2 else 0 :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl (h l)
      _ = _ := by
        rw [sum_masked_bands,Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Function.Embedding.subtype_apply,lift,dite_eq_left i.property]
        rw [mul_div_cancel₀ _ (mode_weight_pos _).ne']
  have lhs :
      (∑ j ∈ T, (∑ i ∈ S, galWeightedJumpEntry i j * x i)^2) ≤
      ∑ r ∈ activeBands T, ∑ j ∈ galCosBand r, (galBandRatio^r *
        (∑ l ∈ activeBands S, ∑ k ∈ galCosBand l, galHalfJump k j * input k))^2 := by
    simp_rw [← entry]
    have mapped : (∑ j ∈ modeVals T, (output j)^2) = ∑ j ∈ T, (output j.val)^2 := Finset.sum_map ..
    rw [← mapped, ← sum_masked_bands]
    apply Finset.sum_le_sum
    intro r _
    apply Finset.sum_le_sum
    intro j hj
    have hp : 0 < j := (by positivity : 0 < (2 : ℕ)^r).trans_le (Finset.mem_Ico.mp hj).1
    have band : Nat.log 2 j = r := (gal_mode_mem_band_iff ⟨j,hp⟩ r).mp hj
    rw [← band]
    change (if j ∈ modeVals T then (output j)^2 else 0) ≤ (output j)^2
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  exact lhs.trans (by rw [← rhs]; exact gal_half_jump_weighted_energy _ _ input)

/-- The Hilbert space of weighted transverse coefficients. -/
abbrev GalWeightedSpectrum := lp (fun _ : GalPositiveMode => ℝ) 2

private theorem weighted_exponent : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num

private theorem weighted_exponent_pos : 0 < (2 : ENNReal).toReal := by norm_num

private noncomputable def finiteSpectrum : (GalPositiveMode →₀ ℝ) →ₗ[ℝ] GalWeightedSpectrum :=
  Finsupp.lsum ℝ (fun i => lp.singleContinuousLinearMap ℝ (fun _ : GalPositiveMode => ℝ) 2 i)

private theorem finiteSpectrum_apply (x : GalPositiveMode →₀ ℝ) (i : GalPositiveMode) :
    finiteSpectrum x i = x i := by
  simp only [finiteSpectrum, Finsupp.lsum_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
  by_cases h : i ∈ x.support
  · simp [h]
  · simp [h,Finsupp.notMem_support_iff.mp h]

private theorem finiteSpectrum_dense : DenseRange finiteSpectrum := by
  intro x
  have h := lp.hasSum_single (p := (2 : ENNReal)) (by norm_num) x
  apply mem_closure_of_tendsto h
  apply Filter.Eventually.of_forall
  intro S
  refine ⟨∑ i ∈ S, Finsupp.single i (x i), ?_⟩
  ext j
  simp only [map_sum,lp.coeFn_sum,Finset.sum_apply,finiteSpectrum_apply,
    Finsupp.single_apply,lp.single_apply,Pi.single_apply,eq_comm]

private noncomputable def weightedFiniteJump (x : GalPositiveMode →₀ ℝ) : GalWeightedSpectrum :=
  ⟨fun j => ∑ i ∈ x.support, galWeightedJumpEntry i j * x i,
    memℓp_gen' (C := (384 : ℝ)^2 * ∑ i ∈ x.support, (x i)^2)
      (fun T => by simpa only [weighted_exponent, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using
        gal_weighted_jump_finite_projection x.support T x)⟩

private theorem weightedFiniteJump_at (x : GalPositiveMode →₀ ℝ) (j : GalPositiveMode)
    (S : Finset GalPositiveMode) (hS : x.support ⊆ S) :
    weightedFiniteJump x j = ∑ i ∈ S, galWeightedJumpEntry i j * x i := by
  change (∑ i ∈ x.support, galWeightedJumpEntry i j * x i) = _
  exact Finset.sum_subset hS fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,mul_zero]

private noncomputable def weightedFiniteJumpLinear :
    (GalPositiveMode →₀ ℝ) →ₗ[ℝ] GalWeightedSpectrum where
  toFun := weightedFiniteJump
  map_add' x y := by
    ext j
    let S := x.support ∪ y.support
    rw [lp.coeFn_add,Pi.add_apply, weightedFiniteJump_at (x+y) j S Finsupp.support_add,
      weightedFiniteJump_at x j S Finset.subset_union_left,
      weightedFiniteJump_at y j S Finset.subset_union_right,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Finsupp.add_apply,mul_add]
  map_smul' c x := by
    ext j
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      weightedFiniteJump_at (c • x) j x.support Finsupp.support_smul,
      weightedFiniteJump_at x j x.support le_rfl,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Finsupp.smul_apply,smul_eq_mul]; ring

private theorem weightedFiniteJump_norm (x : GalPositiveMode →₀ ℝ) :
    ‖weightedFiniteJumpLinear x‖ ≤ 384 * ‖finiteSpectrum x‖ := by
  apply lp.norm_le_of_forall_sum_le weighted_exponent_pos (by positivity)
  intro S
  have bound := gal_weighted_jump_finite_projection x.support S x
  have hs := lp.sum_rpow_le_norm_rpow weighted_exponent_pos (finiteSpectrum x) x.support
  simp only [weighted_exponent, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, finiteSpectrum_apply] at hs
  simp only [weighted_exponent, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, mul_pow]
  exact bound.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- The continuous operator on the full weighted transverse spectrum,
obtained by extending the actual physical cosine matrix. -/
noncomputable def galWeightedJump : GalWeightedSpectrum →L[ℝ] GalWeightedSpectrum :=
  weightedFiniteJumpLinear.extendOfNorm finiteSpectrum

/-- The infinite operator obeys the uniform weighted bound. -/
theorem gal_weighted_jump_bound (x : GalWeightedSpectrum) :
    ‖galWeightedJump x‖ ≤ 384 * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le finiteSpectrum_dense 384 weightedFiniteJump_norm x

/-- On every basis mode the extended operator still has the physical
cosine integral as its entry, with the stated weight ratio. -/
theorem gal_weighted_jump_basis (i j : GalPositiveMode) :
    galWeightedJump (lp.single 2 i 1) j = galWeightedJumpEntry i j := by
  have e : finiteSpectrum (Finsupp.single i (1 : ℝ)) = lp.single 2 i 1 := by
    ext k
    simp only [finiteSpectrum_apply,Finsupp.single_apply,lp.single_apply,Pi.single_apply,eq_comm]
  rw [← e,galWeightedJump,LinearMap.extendOfNorm_eq finiteSpectrum_dense
    ⟨384,weightedFiniteJump_norm⟩]
  change weightedFiniteJump (Finsupp.single i 1) j = _
  rw [weightedFiniteJump_at _ _ {i} Finsupp.support_single_subset,Finset.sum_singleton,Finsupp.single_eq_same,mul_one]

private theorem gal_mode_weight_ge (m : ℕ) (i : GalPositiveMode) (hi : m ≤ i.val) :
    ((m : ℝ)/2)^(7/16 : ℝ) ≤ galBandRatio^(galModeBand i) := by
  let l := galModeBand i
  have band : i.val ∈ galCosBand l := (gal_mode_mem_band_iff i l).mpr rfl
  have bound : ((m : ℝ)/2) ≤ (2 : ℝ)^l := by
    have lt : (m : ℝ) < (2 : ℝ)^(l+1) := by
      exact_mod_cast hi.trans_lt (Finset.mem_Ico.mp band).2
    rw [pow_succ] at lt
    linarith
  calc
    _ ≤ ((2 : ℝ)^l)^(7/16 : ℝ) := Real.rpow_le_rpow (by positivity) bound (by norm_num)
    _ = ((2 : ℝ)^(7/16 : ℝ))^l := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) gal_band_ratio_dominates _

private theorem gal_unweighted_tail_point (m : ℕ) (hm : 0 < m)
    (x : GalWeightedSpectrum) (i : GalPositiveMode) :
    ‖(if m ≤ i.val then x i / galBandRatio^(galModeBand i) else (0 : ℝ))‖ ≤
      (((m : ℝ)/2)^(7/16 : ℝ))⁻¹ * ‖x i‖ := by
  have p : (0 : ℝ) < ((m : ℝ)/2)^(7/16 : ℝ) := by positivity
  by_cases h : m ≤ i.val
  · rw [ite_eq_left h, norm_div, Real.norm_eq_abs (galBandRatio^_),
      abs_of_pos (mode_weight_pos _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ p (gal_mode_weight_ge m i h)) (norm_nonneg _)
  · rw [ite_eq_right h,norm_zero]
    exact mul_nonneg (inv_nonneg.mpr p.le) (norm_nonneg _)

/-- Remove the weights and discard every mode below the modal cutoff. -/
noncomputable def galUnweightedTail (m : ℕ) (hm : 0 < m) (x : GalWeightedSpectrum) :
    GalWeightedSpectrum :=
  ⟨fun i => if m ≤ i.val then x i / galBandRatio^(galModeBand i) else 0,
    (lp.memℓp x).norm.const_smul ((((m : ℝ)/2)^(7/16 : ℝ))⁻¹) |>.mono
      (gal_unweighted_tail_point m hm x)⟩

/-- The transverse energy beyond any positive cutoff has the required
Sobolev decay in the ordinary, unweighted spectrum. -/
theorem gal_weighted_spectrum_tail (m : ℕ) (hm : 0 < m) (x : GalWeightedSpectrum) :
    ‖galUnweightedTail m hm x‖ ≤ (((m : ℝ)/2)^(7/16 : ℝ))⁻¹ * ‖x‖ := by
  let c := (((m : ℝ)/2)^(7/16 : ℝ))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have h : ‖galUnweightedTail m hm x‖ ≤ ‖c • x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro i
    rw [lp.coeFn_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs c,abs_of_nonneg hc]
    exact gal_unweighted_tail_point m hm x i
  exact h.trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc])

/-- The relative transverse perturbation on one material slice. Its
Fourier action uses the actual half-jump matrix. -/
noncomputable def galWeightedSlice (constant jump : ℝ) :
    GalWeightedSpectrum →L[ℝ] GalWeightedSpectrum :=
  (constant/2) • ContinuousLinearMap.id ℝ GalWeightedSpectrum +
    (((2 : ℝ)^26)⁻¹ * jump/2) • galWeightedJump

/-- The physical jump amplitude and coefficient ranges imply a strict
weighted contraction on each slice, for base and directional data. -/
theorem gal_weighted_slice_contraction (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (x : GalWeightedSpectrum) : ‖galWeightedSlice a b x‖ ≤ (3/4 : ℝ) * ‖x‖ := by
  have ha' : ‖a/2‖ ≤ (1/2 : ℝ) := by
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  let c : ℝ := ((2 : ℝ)^26)⁻¹ / 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hb' : ‖((2 : ℝ)^26)⁻¹ * b/2‖ ≤ c := by
    rw [show ((2 : ℝ)^26)⁻¹ * b/2 = c*b by dsimp [c]; ring,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (mul_one _)
  calc
    _ ≤ ‖a/2‖*‖x‖ + ‖((2 : ℝ)^26)⁻¹ * b/2‖ * ‖galWeightedJump x‖ := by
      simpa only [galWeightedSlice,add_apply,smul_apply,
        ContinuousLinearMap.id_apply,norm_smul] using
        norm_add_le ((a/2) • x) ((((2 : ℝ)^26)⁻¹ * b/2) • galWeightedJump x)
    _ ≤ (1/2 : ℝ)*‖x‖ + c*(384*‖x‖) := add_le_add
      (mul_le_mul_of_nonneg_right ha' (norm_nonneg _))
      (mul_le_mul hb' (gal_weighted_jump_bound x) (norm_nonneg _) hc)
    _ ≤ _ := by
      have h : (1/2 : ℝ) + c*384 ≤ 3/4 := by norm_num [c]
      nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg x)]

/-- The actual normalized sine mode for a positive Dirichlet frequency. -/
@[expose] noncomputable def galDirichletSine (i : GalPositiveMode) (y : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((i.val : ℝ)*Real.pi*y)

/-- Both endpoints of the sine mode have zero trace. -/
theorem gal_dirichlet_sine_trace (i : GalPositiveMode) :
    galDirichletSine i 0 = 0 ∧ galDirichletSine i 1 = 0 := by
  simp [galDirichletSine,Real.sin_nat_mul_pi]

/-- Differentiating the physical sine mode gives its cosine mode
with the actual transverse frequency. -/
theorem gal_dirichlet_sine_deriv (i : GalPositiveMode) (y : ℝ) :
    HasDerivAt (galDirichletSine i) ((i.val : ℝ)*Real.pi*galCosMode i.val y) y := by
  have ha := (((hasDerivAt_id y).const_mul ((i.val : ℝ)*Real.pi)).sin).const_mul (Real.sqrt 2)
  convert ha using 1
  · funext x
    rfl
  · simp only [galCosMode,id_eq]
    ring

/-- The physical transverse form on two Dirichlet modes has the same
half-jump entries used by the bounded spectral operator. -/
theorem gal_transverse_mode_energy (i j : GalPositiveMode) (a b : ℝ) :
    let product := fun y => deriv (galDirichletSine i) y * deriv (galDirichletSine j) y
    a/Real.pi^2 * (∫ y in (0 : ℝ)..1, product y) +
      ((2 : ℝ)^26)⁻¹ * b/Real.pi^2 * (∫ y in (0 : ℝ)..1/2, product y) =
      (i.val : ℝ)*(j.val : ℝ)*((if i = j then a else 0) + ((2 : ℝ)^26)⁻¹*b*galHalfJump i.val j.val) := by
  dsimp only
  have fact (y : ℝ) :
      deriv (galDirichletSine i) y * deriv (galDirichletSine j) y =
        (((i.val : ℝ)*Real.pi)*((j.val : ℝ)*Real.pi))*(galCosMode i.val y*galCosMode j.val y) := by
    rw [(gal_dirichlet_sine_deriv i y).deriv,(gal_dirichlet_sine_deriv j y).deriv]
    ring
  have full : (∫ y in (0 : ℝ)..1, galCosMode i.val y * galCosMode j.val y) =
      if i = j then 1 else 0 := by
    by_cases equal : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact gal_cos_normalized _ i.property
    · rw [ite_eq_right equal]
      exact gal_cos_orthogonal _ _ (fun e => equal (Subtype.ext e)) (by have := i.property; omega)
  simp_rw [fact,intervalIntegral.integral_const_mul,full]
  rw [← galHalfJump]
  split_ifs <;> field_simp [Real.pi_ne_zero]
  simp only [mul_zero]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
