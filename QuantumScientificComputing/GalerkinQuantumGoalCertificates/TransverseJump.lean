module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedL2Interpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier coupling from the actual transverse jump


Positive cosine modes are the transverse derivatives of the Dirichlet sine
modes. Multiplication by the indicator of the lower half is represented by
integrals over that actual half interval.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped Interval BigOperators
namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Normalized positive-frequency cosine mode on the physical interval. -/
@[expose] noncomputable def galCosMode (k : ℕ) (y : ℝ) : ℝ :=
  Real.sqrt 2 * Real.cos ((k : ℝ)*Real.pi*y)

/-- The matrix of the original lower-half transverse multiplier. -/
@[expose] noncomputable def galHalfJump (k l : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..(1/2), galCosMode k y * galCosMode l y

private theorem cosineFrequencyIntegral (f t : ℝ) (hf : f ≠ 0) :
    (∫ y in (0 : ℝ)..t, Real.cos (f*y)) = Real.sin (f*t)/f := by
  have hd (y : ℝ) : HasDerivAt (fun y => Real.sin (f*y)/f) (Real.cos (f*y)) y := by
    have h := (((hasDerivAt_id y).const_mul f).sin).div_const f
    have e : Real.cos (f*y)* (f*1) / f = Real.cos (f*y) := by field_simp
    simpa only [id_eq, e] using h
  have hc : Continuous (fun y : ℝ => Real.cos (f*y)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (hc.intervalIntegrable 0 t)
  simpa only [mul_zero, Real.sin_zero, zero_div, sub_zero] using result

/-- The two-frequency primitive is exact on every interval starting at
zero, including the jump endpoint and the full Dirichlet interval. -/
theorem gal_cos_product_integral (k l : ℕ) (hne : k ≠ l) (hn : 0 < k+l) (t : ℝ) :
    (∫ y in (0 : ℝ)..t, galCosMode k y * galCosMode l y) =
      Real.sin (((k : ℝ)-(l : ℝ))*Real.pi*t) / (((k : ℝ)-(l : ℝ))*Real.pi) +
      Real.sin (((k : ℝ)+(l : ℝ))*Real.pi*t) / (((k : ℝ)+(l : ℝ))*Real.pi) := by
  have identity (y : ℝ) : galCosMode k y * galCosMode l y =
      Real.cos (((k : ℝ)-(l : ℝ))*Real.pi*y) + Real.cos (((k : ℝ)+(l : ℝ))*Real.pi*y) := by
    rw [show ((k : ℝ)-(l : ℝ))*Real.pi*y = (k : ℝ)*Real.pi*y-(l : ℝ)*Real.pi*y by ring,
      show ((k : ℝ)+(l : ℝ))*Real.pi*y = (k : ℝ)*Real.pi*y+(l : ℝ)*Real.pi*y by ring,
      Real.cos_sub, Real.cos_add]
    unfold galCosMode
    have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) *
          (Real.cos ((k : ℝ)*Real.pi*y) * Real.cos ((l : ℝ)*Real.pi*y)) := by ring
      _ = _ := by rw [sq]; ring
  have cont (m : ℝ) : Continuous (fun y => Real.cos (m*y)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h₀ : ((k : ℝ)-(l : ℝ))*Real.pi ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
    Real.pi_ne_zero
  have positive : (0 : ℝ) < (k : ℝ)+(l : ℝ) := by exact_mod_cast hn
  have h₁ : ((k : ℝ)+(l : ℝ))*Real.pi ≠ 0 := mul_ne_zero positive.ne' Real.pi_ne_zero
  simp_rw [identity]
  rw [intervalIntegral.integral_add ((cont _).intervalIntegrable 0 t) ((cont _).intervalIntegrable 0 t),
    cosineFrequencyIntegral _ _ h₀,cosineFrequencyIntegral _ _ h₁]

/-- Distinct positive modes have zero coupling over the full interval. -/
theorem gal_cos_orthogonal (k l : ℕ) (hne : k ≠ l) (hn : 0 < k+l) :
    (∫ y in (0 : ℝ)..1, galCosMode k y * galCosMode l y) = 0 := by
  rw [gal_cos_product_integral k l hne hn, mul_one, mul_one]
  have minus : Real.sin (((k : ℝ)-(l : ℝ))*Real.pi) = 0 := by
    exact_mod_cast Real.sin_int_mul_pi ((k : ℤ)-(l : ℤ))
  have plus : Real.sin (((k : ℝ)+(l : ℝ))*Real.pi) = 0 := by
    exact_mod_cast Real.sin_nat_mul_pi (k+l)
  simp only [minus,plus,zero_div,add_zero]

/-- The diagonal energy of every positive mode on the full interval is one. -/
theorem gal_cos_normalized (k : ℕ) (hk : 0 < k) :
    (∫ y in (0 : ℝ)..1, galCosMode k y * galCosMode k y) = 1 := by
  have identity (y : ℝ) : galCosMode k y * galCosMode k y =
      1 + Real.cos ((2*(k : ℝ)*Real.pi)*y) := by
    rw [show 2*(k : ℝ)*Real.pi*y = 2*((k : ℝ)*Real.pi*y) by ring, Real.cos_two_mul]
    unfold galCosMode
    have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 2 * Real.cos ((k : ℝ)*Real.pi*y) *
        (Real.sqrt 2 * Real.cos ((k : ℝ)*Real.pi*y)) =
      (Real.sqrt 2 * Real.sqrt 2)*(Real.cos ((k : ℝ)*Real.pi*y))^2 by ring, sq]
    ring
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfreq : (2 : ℝ)*(k : ℝ)*Real.pi ≠ 0 := by positivity
  have c : Continuous (fun y => Real.cos ((2*(k : ℝ)*Real.pi)*y)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have sine : Real.sin (2*(k : ℝ)*Real.pi) = 0 := by
    exact_mod_cast Real.sin_nat_mul_pi (2*k)
  simp_rw [identity]
  rw [intervalIntegral.integral_add intervalIntegrable_const (c.intervalIntegrable 0 1),
    intervalIntegral.integral_const, cosineFrequencyIntegral _ _ hfreq]
  simp [sine]

private theorem galCosMode_continuous (k : ℕ) : Continuous (galCosMode k) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private noncomputable def galCosCombination (S : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ S, x k * galCosMode k t

private theorem galCosCombination_continuous (S : Finset ℕ) (x : ℕ → ℝ) :
    Continuous (galCosCombination S x) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (galCosMode_continuous k)

private theorem gal_cos_combination_product (S T : Finset ℕ) (x y : ℕ → ℝ) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, galCosCombination S x t * galCosCombination T y t) =
      ∑ j ∈ T, y j * ∑ k ∈ S, x k * (∫ t in (0 : ℝ)..b, galCosMode k t * galCosMode j t) := by
  have product (t : ℝ) : galCosCombination S x t * galCosCombination T y t =
      ∑ j ∈ T, y j * ∑ k ∈ S, x k * (galCosMode k t * galCosMode j t) := by
    dsimp only [galCosCombination]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [product]
  have continuousTerm (k j : ℕ) : Continuous (fun t => x k * (galCosMode k t * galCosMode j t)) :=
    continuous_const.mul ((galCosMode_continuous k).mul (galCosMode_continuous j))
  have integrableJ (j : ℕ) : IntervalIntegrable
      (fun t => y j * ∑ k ∈ S, x k * (galCosMode k t * galCosMode j t)) volume 0 b :=
    (continuous_const.mul (continuous_finsetSum S fun k _ =>
      continuousTerm k j)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_finsetSum (fun j _ => integrableJ j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun k _ =>
    (continuousTerm k j).intervalIntegrable 0 b)]
  simp_rw [intervalIntegral.integral_const_mul]

private theorem gal_cos_combination_energy (S : Finset ℕ) (positive : ∀ k ∈ S, 0 < k)
    (x : ℕ → ℝ) : (∫ t in (0 : ℝ)..1, (galCosCombination S x t)^2) = ∑ k ∈ S, (x k)^2 := by
  simp_rw [pow_two]
  rw [gal_cos_combination_product]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single j]
  · rw [gal_cos_normalized j (positive j hj), mul_one]
  · intro k hk kne
    rw [gal_cos_orthogonal k j kne (by have := positive k hk; omega),mul_zero]
  · exact fun h => (h hj).elim

/-- Every finite compression of the actual lower-half multiplier has
Euclidean norm at most one. The proof uses the squared residual of the
orthogonal projection of the half-supported cosine combination. -/
theorem gal_half_jump_compression_energy (S T : Finset ℕ)
    (hS : ∀ k ∈ S, 0 < k) (hT : ∀ k ∈ T, 0 < k) (x : ℕ → ℝ) :
    (∑ j ∈ T, (∑ k ∈ S, x k * galHalfJump k j)^2) ≤ ∑ k ∈ S, (x k)^2 := by
  let y : ℕ → ℝ := fun j => ∑ k ∈ S, x k * galHalfJump k j
  let f := galCosCombination S x
  let g := galCosCombination T y
  have cf := galCosCombination_continuous S x
  have cg := galCosCombination_continuous T y
  have cross : (∫ t in (0 : ℝ)..1/2, f t * g t) = ∑ j ∈ T, (y j)^2 := by
    rw [gal_cos_combination_product]
    simp only [galHalfJump, y, pow_two]
  have gf := gal_cos_combination_energy S hS x
  have gg := gal_cos_combination_energy T hT y
  have residual (t : ℝ) : (f t-g t)^2 = (f t)^2 + (g t)^2 - 2*(f t * g t) := by ring
  have iF : IntervalIntegrable (fun t => (f t)^2) volume 0 (1/2) := (cf.pow 2).intervalIntegrable _ _
  have iG : IntervalIntegrable (fun t => (g t)^2) volume 0 (1/2) := (cg.pow 2).intervalIntegrable _ _
  have iG' : IntervalIntegrable (fun t => (g t)^2) volume (1/2) 1 := (cg.pow 2).intervalIntegrable _ _
  have iF' : IntervalIntegrable (fun t => (f t)^2) volume (1/2) 1 := (cf.pow 2).intervalIntegrable _ _
  have iprod : IntervalIntegrable (fun t => 2*(f t*g t)) volume 0 (1/2) :=
    ((cf.mul cg).const_mul (2 : ℝ)).intervalIntegrable _ _
  have nonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (0 : ℝ) ≤ 1/2)
    (fun t => sq_nonneg (f t-g t))
  have tailF := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (1/2 : ℝ) ≤ 1)
    (fun t => sq_nonneg (f t))
  have tailG := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (1/2 : ℝ) ≤ 1)
    (fun t => sq_nonneg (g t))
  simp_rw [residual] at nonneg
  rw [intervalIntegral.integral_sub (iF.add iG) iprod, intervalIntegral.integral_add iF iG,
    intervalIntegral.integral_const_mul, cross] at nonneg
  have joinF := intervalIntegral.integral_add_adjacent_intervals iF iF'
  have joinG := intervalIntegral.integral_add_adjacent_intervals iG iG'
  change (∑ j ∈ T, (y j)^2) ≤ ∑ k ∈ S, (x k)^2
  linarith

/-- The half-width discontinuity has an explicit reciprocal frequency
gap bound for every distinct pair of positive modes. -/
theorem gal_half_jump_off_diagonal (k l : ℕ) (hne : k ≠ l) (hn : 0 < k+l) :
    |galHalfJump k l| ≤ 1 / |(k : ℝ)-(l : ℝ)| := by
  unfold galHalfJump
  rw [gal_cos_product_integral k l hne hn]
  let gap := |(k : ℝ)-(l : ℝ)|
  let total := (k : ℝ)+(l : ℝ)
  have hg : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have ht : gap ≤ total := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
  have hp := Real.pi_pos
  have tpos : 0 < total := hg.trans_le ht
  have bound (r s : ℝ) (hs : gap ≤ |s|) : |Real.sin r / (s*Real.pi)| ≤ 1/(gap*Real.pi) := by
    rw [abs_div,abs_mul,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one r) (by positivity)).trans
      (one_div_le_one_div_of_le (mul_pos hg hp) (mul_le_mul_of_nonneg_right hs hp.le))
  have u := bound ((((k : ℝ)-(l : ℝ))*Real.pi)*(1/2)) ((k : ℝ)-(l : ℝ)) le_rfl
  have v := bound ((((k : ℝ)+(l : ℝ))*Real.pi)*(1/2)) total (by rw [abs_of_pos tpos]; exact ht)
  refine (abs_add_le _ _).trans ((add_le_add u v).trans ?_)
  have hπ : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  change 1/(gap*Real.pi) + 1/(gap*Real.pi) ≤ 1/gap
  field_simp [hg.ne',hp.ne']
  linarith

/-- The positive modes in the dyadic band indexed by l. -/
@[expose] def galCosBand (l : ℕ) : Finset ℕ := Finset.Ico (2^l) (2^(l+1))

/-- The exact cardinality of a positive dyadic frequency band. -/
theorem gal_cos_band_card (l : ℕ) : (galCosBand l).card = 2^l := by
  simp [galCosBand, Nat.card_Ico, pow_succ, Nat.mul_succ]

/-- The true Fourier matrix entries decay uniformly across two separated
bands, before any sum over modal coefficients. -/
theorem gal_half_jump_separated (l r k j : ℕ) (gap : l+2 ≤ r)
    (hk : k ∈ galCosBand l) (hj : j ∈ galCosBand r) :
    |galHalfJump k j| ≤ 1 / ((2 : ℝ)^(r-1)) := by
  have hleft := (Finset.mem_Ico.mp hk).2
  have hright := (Finset.mem_Ico.mp hj).1
  have hpow : 2^(l+1) ≤ (2 : ℕ)^(r-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have heq : (2 : ℕ)^r = 2^(r-1)*2 := by
    conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ]
  have hdiff : ((2 : ℝ)^(r-1)) ≤ (j : ℝ)-(k : ℝ) := by
    have hd : 2^(r-1)+k ≤ j := by omega
    apply le_sub_iff_add_le.mpr
    exact_mod_cast hd
  have neq : k ≠ j := by omega
  have hn : 0 < k+j := by
    have positive : 0 < (2 : ℕ)^r := by positivity
    omega
  apply (gal_half_jump_off_diagonal k j neq hn).trans
  apply one_div_le_one_div_of_le (by positivity)
  exact hdiff.trans (by simpa only [neg_sub] using neg_le_abs ((k : ℝ)-(j : ℝ)))

/-- Separated dyadic blocks have an actual squared Euclidean action bound.
This sums the Fourier coefficients on both bands. -/
theorem gal_half_jump_separated_energy (l r : ℕ) (gap : l+2 ≤ r) (x : ℕ → ℝ) :
    (∑ j ∈ galCosBand r, (∑ k ∈ galCosBand l, galHalfJump k j * x k)^2) ≤
      (4 / (2 : ℝ)^(r-l)) * (∑ k ∈ galCosBand l, (x k)^2) := by
  let d : ℝ := 1 / (2 : ℝ)^(r-1)
  let E : ℝ := ∑ k ∈ galCosBand l, (x k)^2
  have epos : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have column (j : ℕ) (hj : j ∈ galCosBand r) :
      (∑ k ∈ galCosBand l, galHalfJump k j * x k)^2 ≤ ((2 : ℝ)^l * d^2) * E := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply mul_le_mul_of_nonneg_right _ epos
    calc
      _ ≤ ∑ k ∈ galCosBand l, d^2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← sq_abs (galHalfJump k j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (gal_half_jump_separated l r k j gap hk hj) _
      _ = _ := by simp [gal_cos_band_card]
  calc
    _ ≤ ∑ j ∈ galCosBand r, ((2 : ℝ)^l * d^2) * E := Finset.sum_le_sum column
    _ = ((2 : ℝ)^r * (2 : ℝ)^l * d^2) * E := by
      simp only [Finset.sum_const, nsmul_eq_mul, gal_cos_band_card, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ = _ := by
      congr 1
      have h₁ : (2 : ℝ)^r = 2^(r-1)*2 := by
        conv_lhs => rw [show r = r-1+1 by omega, pow_succ]
      have h₂ : (2 : ℝ)^r = 2^l * 2^(r-l) := by
        conv_lhs => rw [show r = l+(r-l) by omega, pow_add]
      calc
        _ = 4 * ((2 : ℝ)^l / 2^r) := by
          dsimp only [d]
          rw [h₁]
          field_simp
          ring
        _ = _ := by rw [h₂]; field_simp

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
