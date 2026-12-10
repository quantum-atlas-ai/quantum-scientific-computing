module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.TransverseJump
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted transverse jump on the positive cosine spectrum


The rational exponential weight dominates the required Sobolev weight.
Near and far interactions use respectively the exact compression and the
decay of its entries. The same summable bound holds for rows and columns.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Finset

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The rational weight ratio on successive positive dyadic bands. -/
@[expose] noncomputable def galBandRatio : ℝ := 87/64

/-- The exponential majorant for a weighted interaction at band distance d. -/
@[expose] noncomputable def galBandEnvelope (d : ℕ) : ℝ := 6*(31/32 : ℝ)^d

private def bandDistance (l r : ℕ) : ℕ := (r-l)+(l-r)

private theorem bandDistance_comm (l r : ℕ) : bandDistance r l = bandDistance l r := by
  simp only [bandDistance, Nat.add_comm]

private theorem bandRatio_pos : 0 < galBandRatio := by norm_num [galBandRatio]

private theorem bandRatio_one_le : 1 ≤ galBandRatio := by norm_num [galBandRatio]

private theorem envelope_pos (d : ℕ) : 0 < galBandEnvelope d := by
  unfold galBandEnvelope
  positivity

/-- The rational band weights dominate the Sobolev weights at exponent 7/16. -/
theorem gal_band_ratio_dominates :
    (2 : ℝ) ^ (7/16 : ℝ) ≤ galBandRatio := by
  have h : (2 : ℝ)^7 ≤ galBandRatio^16 := by norm_num [galBandRatio]
  apply (pow_le_pow_iff_left₀ (by positivity) bandRatio_pos.le (by decide : (16 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  convert h using 1
  rw [show (7/16 : ℝ)*((16 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem band_positive (l k : ℕ) (hk : k ∈ galCosBand l) : 0 < k :=
  (by positivity : 0 < (2 : ℕ)^l).trans_le (Finset.mem_Ico.mp hk).1

private theorem jump_symm (k j : ℕ) : galHalfJump k j = galHalfJump j k := by
  simp only [galHalfJump,mul_comm]

private theorem bandEnergy_from_entries (l r : ℕ) (x : ℕ → ℝ) (C : ℝ)
    (entry : ∀ k ∈ galCosBand l, ∀ j ∈ galCosBand r, |galHalfJump k j| ≤ C) :
    (∑ j ∈ galCosBand r, (∑ k ∈ galCosBand l, galHalfJump k j * x k)^2) ≤
      ((2 : ℝ)^r * (2 : ℝ)^l * C^2) * ∑ k ∈ galCosBand l, (x k)^2 := by
  let E := ∑ k ∈ galCosBand l, (x k)^2
  have column (j : ℕ) (hj : j ∈ galCosBand r) :
      (∑ k ∈ galCosBand l, galHalfJump k j * x k)^2 ≤ ((2 : ℝ)^l * C^2) * E := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ => sq_nonneg (x k)))
    calc
      _ ≤ ∑ k ∈ galCosBand l, C^2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← sq_abs (galHalfJump k j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (entry k hk j hj) _
      _ = _ := by simp [gal_cos_band_card]
  calc
    _ ≤ ∑ j ∈ galCosBand r, ((2 : ℝ)^l * C^2) * E := Finset.sum_le_sum column
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, gal_cos_band_card, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem pow_two_band_factor (l r : ℕ) (gap : l+2 ≤ r) :
    (2 : ℝ)^r * (2 : ℝ)^l * (1/(2 : ℝ)^(r-1))^2 = 4/(2 : ℝ)^(r-l) := by
  have h₁ : (2 : ℝ)^r = 2^(r-1)*2 := by
    conv_lhs => rw [show r = r-1+1 by omega, pow_succ]
  have h₂ : (2 : ℝ)^r = 2^l * 2^(r-l) := by
    conv_lhs => rw [show r = l+(r-l) by omega, pow_add]
  calc
    _ = 4 * ((2 : ℝ)^l / 2^r) := by rw [h₁]; field_simp; ring
    _ = _ := by rw [h₂]; field_simp

private theorem bandEnergy_far (l r : ℕ) (h : 2 ≤ bandDistance l r) (x : ℕ → ℝ) :
    (∑ j ∈ galCosBand r, (∑ k ∈ galCosBand l, galHalfJump k j * x k)^2) ≤
      (4 / (2 : ℝ)^(bandDistance l r)) * (∑ k ∈ galCosBand l, (x k)^2) := by
  by_cases forward : l ≤ r
  · have eq : bandDistance l r = r-l := by simp [bandDistance, Nat.sub_eq_zero_of_le forward]
    rw [eq] at h ⊢
    exact gal_half_jump_separated_energy l r (by omega) x
  · have eq : bandDistance l r = l-r := by dsimp [bandDistance]; omega
    rw [eq] at h ⊢
    refine (bandEnergy_from_entries l r x (1/(2 : ℝ)^(l-1)) ?_).trans ?_
    · intro k hk j hj
      rw [jump_symm]
      exact gal_half_jump_separated r l j k (by omega) hj hk
    · rw [mul_comm ((2 : ℝ)^r), pow_two_band_factor r l (by omega)]

private theorem ratio_growth (l r : ℕ) :
    galBandRatio^r ≤ galBandRatio^(bandDistance l r) * galBandRatio^l := by
  rw [← pow_add]
  apply pow_le_pow_right₀ bandRatio_one_le
  dsimp [bandDistance]
  omega

private theorem bandEnergy_weighted (l r : ℕ) (x : ℕ → ℝ) :
    (∑ j ∈ galCosBand r, (galBandRatio^r * (∑ k ∈ galCosBand l, galHalfJump k j * x k))^2) ≤
      (galBandEnvelope (bandDistance l r))^2 * ((galBandRatio^l)^2 * ∑ k ∈ galCosBand l, (x k)^2) := by
  let d := bandDistance l r
  let E := ∑ k ∈ galCosBand l, (x k)^2
  let Z := ∑ j ∈ galCosBand r, (∑ k ∈ galCosBand l, galHalfJump k j * x k)^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have G : (galBandRatio^r)^2 ≤ (galBandRatio^d)^2 * (galBandRatio^l)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg bandRatio_pos.le _) (ratio_growth l r) _
  have all (C : ℝ) (plain : Z ≤ C*E)
      (weighted : (galBandRatio^d)^2*C ≤ (galBandEnvelope d)^2) :
      (galBandRatio^r)^2 * Z ≤ (galBandEnvelope d)^2 * ((galBandRatio^l)^2 * E) := calc
    _ ≤ ((galBandRatio^d)^2 * (galBandRatio^l)^2) * Z := mul_le_mul_of_nonneg_right G hZ
    _ ≤ ((galBandRatio^d)^2 * (galBandRatio^l)^2) * (C * E) :=
      mul_le_mul_of_nonneg_left plain (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ((galBandRatio^d)^2*C) * ((galBandRatio^l)^2*E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right weighted (mul_nonneg (sq_nonneg _) hE)
  simp only [mul_pow, ← Finset.mul_sum]
  change (galBandRatio^r)^2 * Z ≤ _
  by_cases near : d < 2
  · apply all 1
    · rw [one_mul]
      simpa only [Z, E, mul_comm] using
        gal_half_jump_compression_energy (galCosBand l) (galCosBand r) (band_positive l) (band_positive r) x
    · have k : d = 0 ∨ d = 1 := by omega
      rcases k with k | k <;> rw [k] <;> norm_num [galBandEnvelope,galBandRatio]
  · refine all (4 / (2 : ℝ)^d) (bandEnergy_far l r (by omega) x) ?_
    have hpow : (galBandRatio^2/2)^d ≤ ((31/32 : ℝ)^2)^d :=
      pow_le_pow_left₀ (by unfold galBandRatio; positivity) (by norm_num [galBandRatio]) _
    have power_comm (a : ℝ) : (a^2)^d = (a^d)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
    rw [div_pow,power_comm galBandRatio,power_comm (31/32)] at hpow
    unfold galBandEnvelope
    rw [mul_pow]
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)
    calc
      _ = 4*((galBandRatio^d)^2 / (2 : ℝ)^d) := by ring
      _ ≤ _ := h.trans (by nlinarith only [sq_nonneg ((31/32 : ℝ)^d)])

private theorem sum_geometric_subset (S : Finset ℕ) :
    ∑ i ∈ S, (31/32 : ℝ)^i ≤ 32 := by
  have h := geom_sum_mul_neg (31/32 : ℝ) (S.sup id + 1)
  have hp : 0 ≤ (31/32 : ℝ)^(S.sup id + 1) := by positivity
  have bound : (∑ i ∈ Finset.range (S.sup id + 1), (31/32 : ℝ)^i) ≤ 32 := by
    norm_num only [show (1 : ℝ)-31/32 = 1/32 by norm_num] at h
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
    (fun i _ _ => by positivity)).trans bound

private theorem bandEnvelope_rows (S : Finset ℕ) (r : ℕ) :
    ∑ l ∈ S, galBandEnvelope (bandDistance l r) ≤ 384 := by
  let L := S.filter (· ≤ r)
  let R := S.filter (fun l => ¬l ≤ r)
  have Lsum : (∑ l ∈ L, (31/32 : ℝ)^(bandDistance l r)) ≤ 32 := by
    have inj : Set.InjOn (r-·) ↑L := by
      intro a ha b hb e
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change r-a = r-b at e
      omega
    calc
      _ = ∑ l ∈ L, (31/32 : ℝ)^(r-l) := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [bandDistance, Nat.sub_eq_zero_of_le (Finset.mem_filter.mp hl).2]
      _ = ∑ k ∈ L.image (r-·), (31/32 : ℝ)^k := by rw [Finset.sum_image inj]
      _ ≤ _ := sum_geometric_subset _
  have Rsum : (∑ l ∈ R, (31/32 : ℝ)^(bandDistance l r)) ≤ 32 := by
    have inj : Set.InjOn (·-r) ↑R := by
      intro a ha b hb e
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a-r = b-r at e
      omega
    calc
      _ = ∑ l ∈ R, (31/32 : ℝ)^(l-r) := by
        apply Finset.sum_congr rfl
        intro l hl
        have h := (Finset.mem_filter.mp hl).2
        simp [bandDistance, Nat.sub_eq_zero_of_le (by omega : r ≤ l)]
      _ = ∑ k ∈ R.image (·-r), (31/32 : ℝ)^k := by rw [Finset.sum_image inj]
      _ ≤ _ := sum_geometric_subset _
  simp only [galBandEnvelope,← Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun l => l ≤ r)]
  change 6*((∑ l ∈ L, _) + (∑ l ∈ R, _)) ≤ _
  linarith

set_option maxHeartbeats 900000 in
/-- The exact physical jump matrix is uniformly bounded between any
two finite families of positive dyadic bands in the weighted energy.
The estimate is independent of the modal cutoff and the input field. -/
theorem gal_half_jump_weighted_energy (S T : Finset ℕ) (x : ℕ → ℝ) :
    (∑ r ∈ T, ∑ j ∈ galCosBand r, (galBandRatio^r *
      (∑ l ∈ S, ∑ k ∈ galCosBand l, galHalfJump k j * x k))^2) ≤
      (384 : ℝ)^2 * (∑ l ∈ S, (galBandRatio^l)^2 * ∑ k ∈ galCosBand l, (x k)^2) := by
  let c (l r : ℕ) := galBandEnvelope (bandDistance l r)
  let y (r l j : ℕ) := galBandRatio^r * ∑ k ∈ galCosBand l, galHalfJump k j * x k
  let e (l : ℕ) := (galBandRatio^l)^2 * ∑ k ∈ galCosBand l, (x k)^2
  have hrow (r : ℕ) : ∑ l ∈ S, c l r ≤ 384 := bandEnvelope_rows S r
  have hcol (l : ℕ) : ∑ r ∈ T, c l r ≤ 384 := by
    simpa only [c,bandDistance_comm l] using bandEnvelope_rows T l
  have hb (r l : ℕ) : ∑ j ∈ galCosBand r, (y r l j)^2/c l r ≤ c l r * e l := by
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (envelope_pos _)).mpr
    simpa only [c,e,y,pow_two,mul_assoc,mul_left_comm,mul_comm] using bandEnergy_weighted l r x
  have e0 (l : ℕ) : 0 ≤ e l :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => sq_nonneg (x k))
  have point (r j : ℕ) :
      (∑ l ∈ S, y r l j)^2 ≤ 384 * (∑ l ∈ S, (y r l j)^2/c l r) := by
    have pos (l : ℕ) : 0 < c l r := envelope_pos _
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (f := fun l => c l r) (g := fun l => (y r l j)^2/c l r)
      (fun l _ => (pos l).le) (fun l _ => div_nonneg (sq_nonneg _) (pos l).le) ?_).trans
      (mul_le_mul_of_nonneg_right (hrow r) (Finset.sum_nonneg fun l _ =>
        div_nonneg (sq_nonneg _) (pos l).le))
    intro l _
    rw [mul_div_cancel₀ _ (pos l).ne']
  have band (r : ℕ) :
      (∑ j ∈ galCosBand r, (∑ l ∈ S, y r l j)^2) ≤ 384 * ∑ l ∈ S, c l r * e l := by
    refine (Finset.sum_le_sum fun j _ => point r j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hb r l) (by norm_num)
  conv_lhs => simp only [Finset.mul_sum (s := S)]
  change (∑ r ∈ T, ∑ j ∈ galCosBand r, (∑ l ∈ S, y r l j)^2) ≤ (384 : ℝ)^2 * ∑ l ∈ S, e l
  calc
    _ ≤ ∑ r ∈ T, 384 * ∑ l ∈ S, c l r * e l := Finset.sum_le_sum fun r _ => band r
    _ = 384 * ∑ l ∈ S, (∑ r ∈ T, c l r) * e l := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ 384 * ∑ l ∈ S, 384 * e l := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hcol l) (e0 l)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← pow_two]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
