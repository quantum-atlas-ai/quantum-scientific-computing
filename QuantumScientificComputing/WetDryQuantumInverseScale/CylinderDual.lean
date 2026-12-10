module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The reference cylinder bounds the actual point load after subtracting its
constant vertical component according to the parabolic weights.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CylinderDual

open scoped BigOperators
open Real CylinderComparison CylinderTrace GridOracle

noncomputable section

/-- Parabolic potential on the physical horizontal component. -/
def parabola (L i : ℕ) : ℝ := ((i+1 : ℕ) : ℝ)*((L-i : ℕ) : ℝ)

/-- Normalize the sampled parabolic coordinates by their finite sum. -/
def sourceWeight (L i : ℕ) : ℝ :=
  parabola L i/(∑ j ∈ Finset.range L, parabola L j)

theorem sourceWeight_nonneg (L i : ℕ) : 0 ≤ sourceWeight L i := by
  unfold sourceWeight parabola
  positivity

theorem sourceWeight_total (L : ℕ) (hL : 0 < L) :
    (∑ i ∈ Finset.range L, sourceWeight L i) = 1 := by
  have hb : 0 < ∑ j ∈ Finset.range L, parabola L j := by
    have h := Finset.single_le_sum (f := parabola L) (fun i _ => by unfold parabola; positivity)
      (Finset.mem_range.mpr hL)
    have hp : 0 < parabola L 0 := by
      unfold parabola
      simp only [zero_add, Nat.cast_one, Nat.sub_zero, one_mul]
      exact_mod_cast hL
    exact hp.trans_le h
  simp only [sourceWeight, ← Finset.sum_div]
  exact div_self hb.ne'

/-- Linear average over all rows of one physical column. -/
def rowAverage {n : ℕ} [NeZero n] (i : ℕ) : (ℕ → ZMod n → ℝ) →ₗ[ℝ] ℝ :=
  (1/(n : ℝ)) • ∑ y : ZMod n, (LinearMap.proj y).comp (LinearMap.proj i)

theorem rowAverage_apply {n : ℕ} [NeZero n] (i : ℕ) (u : ℕ → ZMod n → ℝ) :
    rowAverage i u = rowMean u i := by
  simp only [rowAverage, rowMean, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, one_div_mul_eq_div]

/-- The load remaining after the coherent, vertically constant part of the
    contact functional is subtracted. The factor two is for the two reflected
    sides, and the factor `n` is the physical edge spacing. -/
def residualLoad {n : ℕ} [NeZero n] (L : ℕ) (m : ZMod n) :
    (ℕ → ZMod n → ℝ) →ₗ[ℝ] ℝ :=
  (-2*(n : ℝ)) • ((LinearMap.proj m).comp
    (LinearMap.proj (0 : ℕ) : (ℕ → ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ)) -
    ∑ i ∈ Finset.range L, sourceWeight L i • rowAverage i)

theorem residualLoad_apply {n : ℕ} [NeZero n] (L : ℕ) (m : ZMod n) (u : ℕ → ZMod n → ℝ) :
    residualLoad L m u = -2*(n : ℝ)*(u 0 m-∑ i ∈ Finset.range L, sourceWeight L i*rowMean u i) := by
  simp only [residualLoad, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.sum_apply, rowAverage_apply, smul_eq_mul]

private theorem reference_nonneg {n : ℕ} [NeZero n] (c : ℕ) (u : ℕ → ZMod n → ℝ) :
    0 ≤ referenceEnergy c u := by
  rw [reference_range]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => vertical_nonneg u _)
    (Finset.sum_nonneg fun _ _ => horizontal_nonneg u _ _)

/-- The constant vertical load is bounded by a convex combination of actual
    horizontal path differences. -/
theorem mean_residual_green {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L) (hn : n = 4*L)
    (u : ℕ → ZMod n → ℝ) (weight : ℕ → ℝ) (hpos : ∀ i < L, 0 ≤ weight i)
    (htotal : ∑ i ∈ Finset.range L, weight i = 1) :
    (rowMean u 0-∑ i ∈ Finset.range L, weight i*rowMean u i)^2 ≤ referenceEnergy (L-4) u/4 := by
  let b := √(referenceEnergy (L-4) u/4)
  have hb : 0 ≤ referenceEnergy (L-4) u/4 := div_nonneg (reference_nonneg _ _) (by norm_num)
  have hpoint (i : ℕ) (hi : i < L) : |rowMean u 0-rowMean u i| ≤ b := by
    dsimp only [b]
    have hx := sqrt_le_sqrt (mean_path_green L hL hn u i hi)
    rw [sqrt_sq_eq_abs, abs_sub_comm] at hx
    exact hx
  have hrepr :
      rowMean u 0-∑ i ∈ Finset.range L, weight i*rowMean u i =
        ∑ i ∈ Finset.range L, weight i*(rowMean u 0-rowMean u i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul]
  have hc : |rowMean u 0-∑ i ∈ Finset.range L, weight i*rowMean u i| ≤ b := by
    rw [hrepr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range L, weight i*b := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hp := hpos i (Finset.mem_range.mp hi)
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (hpoint i (Finset.mem_range.mp hi)) hp
      _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
  simpa only [sq_abs, b, sq_sqrt hb] using hs

/-- Variational Green bound, with explicit constants, for the parabolic
    mean-corrected endpoint source in the reference cylinder. -/
theorem reference_dual {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L) (hn : n = 4*L)
    (m : ZMod n) (u : ℕ → ZMod n → ℝ) :
    2*residualLoad L m u - (n : ℝ)^2*referenceEnergy (L-4) u ≤ 32*harmonic n+2 := by
  let E := referenceEnergy (L-4) u
  let a := 32*harmonic n+2
  let b := (n : ℝ)^2*E
  have hE : 0 ≤ E := reference_nonneg _ _
  have hH : 0 ≤ harmonic n := Finset.sum_nonneg fun _ _ => by positivity
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) hE
  let r := u 0 m-rowMean u 0
  let z := rowMean u 0-∑ i ∈ Finset.range L, sourceWeight L i*rowMean u i
  have hr : r^2 ≤ 4*harmonic n*E := endpoint_nonzero_green L hL hn u m
  have hz : z^2 ≤ E/4 := mean_residual_green L hL hn u _ (fun _ _ => sourceWeight_nonneg _ _)
    (sourceWeight_total L (by omega))
  have hslope : (r+z)^2 ≤ (8*harmonic n+1/2)*E := by
    nlinarith only [hr, hz, sq_nonneg (r-z)]
  have hload : residualLoad L m u = -2*(n : ℝ)*(r+z) := by
    rw [residualLoad_apply]
    dsimp only [r,z]
    ring
  have hs : (residualLoad L m u)^2 ≤ a*b := calc
    _ = (4*(n : ℝ)^2)*(r+z)^2 := by rw [hload]; ring
    _ ≤ (4*(n : ℝ)^2)*((8*harmonic n+1/2)*E) :=
      mul_le_mul_of_nonneg_left hslope (by positivity)
    _ = _ := by dsimp only [a,b]; ring
  have hroot := sqrt_le_sqrt hs
  rw [sqrt_sq_eq_abs, sqrt_mul ha] at hroot
  have hd := (le_abs_self (residualLoad L m u)).trans hroot
  have hsq := sq_nonneg (√a-√b)
  change 2*residualLoad L m u-b ≤ a
  nlinarith only [hd, hsq, sq_sqrt ha, sq_sqrt hb]

/-- The variational bound transfers to the original mobile-edge lattice,
    without an assumed reference spectral inequality. -/
theorem full_lattice_dual {n : ℕ} [NeZero n] (h32 : 32 ≤ n) (L : ℕ) (hL : 4 ≤ L)
    (hn : n = 4*L) (m : ZMod n) (u : Vertex n → ℝ)
    (dissipation : bilinear none u u ≤ residualLoad L m (rightProfile u)) :
    residualLoad L m (rightProfile u) ≤ 56*(32*harmonic n+2) := by
  have hwidth : n/4 = L := by omega
  exact lattice_green_le_reference h32 u _ _ dissipation (fun v => by
    rw [hwidth]
    exact reference_dual L hL hn m v)

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CylinderDual
