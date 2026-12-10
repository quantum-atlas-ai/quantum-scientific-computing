module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderComparison
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The actual vertical differences of the periodic cylinder are diagonalized
by the finite Fourier transform. The estimates use both signs of each
nonzero wave number, including the Nyquist mode.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CylinderFourier

open scoped BigOperators ComplexConjugate ZMod
open Real

noncomputable section

/-- The symbol of the squared forward difference, with no mesh scaling. -/
def verticalSymbol {n : ℕ} [NeZero n] (j : ZMod n) : ℝ :=
  ‖ZMod.stdAddChar j - 1‖^2

/-- Both signs of a nonzero mode are measured by its shorter wave number. -/
def folded {n : ℕ} (j : ZMod n) : ℕ := min j.val (n-j.val)

theorem folded_pos {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) : 0 < folded j := by
  have ha : 0 < j.val := by
    by_contra! h
    apply hj
    rw [← ZMod.natCast_zmod_val j]
    simp [show j.val = 0 by omega]
  have hb := ZMod.val_lt j
  unfold folded
  omega

theorem folded_width {n : ℕ} [NeZero n] (j : ZMod n) : 2*folded j ≤ n := by
  unfold folded
  have h := ZMod.val_lt j
  omega

theorem char_norm {n : ℕ} [NeZero n] (j : ZMod n) : ‖ZMod.stdAddChar j‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

theorem char_conj {n : ℕ} [NeZero n] (j : ZMod n) :
    conj (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Unnormalized Parseval with exactly the cardinality factor. -/
theorem parseval {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    (∑ j, ‖𝓕 f j‖^2) = (n : ℝ)*∑ x, ‖f x‖^2 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hInv (x : ZMod n) : (∑ j, ZMod.stdAddChar (j*x)*𝓕 f j) = (n : ℂ)*f x := by
    have h := congrFun (ZMod.dft.symm_apply_apply f) x
    rw [ZMod.invDFT_apply] at h
    simp only [smul_eq_mul] at h
    exact (inv_mul_eq_iff_eq_mul₀ hn).mp h
  have hc (j : ZMod n) : conj (𝓕 f j) =
      ∑ x, conj (f x)*ZMod.stdAddChar (j*x) := by
    rw [ZMod.dft_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, map_mul, char_conj, neg_neg, mul_comm x j, mul_comm]
  have h :
      (∑ j, conj (𝓕 f j)*𝓕 f j) = (n : ℂ)*(∑ x, conj (f x)*f x) := by
    calc
      _ = ∑ j, ∑ x, conj (f x)*(ZMod.stdAddChar (j*x)*𝓕 f j) := by
        simp only [hc, Finset.sum_mul, mul_assoc]
      _ = ∑ x, conj (f x)*((n : ℂ)*f x) := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hInv]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- The actual periodic difference contributes its diagonal symbol. -/
theorem dft_difference {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (j : ZMod n) :
    𝓕 (fun x => f (x+1)-f x) j = (ZMod.stdAddChar j-1)*𝓕 f j := by
  have hs : 𝓕 (fun x => f (x+1)) j = ZMod.stdAddChar j*𝓕 f j := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
      (fun x : ZMod n => ZMod.stdAddChar (-(x*j)) * f (x+1))
      (fun x : ZMod n => ZMod.stdAddChar j * (ZMod.stdAddChar (-(x*j))*f x)) fun x => ?_
    simp only [Equiv.coe_addRight]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    rw [show j + -((x+1)*j) = -(x*j) by ring]
  let g := fun x : ZMod n => f (x+1)
  have he : (g-f) = (fun x => f (x+1)-f x) := rfl
  calc
    _ = 𝓕 (g-f) j := congrArg (fun v : ZMod n → ℂ => 𝓕 v j) he.symm
    _ = 𝓕 g j - 𝓕 f j := congrFun (map_sub (ZMod.dft (N := n)) g f) j
    _ = _ := by
      rw [show 𝓕 g j = ZMod.stdAddChar j*𝓕 f j from hs, sub_mul, one_mul]

theorem vertical_energy {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    (∑ j, verticalSymbol j * ‖𝓕 f j‖^2) = (n : ℝ) * ∑ x, ‖f (x+1)-f x‖^2 := by
  rw [← parseval (fun x => f (x+1)-f x)]
  simp only [dft_difference, norm_mul, mul_pow, verticalSymbol]

theorem symbol_formula {n : ℕ} [NeZero n] (j : ZMod n) :
    verticalSymbol j = 4 * sin (π*(j.val : ℝ)/(n : ℝ))^2 := by
  rw [verticalSymbol, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have hangle : (2 : ℂ)*(π : ℂ)*Complex.I*(j.val : ℂ)/(n : ℂ) =
      Complex.I * (↑(2*π*(j.val : ℝ)/(n : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hangle, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  have h : 2*π*(j.val : ℝ)/(n : ℝ)/2 = π*(j.val : ℝ)/(n : ℝ) := by ring
  rw [h]
  ring

theorem vertical_symbol_lower {n : ℕ} [NeZero n] (j : ZMod n) :
    16 * ((folded j : ℝ)/(n : ℝ))^2 ≤ verticalSymbol j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hf : 2*(folded j : ℝ) ≤ n := by exact_mod_cast folded_width j
  let a := π*(folded j : ℝ)/(n : ℝ)
  have ha₀ : 0 ≤ a := by positivity
  have ha₁ : a ≤ π/2 := by
    apply (div_le_iff₀ hn).2
    nlinarith only [mul_le_mul_of_nonneg_left hf pi_pos.le]
  have hval : verticalSymbol j = 4*sin a^2 := by
    rw [symbol_formula]
    by_cases h : j.val ≤ n-j.val
    · simp [a, folded, min_eq_left h]
    · have hs : j.val ≤ n := (ZMod.val_lt j).le
      have hangle : π*(j.val : ℝ)/(n : ℝ) = π-a := by
        simp only [a, folded, min_eq_right (by omega : n-j.val ≤ j.val), Nat.cast_sub hs]
        field_simp
        ring
      rw [hangle, sin_pi_sub]
  have hh := mul_le_sin ha₀ ha₁
  have harg : 2/π*a = 2*((folded j : ℝ)/(n : ℝ)) := by
    dsimp only [a]
    field_simp [pi_ne_zero]
  rw [harg] at hh
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*((folded j : ℝ)/(n : ℝ))) hh 2
  rw [hval]
  nlinarith only [hsq]

/-- Translation acts by the single phase of its actual modular increment. -/
theorem dft_translate {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (d j : ZMod n) :
    𝓕 (fun x => f (x+d)) j = ZMod.stdAddChar (d*j)*𝓕 f j := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight d)
    (fun x : ZMod n => ZMod.stdAddChar (-(x*j))*f (x+d))
    (fun x : ZMod n => ZMod.stdAddChar (d*j)*(ZMod.stdAddChar (-(x*j))*f x)) fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [show d*j + -((x+d)*j) = -(x*j) by ring]

theorem symbol_complex {n : ℕ} [NeZero n] (j : ZMod n) :
    (verticalSymbol j : ℂ) = 2-ZMod.stdAddChar j-ZMod.stdAddChar (-j) := by
  rw [verticalSymbol, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    map_sub, map_one, char_conj]
  have hc : ZMod.stdAddChar (-j) * ZMod.stdAddChar j = 1 := by
    rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  linear_combination hc

/-- The three-point vertical stencil on the actual cyclic indices. -/
theorem dft_vertical_stencil {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (j : ZMod n) :
    𝓕 (fun y => 2*f y-f (y+1)-f (y-1)) j = (verticalSymbol j : ℂ)*𝓕 f j := by
  let v := fun x : ZMod n => f (x+1)
  let w := fun x : ZMod n => f (x+(-1))
  have hv : 𝓕 v j = ZMod.stdAddChar j*𝓕 f j := by simpa only [one_mul] using dft_translate f 1 j
  have hw : 𝓕 w j = ZMod.stdAddChar (-j)*𝓕 f j := by
    simpa only [neg_mul, one_mul] using dft_translate f (-1) j
  have h : ((2 : ℂ) • f-v-w) = (fun y : ZMod n => 2*f y-f (y+1)-f (y-1)) := by
    funext y
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [v,w,sub_eq_add_neg]
  have hlin : 𝓕 (((2 : ℂ) • f)-v-w) j =
      2*𝓕 f j-𝓕 v j-𝓕 w j := by
    rw [map_sub, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc
    _ = 𝓕 ((2 : ℂ) • f-v-w) j := congrArg (fun z : ZMod n → ℂ => 𝓕 z j) h.symm
    _ = _ := hlin
    _ = _ := by rw [hv, hw, symbol_complex]; ring

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CylinderFourier
