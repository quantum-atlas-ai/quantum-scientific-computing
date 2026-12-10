module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalRecord
public import QuantumScientificComputing.WetDryQuantumInverseScale.FrequencyBlocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!

The original periodic matrix has a three-column stencil. A row depends
only on its local edge weights. This locality justifies keeping three
port coordinates per end and joining disjoint segments only at a seam.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalStencil

open SegmentInitialization CylinderFourier

noncomputable section

def localAgree {n : ℕ} (r : ℕ) (x : ZMod n) (f g : ZMod n → ℝ) : Prop :=
  ∀ d : ℤ, |d| ≤ (r : ℤ) → f (x+(d : ZMod n)) = g (x+(d : ZMod n))

theorem agree_shrink {n : ℕ} {r v : ℕ} (hr : r ≤ v) (x : ZMod n)
    {f g : ZMod n → ℝ} (h : localAgree v x f g) : localAgree r x f g :=
  fun d hd => h d (hd.trans (by exact_mod_cast hr))

theorem agree_shift {n r : ℕ} (x : ZMod n) {f g : ZMod n → ℝ}
    (h : localAgree (r+1) x f g) (d : ℤ) (hd : |d| ≤ 1) :
    localAgree r (x+(d : ZMod n)) f g := by
  intro e he
  have hl : |d+e| ≤ ((r+1 : ℕ) : ℤ) := by
    have hh := (abs_add_le d e).trans (Int.add_le_add hd he)
    omega
  simpa only [Int.cast_add,add_assoc] using h (d+e) hl

theorem unweighted_local {n : ℕ} [NeZero n] {r : ℕ} (j x : ZMod n) {f g : ZMod n → ℝ}
    (h : localAgree (r+1) x f g) : localAgree r x ((unweighted j).mulVec f) ((unweighted j).mulVec g) := by
  intro d hd
  have h' : localAgree 1 (x+(d : ZMod n)) f g := by
    intro e he
    have hh := (abs_add_le d e).trans (Int.add_le_add hd he)
    have hl : |d+e| ≤ ((r+1 : ℕ) : ℤ) := by omega
    simpa only [Int.cast_add,add_assoc] using h (d+e) hl
  have h₀ := h' 0 (by decide)
  have h₁ := h' 1 (by decide)
  have h₂ := h' (-1) (by decide)
  simp only [Int.cast_zero,add_zero] at h₀
  simp only [Int.cast_one] at h₁
  simp only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg] at h₂
  rw [unweighted_apply,unweighted_apply,h₀,h₁,h₂]

theorem wet_local {n : ℕ} [NeZero n] {r : ℕ} (j x : ZMod n) {f g : ZMod n → ℝ}
    (h : localAgree (r+1) x f g) : localAgree r x ((wet j).mulVec f) ((wet j).mulVec g) := by
  intro d hd
  have h' : localAgree 1 (x+(d : ZMod n)) f g := by
    intro e he
    have hh := (abs_add_le d e).trans (Int.add_le_add hd he)
    have hl : |d+e| ≤ ((r+1 : ℕ) : ℤ) := by omega
    simpa only [Int.cast_add,add_assoc] using h (d+e) hl
  have h₀ := h' 0 (by decide)
  have h₁ := h' 1 (by decide)
  have h₂ := h' (-1) (by decide)
  simp only [Int.cast_zero,add_zero] at h₀
  simp only [Int.cast_one] at h₁
  simp only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg] at h₂
  rw [wet_apply,wet_apply,h₀,h₁,h₂]

theorem modal_local {n : ℕ} [NeZero n] (τ : ℝ) (j x : ZMod n) {f g : ZMod n → ℝ}
    (h : localAgree 3 x f g) :
    (modalMatrix τ j).mulVec f x = (modalMatrix τ j).mulVec g x := by
  have h₁ := unweighted_local (r := 2) j x h
  have h₂ := wet_local (r := 1) j x h₁
  have h₃ := unweighted_local (r := 0) j x h₂
  rw [modalMatrix_apply,modalMatrix_apply]
  simpa only [Int.cast_zero,add_zero] using congrArg₂
    (fun a b : ℝ => a+τ*b) (h₁ 0 (by decide)) (h₃ 0 (by decide))

theorem entry_zero {n : ℕ} [NeZero n] (τ : ℝ) (j x y : ZMod n)
    (h : ∀ d : ℤ, |d| ≤ 3 → x+(d : ZMod n) ≠ y) :
    modalMatrix τ j x y = 0 := by
  let f : ZMod n → ℝ := fun z => if z = y then 1 else 0
  have ha : localAgree 3 x f 0 := by
    intro d hd
    change (if x+(d : ZMod n) = y then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (h d (by exact_mod_cast hd))]
  have h' := modal_local τ j x ha
  rw [Matrix.mulVec_zero] at h'
  simpa only [f,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Pi.zero_apply] using h'


open Real
open FrequencyBlocks (bin Bin)

theorem sin_scaling {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 0 < y) (hπ : y ≤ π) : (x/y)*sin y ≤ sin x := by
  have ha : 0 ≤ x/y := div_nonneg hx hy.le
  have hb : 0 ≤ 1-x/y := sub_nonneg.mpr ((div_le_iff₀ hy).2 (by simpa using hxy))
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show y ∈ Set.Icc (0 : ℝ) π from ⟨hy.le,hπ⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) π from ⟨le_rfl,pi_pos.le⟩)
    ha hb (show x/y+(1-x/y) = 1 by ring)
  have hmul : x/y*y = x := div_mul_cancel₀ x hy.ne'
  simpa only [smul_eq_mul,hmul,Real.sin_zero,mul_zero,add_zero] using hc

/-- The actual Laplacian symbol at a represented frequency changes by
    at most the square of the public relative bin size. -/
theorem symbol_bin_upper {n : ℕ} [NeZero n] (d q i r : ℕ) (hd : 0 < d)
    (hl : (bin d q i).first ≤ r) (hu : r < (bin d q i).first+(bin d q i).width)
    (hn : 2*r ≤ n) :
    verticalSymbol (r : ZMod n) ≤
      (1+1/(d : ℝ))^2*verticalSymbol (((bin d q i).first : ℕ) : ZMod n) := by
  let b := (bin d q i).first
  have hb' : 0 < b := by
    change 0 < FrequencyBlocks.span q+i*FrequencyBlocks.stride d q
    exact (FrequencyBlocks.span_pos q).trans_le (Nat.le_add_right _ _)
  have hn' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hrn : r < n := by omega
  have hbn : b < n := hl.trans_lt hrn
  rw [symbol_formula,symbol_formula,ZMod.val_natCast_of_lt hrn,ZMod.val_natCast_of_lt hbn]
  let x := π*(b : ℝ)/(n : ℝ)
  let y := π*(r : ℝ)/(n : ℝ)
  have hr : (0 : ℝ) < r := by exact_mod_cast (hb'.trans_le hl)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn'
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := by
    unfold x y
    gcongr
  have hπ : y ≤ π := by
    have h : (r : ℝ) ≤ n := by exact_mod_cast hrn.le
    apply (div_le_iff₀ hnreal).2
    gcongr
  have hsin := sin_scaling hx.le hxy hy hπ
  have hdiv : y/x ≤ 1+1/(d : ℝ) := by
    have he : y/x = (r : ℝ)/b := by
      unfold x y
      have hb : (b : ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
      field_simp [hb,hnreal.ne',pi_ne_zero]
    rw [he]
    apply (div_le_iff₀ (by exact_mod_cast hb')).2
    exact FrequencyBlocks.bin_relative d q i r hd hl hu
  have hsp : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.le (hxy.trans hπ)
  have hsq : sin y ≤ (1+1/(d : ℝ))*sin x := calc
    sin y ≤ y/x*sin x := by
      have hh := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ y/x)
      have hcancel : y/x*(x/y*sin y) = sin y := by
        field_simp [hx.ne',hy.ne']
      rwa [hcancel] at hh
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiv hsp
  have hpos : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.le hπ
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hsq 2)
    (by norm_num : (0 : ℝ) ≤ 4)
  change 4*(sin y)^2 ≤ (1+1/(d : ℝ))^2*(4*(sin x)^2)
  calc
    _ ≤ 4*((1+1/(d : ℝ))*sin x)^2 := hp
    _ = _ := by ring

end

end QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalStencil
