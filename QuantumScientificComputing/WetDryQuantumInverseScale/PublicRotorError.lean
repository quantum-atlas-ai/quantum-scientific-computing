module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotorReplay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Binary powering keeps its decoded components in [-1,1]. This controls
the propagation of rounding error for every public exponent in the
lattice, including all horizontal displacements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotorError

open Real PublicRotorReplay
noncomputable section

def decode (s z : ℤ) : ℝ := (z : ℝ)/(s : ℝ)

def Unit (s : ℤ) (a : ℤ × ℤ) : Prop :=
  |decode s a.1| ≤ 1 ∧ |decode s a.2| ≤ 1

def Close (s : ℤ) (a : ℤ × ℤ) (θ e : ℝ) : Prop :=
  |decode s a.1-cos θ| ≤ e ∧ |decode s a.2-sin θ| ≤ e

/-- A normalized product loses less than one unit of the fixed scale. -/
theorem floor_product (s a b : ℤ) (hs : 0 < s) :
    |decode s (a*b/s)-decode s a*decode s b| ≤ 1/(s : ℝ) := by
  have d : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h₀ := Int.ediv_mul_le (a*b) hs.ne'
  have h₁ := Int.lt_ediv_mul (a*b) hs
  have hl : ((a*b/s : ℤ) : ℝ)*(s : ℝ) ≤ (a : ℝ)*(b : ℝ) := by exact_mod_cast h₀
  have hu : (a : ℝ)*(b : ℝ)-(s : ℝ) < ((a*b/s : ℤ) : ℝ)*(s : ℝ) := by exact_mod_cast h₁
  have hp : decode s (a*b/s) ≤ decode s a*decode s b := by
    unfold decode
    rw [div_mul_div_comm]
    exact (div_le_div_iff₀ d (mul_pos d d)).2 (by nlinarith only [mul_le_mul_of_nonneg_right hl d.le])
  have hq : decode s a*decode s b-1/(s : ℝ) < decode s (a*b/s) := by
    unfold decode
    rw [div_mul_div_comm]
    have h' : (a : ℝ)*(b : ℝ)/((s : ℝ)*(s : ℝ))-1/(s : ℝ) =
        ((a : ℝ)*(b : ℝ)-(s : ℝ))/((s : ℝ)*(s : ℝ)) := by field_simp
    rw [h']
    apply (div_lt_div_iff₀ (mul_pos d d) d).2
    nlinarith only [mul_lt_mul_of_pos_right hu d]
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ (1 : ℝ)/(s : ℝ) by positivity]⟩

/-- Integer saturation decodes to clipping on the real unit interval. -/
theorem decode_clamp (s z : ℤ) (hs : 0 < s) :
    decode s (clamp s z) = max (-1) (min 1 (decode s z)) := by
  have h : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hh : (s : ℝ) ≠ 0 := h.ne'
  unfold decode clamp
  rw [Int.cast_max,Int.cast_min,Int.cast_neg,← max_div_div_right h.le _ _,
    ← min_div_div_right h.le _ _,neg_div,div_self hh]

/-- Clipping does not increase the error against a true unit component. -/
theorem clip_near {x y e : ℝ} (hy : |y| ≤ 1) (h : |x-y| ≤ e) :
    |max (-1) (min 1 x)-y| ≤ e := by
  obtain ⟨l,r⟩ := abs_le.mp hy
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases le_total x 1 with hx | hx
  · rw [min_eq_right hx]
    rcases le_total (-1 : ℝ) x with hz | hz
    · rw [max_eq_right hz]
      exact h
    · rw [max_eq_left hz]
      exact abs_le.mpr ⟨by linarith,by linarith [abs_nonneg (x-y)]⟩
  · rw [min_eq_left hx,max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (x-y)],by linarith⟩

/-- The two components of each emitted product stay in the unit interval. -/
theorem combine_unit (s : ℤ) (hs : 0 < s) (a b : ℤ × ℤ) :
    Unit s (combine s s a b) := by
  unfold Unit combine
  rw [decode_clamp _ _ hs,decode_clamp _ _ hs]
  constructor <;> apply abs_le.mpr <;>
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

/-- Multiplication of approximate unit components has a uniform absolute
    error controlled by the errors of its two operands. -/
theorem unit_product {a b x y e f : ℝ} (ha : |a-x| ≤ e) (hb : |b-y| ≤ f)
    (hu : |b| ≤ 1) (hv : |x| ≤ 1) : |a*b-x*y| ≤ e+f := by
  rw [show a*b-x*y = (a-x)*b+x*(b-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₀ : |a-x| * |b| ≤ e := by
    have h := mul_le_mul_of_nonneg_left hu (abs_nonneg (a-x))
    rw [mul_one] at h
    exact h.trans ha
  have h₁ : |x| * |b-y| ≤ f := by
    have h := mul_le_mul_of_nonneg_right hv (abs_nonneg (b-y))
    rw [one_mul] at h
    exact h.trans hb
  exact add_le_add h₀ h₁

private theorem add_errors {a b x y e f : ℝ} (ha : |a-x| ≤ e) (hb : |b-y| ≤ f) :
    |(a+b)-(x+y)| ≤ e+f := by
  rw [show (a+b)-(x+y) = (a-x)+(b-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private theorem sub_errors {a b x y e f : ℝ} (ha : |a-x| ≤ e) (hb : |b-y| ≤ f) :
    |(a-b)-(x-y)| ≤ e+f := by
  rw [show (a-b)-(x-y) = (a-x)+(-(b-y)) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add ha hb)

/-- A rounded rotation carries two decoded approximate angles to the
    sum angle within the two operand errors and the four floor errors. -/
theorem combine_close (s : ℤ) (hs : 0 < s) (a b : ℤ × ℤ) (α β e f : ℝ)
    (_ua : Unit s a) (ub : Unit s b) (ha : Close s a α e) (hb : Close s b β f) :
    Close s (combine s s a b) (α+β) (2*(e+f+1/(s : ℝ))) := by
  have bounded (a b : ℤ) (x y : ℝ) (ha : |decode s a-x| ≤ e) (hb : |decode s b-y| ≤ f)
      (hu : |decode s b| ≤ 1) (hv : |x| ≤ 1) :
      |decode s (a*b/s)-x*y| ≤ e+f+1/(s : ℝ) := by
    rw [show decode s (a*b/s)-x*y =
      (decode s (a*b/s)-decode s a*decode s b)+(decode s a*decode s b-x*y) by ring]
    exact (abs_add_le _ _).trans (by
      linarith only [floor_product s a b hs,unit_product ha hb hu hv])
  have hcc := bounded a.1 b.1 (cos α) (cos β) ha.1 hb.1 ub.1 (abs_cos_le_one α)
  have hss := bounded a.2 b.2 (sin α) (sin β) ha.2 hb.2 ub.2 (abs_sin_le_one α)
  have hcs := bounded a.1 b.2 (cos α) (sin β) ha.1 hb.2 ub.2 (abs_cos_le_one α)
  have hsc := bounded a.2 b.1 (sin α) (cos β) ha.2 hb.1 ub.1 (abs_sin_le_one α)
  have hadd (x y : ℤ) : decode s (x+y) = decode s x+decode s y := by
    unfold decode
    rw [Int.cast_add,add_div]
  have hsub (x y : ℤ) : decode s (x-y) = decode s x-decode s y := by
    unfold decode
    rw [Int.cast_sub,sub_div]
  have hr₀ : |decode s (a.1*b.1/s-a.2*b.2/s)-cos (α+β)| ≤
      2*(e+f+1/(s : ℝ)) := by
    rw [hsub,cos_add]
    exact (sub_errors hcc hss).trans (by linarith)
  have hr₁ : |decode s (a.1*b.2/s+a.2*b.1/s)-sin (α+β)| ≤
      2*(e+f+1/(s : ℝ)) := by
    rw [hadd,sin_add]
    have h := add_errors hcs hsc
    -- Real additions commute, but the paid accumulation order is fixed.
    have he : cos α * sin β + sin α * cos β = sin α * cos β + cos α * sin β := by ring
    have h' : |(decode s (a.1*b.2/s)+decode s (a.2*b.1/s))-
        (sin α*cos β+cos α*sin β)| ≤ (e+f+1/(s : ℝ))+(e+f+1/(s : ℝ)) := by rw [← he]; exact h
    exact h'.trans (by linarith)
  unfold Close combine
  rw [decode_clamp _ _ hs,decode_clamp _ _ hs]
  exact ⟨clip_near (abs_cos_le_one _) hr₀,clip_near (abs_sin_le_one _) hr₁⟩

/-- Every exponent below the public register bound is covered. The
    enclosure uses the integer replay of the actual angle circuit. -/
theorem power_close (s : ℤ) (hs : 0 < s) (u : ℤ × ℤ) (θ e : ℝ)
    (he : 0 ≤ e) (hu : Unit s u) (hc : Close s u θ e) (fuel j : ℕ)
    (hj : j < 2^fuel) :
    Unit s (powerReplay s s s u fuel j) ∧
      Close s (powerReplay s s s u fuel j) ((j : ℝ)*θ) ((16 : ℝ)^fuel*(e+1/(s : ℝ))) := by
  have hpos : (0 : ℝ) < 1/(s : ℝ) := by exact one_div_pos.mpr (by exact_mod_cast hs)
  induction fuel generalizing j with
  | zero =>
    have h0 : j = 0 := by simpa using hj
    subst j
    have hn : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [powerReplay,Unit,Close,decode,hn]
    linarith [inv_pos.mpr (show (0 : ℝ) < (s : ℝ) by exact_mod_cast hs)]
  | succ f ih =>
    let limit : ℝ := 16^f*(e+1/(s : ℝ))
    have hlimit : e+1/(s : ℝ) ≤ limit := by
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have hhalf : j/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      (by simpa only [pow_succ] using hj)
    obtain ⟨hu',hc'⟩ := ih (j/2) hhalf
    let a := powerReplay s s s u f (j/2)
    let sq := combine s s a a
    let t := ((j/2 : ℕ) : ℝ)*θ
    have hg : Unit s sq := combine_unit _ hs _ _
    have hk : Close s sq (t+t) (2*(limit+limit+1/(s : ℝ))) :=
      combine_close _ hs _ _ _ _ _ _ hu' hu' hc' hc'
    have hn := Nat.div_add_mod j 2
    by_cases h : j%2 = 0
    · have hj' : (j : ℝ)*θ = t+t := by
        have h' : j = 2*(j/2) := by omega
        conv_lhs => rw [h']
        push_cast
        unfold t
        ring
      rw [powerReplay,ite_eq_left h,hj']
      refine ⟨hg,?_⟩
      have hbound : 2*(limit+limit+1/(s : ℝ)) ≤ (16 : ℝ)^(f+1)*(e+1/(s : ℝ)) := by
        rw [pow_succ]
        have hm : (16 : ℝ)^f*16*(e+1/(s : ℝ)) = 16*limit := by unfold limit; ring
        rw [hm]
        linarith only [hlimit,he,hpos]
      exact ⟨hk.1.trans hbound,hk.2.trans hbound⟩
    · have hj' : (j : ℝ)*θ = θ+(t+t) := by
        have h' : j = 2*(j/2)+1 := by have := Nat.mod_lt j (by decide : 0 < 2); omega
        conv_lhs => rw [h']
        push_cast
        unfold t
        ring
      rw [powerReplay,ite_eq_right h,hj']
      have h' := combine_close _ hs u sq _ _ e _ hu hg hc hk
      have hbound : 2*(e+2*(limit+limit+1/(s : ℝ))+1/(s : ℝ)) ≤
          (16 : ℝ)^(f+1)*(e+1/(s : ℝ)) := by
        rw [pow_succ]
        have hm : (16 : ℝ)^f*16*(e+1/(s : ℝ)) = 16*limit := by unfold limit; ring
        rw [hm]
        linarith only [hlimit,he,hpos]
      exact ⟨combine_unit _ hs _ _,h'.1.trans hbound,h'.2.trans hbound⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotorError
