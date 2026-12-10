module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseTotal
public import QuantumScientificComputing.WetDryQuantumInverseScale.CheckedSchurStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Capacity and approximation for the integer arithmetic used to
initialize the physical stencil. Capacity is checked on the rounded
quotient actually written to each word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.FixedSeedBounds

open PublicGridCoefficients PublicFixedPoint
open PublicSegmentSeed (Code)
open PublicSegmentSchedule (width)
open SizedSignedRuntime (evaluate)
open BoundedSchurWord (Slot)
open ModalFinalStability (add_fits chain_eq)
open SegmentGenerator (addSlots addSlots_correct)
open GeneratedPhaseTotal (product_fits shift_exists)
open CheckedSchurStability (fits_of_decoded)

noncomputable section

/-- A unit in the last binary place of the public format. -/
def ulp (p : ℕ) : ℝ := 1/(2 : ℝ)^(p+1)

/-- The real decoded interval implies capacity for a raw payload. -/
theorem payload_fits {w p : ℕ} (x : ℤ) (M : ℝ)
    (h : |(x : ℝ)/(2 : ℝ)^(p+1)| ≤ M) (cap : M*(2 : ℝ)^(p+1) < (2 : ℝ)^w) :
    x.natAbs < 2^w := by
  apply fits_of_decoded x 0 M 0 (by norm_num)
  · simpa only [sub_zero] using h
  · simpa only [zero_add] using cap

/-- The mathematically rounded fixed-scale quotient can be compared
    before the executable resize has succeeded. -/
theorem decoded_quotient (p : ℕ) (a b : ℤ) :
    |((a*b/(2 : ℤ)^(p+1) : ℤ) : ℝ)/(2 : ℝ)^(p+1)-
      ((a : ℝ)/(2 : ℝ)^(p+1))*((b : ℝ)/(2 : ℝ)^(p+1))| ≤ ulp p := by
  let d : ℤ := 2^(p+1)
  let s : ℝ := 2^(p+1)
  let q := a*b/d
  have hdi : 0 < d := by positivity
  have hs : 0 < s := by positivity
  have hds : (d : ℝ)=s := by simp [d,s]
  have h₁ : q*d ≤ a*b := (Int.le_ediv_iff_mul_le hdi).mp le_rfl
  have h₂ : a*b < (q+1)*d :=
    (Int.ediv_lt_iff_lt_mul hdi).mp (by omega)
  have h₁' : (q : ℝ)*s ≤ (a : ℝ)*(b : ℝ) := by
    rw [← hds]
    exact_mod_cast h₁
  have h₂' : (a : ℝ)*(b : ℝ) < ((q : ℝ)+1)*s := by
    rw [← hds]
    exact_mod_cast h₂
  change |(q : ℝ)/s-((a : ℝ)/s)*((b : ℝ)/s)| ≤ 1/s
  rw [div_mul_div_comm]
  have hleft : (q : ℝ)/s ≤ (a : ℝ)*(b : ℝ)/(s*s) :=
    (div_le_div_iff₀ hs (mul_pos hs hs)).2 (by nlinarith only [mul_le_mul_of_nonneg_right h₁' hs.le])
  have hright : (a : ℝ)*(b : ℝ)/(s*s) < ((q : ℝ)+1)/s :=
    (div_lt_div_iff₀ (mul_pos hs hs) hs).2 (by nlinarith only [mul_lt_mul_of_pos_right h₂' hs])
  rw [add_div] at hright
  have hu : 0 ≤ 1/s := by positivity
  exact abs_le.mpr ⟨by linarith only [hright],by linarith only [hleft,hu]⟩

/-- Both a finite signed product's success and its accuracy follow from
    the real magnitudes of its two decoded operands. -/
theorem product_safe {w : ℕ} (p : ℕ) (a b : Slot w) (U V : ℝ)
    (ha : |number p a| ≤ U) (hb : |number p b| ≤ V)
    (cap : (U*V+ulp p)*(2 : ℝ)^(p+1) < (2 : ℝ)^w) :
    ∃ out, (fixedProduct p a b).value = some out ∧
      |number p out-number p a*number p b| ≤ ulp p := by
  let q : ℤ := evaluate a.code*evaluate b.code/(2 : ℤ)^(p+1)
  have hq : |(q : ℝ)/(2 : ℝ)^(p+1)-number p a*number p b| ≤ ulp p :=
    decoded_quotient p (evaluate a.code) (evaluate b.code)
  have hval : |number p a*number p b| ≤ U*V := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  obtain ⟨out,ho⟩ := product_fits p a b (fits_of_decoded _ _ _ _ hval hq cap)
  exact ⟨out,ho,by simpa only [number,product_eval _ _ _ _ ho] using hq⟩

/-- Exact signed addition is available whenever the two decoded
    magnitudes leave room for their sum. -/
theorem add_safe {w : ℕ} (p : ℕ) (a b : Slot w) (U V : ℝ)
    (ha : |number p a| ≤ U) (hb : |number p b| ≤ V)
    (cap : (U+V)*(2 : ℝ)^(p+1) < (2 : ℝ)^w) :
    ∃ out, (addSlots a b).value = some out ∧ number p out=number p a+number p b := by
  have he : |((evaluate a.code+evaluate b.code : ℤ) : ℝ)/(2 : ℝ)^(p+1)| ≤ U+V := by
    rw [Int.cast_add,add_div]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  obtain ⟨out,ho,_⟩ := add_fits a b (payload_fits _ _ he cap)
  refine ⟨out,ho,?_⟩
  unfold number
  rw [addSlots_correct _ _ _ ho,Int.cast_add,add_div]

/-- A binary shift succeeds and applies its prescribed real scale. -/
theorem shift_safe {w : ℕ} (p q : ℕ) (a : Slot w) (U : ℝ)
    (ha : |number p a| ≤ U)
    (cap : ((2 : ℝ)^q*U)*(2 : ℝ)^(p+1) < (2 : ℝ)^w) :
    ∃ out, (shiftRun q a).value = some out ∧ number p out=(2 : ℝ)^q*number p a := by
  have h : |((2^q*evaluate a.code : ℤ) : ℝ)/(2 : ℝ)^(p+1)| ≤ (2 : ℝ)^q*U := by
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_div_assoc,abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  obtain ⟨out,ho,he⟩ := shift_exists q a (payload_fits _ _ h cap)
  refine ⟨out,ho,?_⟩
  unfold number
  rw [he,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_div_assoc]

/-- Integer literals in the stencil are exact in every fitting slot. -/
theorem literal_number (k : ℕ) (z : ℤ)
    (cap : |(z : ℝ)| * (2 : ℝ)^(precision k+1) < (2 : ℝ)^(width k)) :
    number (precision k) (literal k z) = z := by
  have hf : z.natAbs*2^(precision k+1) < 2^(width k) := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at cap
    exact_mod_cast cap
  unfold number
  rw [GeneratedModalReplay.literal_eval k z hf,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  exact mul_div_cancel_right₀ _ (by positivity)

set_option maxRecDepth 8192 in
/-- A paid Horner step succeeds with enough room for its decoded
    intermediate and constant. Its only new error is one fixed unit. -/
theorem horner_safe (k : ℕ) (x a : Code k) (z : ℤ) (U V : ℝ)
    (hx : |number (precision k) x| ≤ U) (ha : |number (precision k) a| ≤ V)
    (cap : (U*V+ulp (precision k)+|(z : ℝ)|)*(2 : ℝ)^(precision k+1) < (2 : ℝ)^(width k)) :
    ∃ out, (horner k x a z).value = some out ∧
      |number (precision k) out-(number (precision k) x*number (precision k) a+z)| ≤ ulp (precision k) := by
  let p := precision k
  have hU : 0 ≤ U := (abs_nonneg _).trans hx
  have hV : 0 ≤ V := (abs_nonneg _).trans ha
  have hu : 0 ≤ ulp p := by unfold ulp; positivity
  have hcap₁ : (U*V+ulp p)*(2 : ℝ)^(p+1) < (2 : ℝ)^(width k) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg (z : ℝ))) (by positivity)).trans_lt cap
  have hcap₂ : |(z : ℝ)| * (2 : ℝ)^(p+1) < (2 : ℝ)^(width k) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg (mul_nonneg hU hV) hu))
      (by positivity)).trans_lt cap
  obtain ⟨b,hb,he⟩ := product_safe p x a U V hx ha hcap₁
  have hval : |number p x*number p a| ≤ U*V := by
    rw [abs_mul]
    exact mul_le_mul hx ha (abs_nonneg _) hU
  have hb' : |number p b| ≤ U*V+ulp p := by
    have h := (abs_add_le (number p b-number p x*number p a) (number p x*number p a)).trans
      (add_le_add he hval)
    rwa [sub_add_cancel,add_comm (ulp p)] at h
  have hc := literal_number k z hcap₂
  obtain ⟨out,ho,hex⟩ := add_safe p b (literal k z) _ _ hb' (le_of_eq (congrArg abs hc)) cap
  refine ⟨out,?_,?_⟩
  · unfold horner
    have hlit : (literalRun k z).value = some (literal k z) := rfl
    rw [chain_eq _ _ _ hb,chain_eq _ _ _ hlit]
    exact ho
  · change |number p out-(number p x*number p a+(z : ℝ))| ≤ ulp p
    rw [hex,hc,add_sub_add_right_eq_sub]
    exact he


/-- A Horner update combines the propagated error of the accumulator
    and of the symbol with one final roundoff unit. -/
theorem horner_error (u v x a U V e₁ e₂ ρ : ℝ)
    (hu : |u| ≤ U) (ha : |a| ≤ V) (hx : |u-x| ≤ e₁) (hy : |v-a| ≤ e₂)
    (z y : ℝ) (hy' : |y-(u*v+z)| ≤ ρ) :
    |y-(x*a+z)| ≤ U*e₂+V*e₁+ρ := by
  have h₁ : |u*(v-a)| ≤ U*e₂ := by
    rw [abs_mul]
    exact mul_le_mul hu hy (abs_nonneg _) ((abs_nonneg _).trans hu)
  have h₂ : |(u-x)*a| ≤ V*e₁ := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₃ := (abs_add_le (u*(v-a)) ((u-x)*a)).trans (add_le_add h₁ h₂)
  rw [show y-(x*a+z) = (y-(u*v+z))+(u*(v-a)+(u-x)*a) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hy',h₃])

/-- Three paid Horner updates return a cubic with its full rounded
    accuracy, for coefficients bounded by K and a symbol in the unit
    range scaled by four. -/
theorem cubic_safe (k : ℕ) (x : Code k) (p : Cubic) (t K e : ℝ)
    (hK : 1 ≤ K) (hu : |number (precision k) x| ≤ 4) (ht : |t| ≤ 4)
    (he : |number (precision k) x-t| ≤ e)
    (h₀ : |(p.constant : ℝ)| ≤ K) (h₁ : |(p.first : ℝ)| ≤ K)
    (h₂ : |(p.second : ℝ)| ≤ K) (h₃ : |(p.third : ℝ)| ≤ K)
    (cap : (100*K+32)*(2 : ℝ)^(precision k+1) < (2 : ℝ)^(width k)) :
    ∃ out, (evalCubic k x p).value = some out ∧
      |number (precision k) out-p.eval t| ≤ 57*K*e+21*ulp (precision k) := by
  let u := precision k
  let X := number u x
  let d := ulp u
  have H (B : ℝ) (hB : B ≤ 100*K+32) : B*(2 : ℝ)^(u+1) < (2 : ℝ)^(width k) :=
    (mul_le_mul_of_nonneg_right hB (by positivity)).trans_lt cap
  have hd₀ : 0 ≤ d := by unfold d ulp; positivity
  have hd₁ : d ≤ 1 := by
    unfold d ulp
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have he₀ : 0 ≤ e := (abs_nonneg _).trans he
  let a := literal k p.third
  have ha : number u a = p.third := literal_number k _ (H _ (by linarith only [hK,h₃]))
  obtain ⟨b,hb,hbr⟩ := horner_safe k x a p.second 4 K hu (ha ▸ h₃) (H _ (by
    change 4*K+d+|(p.second : ℝ)| ≤ _
    linarith only [hK,hd₁,h₂]))
  have hbx : |number u b| ≤ 5*K+1 := by
    have hprod : |X*number u a| ≤ 4*K := by
      rw [abs_mul,ha]
      exact mul_le_mul hu h₃ (abs_nonneg _) (by norm_num)
    have hb₀ := (abs_add_le (X*number u a) (p.second : ℝ)).trans (add_le_add hprod h₂)
    have hh := abs_add_le (number u b-(X*number u a+p.second)) (X*number u a+p.second)
    rw [sub_add_cancel] at hh
    linarith only [hbr,hb₀,hh,hd₁]
  obtain ⟨c,hc,hcr⟩ := horner_safe k x b p.first 4 (5*K+1) hu hbx (H _ (by
    change 4*(5*K+1)+d+|(p.first : ℝ)| ≤ _
    linarith only [hK,hd₁,h₁]))
  have hcx : |number u c| ≤ 21*K+5 := by
    have hprod : |X*number u b| ≤ 4*(5*K+1) := by
      rw [abs_mul]
      exact mul_le_mul hu hbx (abs_nonneg _) (by norm_num)
    have hb₀ := (abs_add_le (X*number u b) (p.first : ℝ)).trans (add_le_add hprod h₁)
    have hh := abs_add_le (number u c-(X*number u b+p.first)) (X*number u b+p.first)
    rw [sub_add_cancel] at hh
    linarith only [hcr,hb₀,hh,hd₁]
  obtain ⟨out,ho,hor⟩ := horner_safe k x c p.constant 4 (21*K+5) hu hcx (H _ (by
    change 4*(21*K+5)+d+|(p.constant : ℝ)| ≤ _
    linarith only [hK,hd₁,h₀]))
  refine ⟨out,?_,?_⟩
  · unfold evalCubic
    have hinit : (literalRun k p.third).value = some a := rfl
    rw [chain_eq _ _ _ hinit,chain_eq _ _ _ hb,chain_eq _ _ _ hc]
    exact ho
  let b₀ := t*(p.third : ℝ)+p.second
  let c₀ := t*b₀+p.first
  have bB : |b₀| ≤ 5*K := by
    unfold b₀
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hprod := mul_le_mul ht h₃ (abs_nonneg _) (show (0 : ℝ) ≤ 4 by norm_num)
    linarith only [hprod,h₂]
  have cB : |c₀| ≤ 21*K := by
    unfold c₀
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hprod := mul_le_mul ht bB (abs_nonneg _) (show (0 : ℝ) ≤ 4 by norm_num)
    linarith only [hprod,h₁]
  have bE := horner_error X (number u a) t p.third 4 K e 0 d hu h₃ he
    (by rw [ha,sub_self,abs_zero]) p.second (number u b) hbr
  simp only [mul_zero,zero_add] at bE
  have cE := horner_error X (number u b) t b₀ 4 (5*K) e (K*e+d) d hu bB he bE p.first (number u c) hcr
  have oE := horner_error X (number u c) t c₀ 4 (21*K) e _ d hu cB he cE p.constant (number u out) hor
  have heval : t*c₀+p.constant = p.eval t := by
    unfold c₀ b₀ Cubic.eval
    ring
  rw [heval] at oE
  exact oE.trans_eq (by ring)

end

end QuantumScientificComputing.WetDryQuantumInverseScale.FixedSeedBounds
