module

public import QuantumScientificComputing.WetDryQuantumInverseScale.MeteredSquareRoot
public import QuantumScientificComputing.WetDryQuantumInverseScale.BoundedSchurWord
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

A dyadic lattice needs only half angles starting at pi / 2. The
cosine update is contractive on the entire nonnegative unit interval.
The sine uses the complementary radicand from the same previous word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.DyadicHalfAngle

open SizedBitRuntime
open MeteredSquareRoot (padLow)
open MeteredBitRuntime (Run)
open Real

/-- Precision p+1 always contains 1 among its representable dyadics. -/
def scale (p : ℕ) : Word := padLow (p+1) one

theorem scale_width (p : ℕ) : (scale p).width = p+2 := by
  rw [scale,MeteredSquareRoot.padLow_width]
  change 1+(p+1) = p+2
  omega

theorem scale_value (p : ℕ) : value (scale p) = 2^(p+1) := by
  rw [scale,MeteredSquareRoot.padLow_value]
  change 2^(p+1)*1 = _
  simp only [mul_one]

/-- Keep a known number of low digits. The surrounding proof shows
    that the discarded part is zero whenever this output is consumed. -/
def keep (w : ℕ) (a : Word) : Word :=
  ⟨(BoundedSchurWord.splitDigits w a.bits).1,w,BoundedSchurWord.split_width w a.bits⟩

theorem keep_value (w : ℕ) (a : Word) (h : value a < 2^w) : value (keep w a) = value a := by
  have hh := BoundedSchurWord.split_decode w a.bits
  cases hn : BitArithmetic.decode (BoundedSchurWord.splitDigits w a.bits).2 with
  | zero =>
    rw [hn,mul_zero,add_zero] at hh
    exact hh.symm
  | succ n =>
    have hp : 2^w ≤ 2^w*BitArithmetic.decode (BoundedSchurWord.splitDigits w a.bits).2 := by
      rw [hn]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change BitArithmetic.decode a.bits < 2^w at h
    omega

structure Rotor where
  cosine : Word
  sine : Word

def cardinal (p : ℕ) : Rotor := ⟨zero,scale p⟩

/-- Apply one half-angle step to a cosine, using 2^p as the radicand
    multiplier since the decoding scale is 2^(p+1). -/
def step (p : ℕ) (c : Word) : Run Rotor :=
  let sum := MeteredBitRuntime.add (scale p) c
  let diff := MeteredBitRuntime.sub (scale p) c
  let rc := MeteredSquareRoot.sqrt (padLow p sum.value)
  let rs := MeteredSquareRoot.sqrt (padLow p diff.value.1)
  ⟨⟨keep (p+2) rc.value,keep (p+2) rs.value⟩,
    sum.work+diff.work+rc.work+rs.work+32*(p+2)⟩

def root (p : ℕ) : ℕ → Run Rotor
  | 0 => ⟨cardinal p,8*(p+2)⟩
  | t+1 =>
    let prev := root p t
    let out := step p prev.value.cosine
    ⟨out.value,prev.work+out.work+2⟩

def halfBound (p : ℕ) : ℕ := 8192*(p+2)^3

theorem step_bounded (p : ℕ) (c : Word) (hc : c.width ≤ p+2) :
    (step p c).work ≤ halfBound p := by
  let a := MeteredBitRuntime.add (scale p) c
  let b := MeteredBitRuntime.sub (scale p) c
  have hw : max (scale p).width c.width = p+2 := by
    rw [scale_width,max_eq_left hc]
  have hs : (padLow p a.value).width ≤ 2*(p+2) := by
    rw [MeteredSquareRoot.padLow_width,show a.value.width = _ from MeteredBitRuntime.add_width _ _,hw]
    omega
  have hd : (padLow p b.value.1).width ≤ 2*(p+2) := by
    rw [MeteredSquareRoot.padLow_width,show b.value.1.width = _ from MeteredBitRuntime.sub_width _ _,hw]
    omega
  have h₀ := MeteredSquareRoot.sqrt_bounded _ _ hs
  have h₁ := MeteredSquareRoot.sqrt_bounded _ _ hd
  change 16*(max (scale p).width c.width+1)+16*(max (scale p).width c.width+1)+
    (MeteredSquareRoot.sqrt (padLow p a.value)).work+
    (MeteredSquareRoot.sqrt (padLow p b.value.1)).work+32*(p+2) ≤ _
  rw [hw]
  unfold halfBound
  unfold MeteredSquareRoot.digitBound at h₀ h₁
  nlinarith

theorem root_width (p t : ℕ) :
    (root p t).value.cosine.width ≤ p+2 ∧ (root p t).value.sine.width = p+2 := by
  cases t with
  | zero => exact ⟨Nat.zero_le _,scale_width _⟩
  | succ t => exact ⟨le_rfl,rfl⟩

theorem root_bounded (p t : ℕ) : (root p t).work ≤ 8*(p+2)+t*(halfBound p+2) := by
  induction t with
  | zero => simp [root]
  | succ t ih =>
    have h := step_bounded p (root p t).value.cosine (root_width p t).1
    change (root p t).work+(step p (root p t).value.cosine).work+2 ≤ _
    rw [Nat.add_mul,one_mul]
    omega

noncomputable def angle (t : ℕ) : ℝ := (π/2)/(2 : ℝ)^t

theorem angle_succ (t : ℕ) : angle (t+1) = angle t/2 := by
  rw [angle,pow_succ,angle,div_mul_eq_div_div]

theorem angle_nonneg (t : ℕ) : 0 ≤ angle t := by unfold angle; positivity

theorem angle_bound (t : ℕ) : angle t ≤ π/2 := by
  unfold angle
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

/-- The integer radicands implement the two half-angle formulas. -/
theorem step_values (p : ℕ) (c : Word) (hc : value c ≤ value (scale p)) :
    value (step p c).value.cosine = Nat.sqrt (2^p*(2^(p+1)+value c)) ∧
    value (step p c).value.sine = Nat.sqrt (2^p*(2^(p+1)-value c)) := by
  have ha : value (MeteredBitRuntime.add (scale p) c).value = 2^(p+1)+value c := by
    change value (SizedBitRuntime.add (scale p) c) = _
    rw [add_value,scale_value]
  have hb : value (MeteredBitRuntime.sub (scale p) c).value.1 = 2^(p+1)-value c := by
    change value (SizedBitRuntime.sub (scale p) c).1 = _
    rw [sub_value _ _ hc,scale_value]
  let a := padLow p (MeteredBitRuntime.add (scale p) c).value
  let b := padLow p (MeteredBitRuntime.sub (scale p) c).value.1
  have hv₀ : value a = 2^p*(2^(p+1)+value c) := by dsimp only [a]; rw [MeteredSquareRoot.padLow_value,ha]
  have hv₁ : value b = 2^p*(2^(p+1)-value c) := by dsimp only [b]; rw [MeteredSquareRoot.padLow_value,hb]
  have hpow : 2^p*(2^(p+1)+2^(p+1)) = (2^(p+1))^2 := by rw [pow_succ 2 p]; ring
  have hq₀ : value a ≤ (2^(p+1))^2 := by
    rw [hv₀,← hpow]
    rw [scale_value] at hc
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)
  have hq₁ : value b ≤ value a := by
    rw [hv₀,hv₁]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
  have hs (x : Word) (h : value x ≤ (2^(p+1))^2) :
      value (keep (p+2) (MeteredSquareRoot.sqrt x).value) = (value x).sqrt := by
    have hh : (value x).sqrt ≤ 2^(p+1) :=
      (Nat.sqrt_le_sqrt h).trans_eq (by rw [pow_two,Nat.sqrt_eq])
    have hlt : 2^(p+1) < (2 : ℕ)^(p+2) := by
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    rw [keep_value _ _ (by rw [MeteredSquareRoot.sqrt_correct]; exact hh.trans_lt hlt),
      MeteredSquareRoot.sqrt_correct]
  change value (keep (p+2) (MeteredSquareRoot.sqrt a).value) = _ ∧
      value (keep (p+2) (MeteredSquareRoot.sqrt b).value) = _
  exact ⟨(hs a hq₀).trans (congrArg Nat.sqrt hv₀),(hs b (hq₁.trans hq₀)).trans (congrArg Nat.sqrt hv₁)⟩

/-- Real decoding uses the public number of fractional bits. -/
noncomputable def scaled (p : ℕ) (a : Word) : ℝ := (value a : ℝ)/(2 : ℝ)^(p+1)

/-- A restoring square root incurs less than one ulp under this decoding. -/
theorem normed_sqrt (p z : ℕ) :
    let s : ℝ := 2^(p+1)
    (z.sqrt : ℝ)/s ≤ √((z : ℝ)/s^2) ∧
      √((z : ℝ)/s^2) < (z.sqrt : ℝ)/s+1/s := by
  dsimp only
  let s : ℝ := 2^(p+1)
  have hs : 0 < s := by dsimp only [s]; positivity
  have he : √((z : ℝ)/s^2) = √(z : ℝ)/s := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  change (z.sqrt : ℝ)/s ≤ _ ∧ _ < (z.sqrt : ℝ)/s+1/s
  rw [he,← add_div]
  exact ⟨div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt hs.le,
    (div_lt_div_iff_of_pos_right hs).2 Real.real_sqrt_lt_nat_sqrt_succ⟩


/-- Decoding is monotone in the unsigned payload. -/
theorem scaled_nonneg (p : ℕ) (a : Word) : 0 ≤ scaled p a := by unfold scaled; positivity

/-- The decoded fixed-point value of the scale word is one. -/
theorem scaled_scale (p : ℕ) : scaled p (scale p) = 1 := by
  unfold scaled
  rw [scale_value,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

/-- Each component of the same bit step is rounded down by less than
    one unit at its working precision. -/
theorem step_interval (p : ℕ) (c : Word) (hc : value c ≤ value (scale p)) :
    let e : ℝ := 1/(2 : ℝ)^(p+1)
    let x := scaled p c
    let y := scaled p (step p c).value.cosine
    let z := scaled p (step p c).value.sine
    (y ≤ √((1+x)/2) ∧ √((1+x)/2) < y+e) ∧
      (z ≤ √((1-x)/2) ∧ √((1-x)/2) < z+e) := by
  dsimp only
  obtain ⟨h₀,h₁⟩ := step_values p c hc
  rw [scale_value] at hc
  have hscale : (2 : ℝ)^(p+1) = 2^p*2 := pow_succ _ _
  have hpos : (0 : ℝ) < (2 : ℝ)^p := by positivity
  unfold scaled
  rw [h₀,h₁]
  have hc₀ : ((2^p*(2^(p+1)+value c) : ℕ) : ℝ)/((2 : ℝ)^(p+1))^2 =
      (1+(value c : ℝ)/(2 : ℝ)^(p+1))/2 := by
    push_cast
    rw [hscale]
    field_simp
  have hc₁ : ((2^p*(2^(p+1)-value c) : ℕ) : ℝ)/((2 : ℝ)^(p+1))^2 =
      (1-(value c : ℝ)/(2 : ℝ)^(p+1))/2 := by
    push_cast [Nat.cast_sub hc]
    rw [hscale]
    field_simp
  have hcos := normed_sqrt p (2^p*(2^(p+1)+value c))
  have hsin := normed_sqrt p (2^p*(2^(p+1)-value c))
  dsimp only at hcos hsin
  rw [hc₀] at hcos
  rw [hc₁] at hsin
  exact ⟨hcos,hsin⟩

/-- The square-root half-angle map shrinks cosine perturbations by
    at least one half on the entire interval from zero to one. -/
theorem half_contract {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    √((1+b)/2)-√((1+a)/2) ≤ (b-a)/2 := by
  let x := √((1+a)/2)
  let y := √((1+b)/2)
  have hx : (1/2 : ℝ) ≤ x := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith
  have hy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have hx' : x^2 = (1+a)/2 := Real.sq_sqrt (by positivity)
  have hy' : y^2 = (1+b)/2 := Real.sq_sqrt (by linarith)
  have hr := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+x-1 by linarith)
  nlinarith only [hx',hy',hr]

/-- Exact cosine half angle in the dyadic range. -/
theorem cos_angle_succ (t : ℕ) :
    cos (angle (t+1)) = √((1+cos (angle t))/2) := by
  rw [angle_succ]
  exact Real.cos_half (by linarith [angle_nonneg t, pi_pos]) (by linarith [angle_bound t,pi_pos])

/-- Exact sine half angle in the dyadic range. -/
theorem sin_angle_succ (t : ℕ) :
    sin (angle (t+1)) = √((1-cos (angle t))/2) := by
  rw [angle_succ]
  exact Real.sin_half_eq_sqrt (angle_nonneg t) (by linarith [angle_bound t,pi_pos])

/-- All cosine words are lower enclosures within two units of the
    selected precision, uniformly in the lattice exponent. -/
theorem root_cosine (p t : ℕ) :
    let c := scaled p (root p t).value.cosine
    c ≤ cos (angle t) ∧ cos (angle t)-c ≤ 2/(2 : ℝ)^(p+1) := by
  induction t with
  | zero => simp [root,cardinal,scaled,zero,value,BitArithmetic.decode,angle]; positivity
  | succ t ih =>
    dsimp only at ih ⊢
    let old := (root p t).value.cosine
    have hle : scaled p old ≤ 1 := ih.1.trans (cos_le_one _)
    have hc : value old ≤ value (scale p) := by
      rw [scale_value]
      unfold scaled at hle
      have hh := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^(p+1))).1 hle
      rw [one_mul] at hh
      exact_mod_cast hh
    have h := (step_interval p old hc).1
    rw [cos_angle_succ]
    change scaled p (step p old).value.cosine ≤ _ ∧ _-scaled p (step p old).value.cosine ≤ _
    have hh : √((1+scaled p old)/2) ≤ √((1+cos (angle t))/2) :=
      Real.sqrt_le_sqrt (by linarith only [ih.1])
    refine ⟨h.1.trans hh,?_⟩
    have ht := half_contract (scaled_nonneg p old) ih.1
    have hd : (2 : ℝ)/(2 : ℝ)^(p+1) = 2*(1/(2 : ℝ)^(p+1)) := by ring
    rw [hd] at ih ⊢
    linarith only [ht,h.2,ih.2]

/-- The matching sine uses the complementary radicand. Its uniform
    allowance also covers the near-zero angles at fine grids. -/
theorem root_sine (p t : ℕ) :
    |scaled p (root p t).value.sine-sin (angle t)| ≤
      √(1/(2 : ℝ)^(p+1))+1/(2 : ℝ)^(p+1) := by
  cases t with
  | zero =>
    simp only [root,cardinal,scaled_scale,angle,pow_zero,div_one,sin_pi_div_two,sub_self,abs_zero]
    positivity
  | succ t =>
    let old := (root p t).value.cosine
    let c := scaled p old
    let u := √((1-c)/2)
    let v := √((1-cos (angle t))/2)
    have hh := root_cosine p t
    have hcle : c ≤ cos (angle t) := hh.1
    have hc₁ := hcle.trans (cos_le_one (angle t))
    have hc : value old ≤ value (scale p) := by
      rw [scale_value]
      change (value old : ℝ)/(2^(p+1)) ≤ 1 at hc₁
      have he := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^(p+1))).1 hc₁
      rw [one_mul] at he
      exact_mod_cast he
    obtain ⟨hl,hu⟩ := (step_interval p old hc).2
    have hvu : v ≤ u := Real.sqrt_le_sqrt (by dsimp only [c] at hcle ⊢; linarith)
    have hs : 0 ≤ u-v := sub_nonneg.mpr hvu
    have hvs : v^2 = (1-cos (angle t))/2 := Real.sq_sqrt (by linarith [cos_le_one (angle t)])
    have hus : u^2 = (1-c)/2 := Real.sq_sqrt (by linarith)
    have hs' : (u-v)^2 ≤ 1/(2 : ℝ)^(p+1) := by
      have hp := mul_nonneg (Real.sqrt_nonneg ((1-cos (angle t))/2)) hs
      have he : cos (angle t)-c ≤ 2/(2 : ℝ)^(p+1) := hh.2
      have hdiv : (2 : ℝ)/(2 : ℝ)^(p+1) = 2*(1/(2 : ℝ)^(p+1)) := by ring
      rw [hdiv] at he
      change 0 ≤ v*(u-v) at hp
      nlinarith only [hp,he,hvs,hus]
    have hsq := Real.sqrt_le_sqrt hs'
    rw [Real.sqrt_sq hs] at hsq
    rw [sin_angle_succ]
    change |scaled p (step p old).value.sine-v| ≤ _
    change scaled p (step p old).value.sine ≤ u at hl
    change u < scaled p (step p old).value.sine+1/(2 : ℝ)^(p+1) at hu
    have hz : 0 ≤ √(1/(2 : ℝ)^(p+1)) := Real.sqrt_nonneg _
    exact abs_le.mpr ⟨by linarith,by linarith⟩


/-- The stored sine never exceeds the encoded unit. -/
theorem root_sine_le (p t : ℕ) : value (root p t).value.sine ≤ value (scale p) := by
  cases t with
  | zero => exact le_rfl
  | succ t =>
    let c := (root p t).value.cosine
    have h := (root_cosine p t).1.trans (cos_le_one _)
    change (value c : ℝ)/(2 : ℝ)^(p+1) ≤ 1 at h
    have hc : value c ≤ value (scale p) := by
      rw [scale_value]
      have he := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^(p+1))).1 h
      rw [one_mul] at he
      exact_mod_cast he
    have hu := (step_values p c hc).2
    change value (step p c).value.sine ≤ value (scale p)
    rw [hu,scale_value]
    have hb : 2^p*(2^(p+1)-value c) ≤ (2^(p+1))^2 := by
      have h₀ := Nat.mul_le_mul_left (2^p) (Nat.sub_le (2^(p+1)) (value c))
      have h₁ : (2 : ℕ)^p*2^(p+1) ≤ (2^(p+1))^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      exact h₀.trans h₁
    exact (Nat.sqrt_le_sqrt hb).trans_eq (Nat.sqrt_eq' _)

end QuantumScientificComputing.WetDryQuantumInverseScale.DyadicHalfAngle
