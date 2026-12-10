module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseAccuracy
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalFinalStability
public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReplay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The unit-interval phase calculation succeeds for every public index.
Its intermediate quotients are bounded before the destination resize,
and saturation ensures that successive rounds use the same bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseTotal

open BoundedSchurWord (Slot)
open PublicFixedPoint PublicRotor
open SizedSignedRuntime (evaluate)
open ModalFinalStability (packed chain_eq)
open PublicSegmentSeed
open PublicGridCoefficients (precision precision_fits)
open SegmentGenerator (addSlots)
open GeneratedModalReplay (shift_eval)
open MeteredBitRuntime (Run)

def unitBound {w : ℕ} (s : ℤ) (a : PublicRotor.Pair w) : Prop :=
  |evaluate a.cosine.code| ≤ s ∧ |evaluate a.sine.code| ≤ s

/-- A fixed-point product can always write its result when the exact
    floor fits the slot. -/
theorem product_fits {w : ℕ} (p : ℕ) (a b : Slot w)
    (fit : ((evaluate a.code*evaluate b.code)/(2 : ℤ)^(p+1)).natAbs < 2^w) :
    ∃ out, (fixedProduct p a b).value = some out := by
  let d : SizedSignedRuntime.Word := ⟨false,DyadicHalfAngle.scale p⟩
  have hs : evaluate d = (2 : ℤ)^(p+1) := by
    change ((SizedBitRuntime.value (DyadicHalfAngle.scale p) : ℕ) : ℤ) = _
    rw [DyadicHalfAngle.scale_value,Nat.cast_pow,Nat.cast_ofNat]
  have hd : 0 < evaluate d := by rw [hs]; positivity
  let pr := MeteredBitRuntime.Signed.multiply a.code b.code
  let q := MeteredBitRuntime.Signed.divide pr.value d
  have hq : evaluate q.value = (evaluate a.code*evaluate b.code)/(2 : ℤ)^(p+1) := by
    dsimp only [q,pr]
    rw [MeteredBitRuntime.Signed.divide_result,SizedSignedRuntime.divide_correct _ _ hd,
      MeteredBitRuntime.Signed.multiply_result,SizedSignedRuntime.multiply_correct,hs]
  exact packed (w := w) q.value (hq.symm ▸ fit)

/-- Euclidean division by a positive encoded scale preserves the unit
    bound on products of any two signed unit words. -/
theorem floor_unit (a b s : ℤ) (hs : 0 < s) (ha : |a| ≤ s) (hb : |b| ≤ s) :
    |a*b/s| ≤ s := by
  have h := mul_le_mul ha hb (abs_nonneg _) hs.le
  rw [← abs_mul] at h
  have ⟨h₀,h₁⟩ := abs_le.mp h
  apply abs_le.mpr
  refine ⟨(Int.le_ediv_iff_mul_le hs).2 (by linarith),?_⟩
  have h_s : a*b < (s+1)*s := by nlinarith only [h₁,hs]
  have h_q := (Int.ediv_lt_iff_lt_mul hs).2 h_s
  omega

/-- Unit products succeed with the public fractional bits. -/
theorem product_unit_exists {w : ℕ} (p : ℕ) (a b : Slot w)
    (hp : p+2 ≤ w)
    (ha : |evaluate a.code| ≤ (2 : ℤ)^(p+1))
    (hb : |evaluate b.code| ≤ (2 : ℤ)^(p+1)) :
    ∃ out, (fixedProduct p a b).value = some out := by
  apply product_fits
  have h := floor_unit (evaluate a.code) (evaluate b.code) (2^(p+1)) (by positivity) ha hb
  rw [Int.abs_eq_natAbs] at h
  have h' : ((evaluate a.code*evaluate b.code)/(2 : ℤ)^(p+1)).natAbs ≤ 2^(p+1) := by exact_mod_cast h
  exact h'.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- The clipping path produces a signed unit word no matter which of
    the signed addition's carries was used. -/
theorem addClip_unit {w : ℕ} (scale a b : Slot w) :
    |evaluate (addAndClip scale a b).value.code| ≤ (SizedBitRuntime.value scale.code.magnitude : ℤ) := by
  change |evaluate (clipUnit scale (MeteredBitRuntime.Signed.add a.code b.code).value).value.code| ≤ _
  rw [clip_eval]
  split <;> simp only [abs_neg,abs_of_nonneg (Int.natCast_nonneg _),Int.ofNat_le] <;>
    exact min_le_right _ _

/-- A successful clipped rotation exists for all unit operands. -/
theorem multiply_exists {w : ℕ} (p : ℕ) (scale : Slot w) (a b : PublicRotor.Pair w)
    (hp : p+2 ≤ w)
    (hscale : (SizedBitRuntime.value scale.code.magnitude : ℤ) = 2^(p+1))
    (ha : unitBound (2^(p+1)) a) (hb : unitBound (2^(p+1)) b) :
    ∃ out, (multiply p scale a b).value = some out ∧ unitBound (2^(p+1)) out := by
  obtain ⟨cc,hcc⟩ := product_unit_exists p _ _ hp ha.1 hb.1
  obtain ⟨ss,hss⟩ := product_unit_exists p _ _ hp ha.2 hb.2
  obtain ⟨cs,hcs⟩ := product_unit_exists p _ _ hp ha.1 hb.2
  obtain ⟨sc,hsc⟩ := product_unit_exists p _ _ hp ha.2 hb.1
  let out : PublicRotor.Pair w := ⟨(addAndClip scale cc (negate ss)).value,(addAndClip scale cs sc).value⟩
  refine ⟨out,?_,?_⟩
  · unfold multiply
    rw [chain_eq _ _ _ hcc,chain_eq _ _ _ hss,chain_eq _ _ _ hcs,chain_eq _ _ _ hsc]
  · unfold unitBound out
    rw [← hscale]
    exact ⟨addClip_unit _ _ _,addClip_unit _ _ _⟩

/-- The entire public binary phase program returns both words and
    preserves their unit bounds. -/
theorem power_exists {w : ℕ} (p : ℕ) (scale : Slot w) (base : PublicRotor.Pair w)
    (hp : p+2 ≤ w) (hs : evaluate scale.code = 2^(p+1))
    (hscale : (SizedBitRuntime.value scale.code.magnitude : ℤ) = 2^(p+1))
    (hb : unitBound (2^(p+1)) base) (fuel j : ℕ) :
    ∃ out, (power p scale base fuel j).value = some out ∧ unitBound (2^(p+1)) out := by
  induction fuel generalizing j with
  | zero =>
    have hp : (0 : ℤ) ≤ 2^(p+1) := by positivity
    refine ⟨unit scale,rfl,?_⟩
    change |evaluate scale.code| ≤ _ ∧ |evaluate (BoundedSchurWord.zero w).code| ≤ _
    rw [hs,abs_of_nonneg hp]
    exact ⟨le_rfl,by change |(0 : ℤ)| ≤ _; simpa only [abs_zero] using hp⟩
  | succ fuel ih =>
    obtain ⟨a,ha,ha'⟩ := ih (j/2)
    obtain ⟨sq,hsq,hsq'⟩ := multiply_exists p scale a a hp hscale ha' ha'
    rw [power,chain_eq _ _ _ ha,chain_eq _ _ _ hsq]
    by_cases h : j%2=0
    · rw [ite_eq_left h]
      exact ⟨sq,rfl,hsq'⟩
    · rw [ite_eq_right h]
      exact multiply_exists p scale base sq hp hscale hb hsq'

/-- The global setup's scale is exact and its basis lies in the unit box. -/
theorem setup_unit (k : ℕ) :
    evaluate (setup k).value.one.code = (2 : ℤ)^(precision k+1) ∧
    (SizedBitRuntime.value (setup k).value.one.code.magnitude : ℤ) = (2 : ℤ)^(precision k+1) ∧
    unitBound (2^(precision k+1)) (setup k).value.basis := by
  let p := precision k
  let d := k-2
  have he : (SizedBitRuntime.value (DyadicHalfAngle.scale p) : ℤ) = 2^(p+1) := by
    rw [DyadicHalfAngle.scale_value,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨he,he,?_⟩
  have hc := (DyadicHalfAngle.root_cosine p d).1.trans (Real.cos_le_one _)
  have hpos : 0 < (2 : ℝ)^(p+1) := by positivity
  have hc' := (div_le_iff₀ hpos).1 hc
  rw [one_mul] at hc'
  have hc'' : (SizedBitRuntime.value (DyadicHalfAngle.root p d).value.cosine : ℤ) ≤ 2^(p+1) := by
    exact_mod_cast hc'
  have hsin := DyadicHalfAngle.root_sine_le p d
  rw [DyadicHalfAngle.scale_value] at hsin
  have hs : (SizedBitRuntime.value (DyadicHalfAngle.root p d).value.sine : ℤ) ≤ 2^(p+1) := by
    exact_mod_cast hsin
  change |(SizedBitRuntime.value (DyadicHalfAngle.root p d).value.cosine : ℤ)| ≤ _ ∧
    |(SizedBitRuntime.value (DyadicHalfAngle.root p d).value.sine : ℤ)| ≤ _
  simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using And.intro hc'' hs

/-- Every use of the public phase in generation returns a bounded pair. -/
theorem phase_exists (k : ℕ) (j : ZMod (2^k)) :
    ∃ a, (phase k (setup k).value j).value = some a ∧ unitBound (2^(precision k+1)) a := by
  obtain ⟨h₀,h₁,h₂⟩ := setup_unit k
  exact power_exists _ _ _ (precision_fits k) h₀ h₁ h₂ k j.val


/-- A fitting binary shift cannot overflow, regardless of spare padding
    in the operand supplied by the phase computation. -/
theorem shift_exists {w : ℕ} (b : ℕ) (a : Slot w)
    (h : ((2 : ℤ)^b*evaluate a.code).natAbs < 2^w) :
    ∃ out, (PublicGridCoefficients.shiftRun b a).value = some out ∧
      evaluate out.code = (2 : ℤ)^b*evaluate a.code := by
  let q : SizedSignedRuntime.Word :=
    ⟨a.code.negative,MeteredSquareRoot.padLow b a.code.magnitude⟩
  have hq : evaluate q = (2 : ℤ)^b*evaluate a.code := by
    dsimp only [q,evaluate]
    rw [MeteredSquareRoot.padLow_value]
    push_cast
    split <;> ring
  obtain ⟨out,ho⟩ := packed (w := w) q (hq.symm ▸ h)
  exact ⟨out,ho,shift_eval b a out ho⟩

open PublicSegmentSchedule (width)
open ModalFinalStability (add_fits)

private theorem capacity (k : ℕ) :
    precision k+1+(2*k+4) < width k := by
  unfold precision width
  have h : 0 < (k+2)^2 := by positivity
  have hh : k+2 ≤ (k+2)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem bounded_power (k u : ℕ) (h : u ≤ precision k+1+(2*k+4)) :
    (2 : ℤ)^u < (2 : ℤ)^(width k) :=
  pow_lt_pow_right₀ (by norm_num) (h.trans_lt (capacity k))

private theorem fits_int (w : ℕ) (x : ℤ) (h : |x| < (2 : ℤ)^w) :
    x.natAbs < (2 : ℕ)^w := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The public expression 2 - 2 cos always succeeds and the emitted
    vertical symbol uses the exact fixed-scale subtraction. -/
theorem symbol_exists (k : ℕ) (j : ZMod (2^k)) :
    ∃ out, (symbol k (setup k).value j).value = some out ∧
      0 ≤ evaluate out.code ∧ evaluate out.code ≤ (2 : ℤ)^(precision k+3) ∧
      (j ≠ 0 → ∃ a, (phase k (setup k).value j).value = some a ∧
        evaluate out.code = 2*(2 : ℤ)^(precision k+1)-2*evaluate a.cosine.code) := by
  by_cases hz : j=0
  · rw [symbol,ite_eq_left hz]
    refine ⟨BoundedSchurWord.zero _,rfl,?_⟩
    exact ⟨le_rfl,by change (0 : ℤ) ≤ _; positivity,fun h => (h hz).elim⟩
  obtain ⟨a,ha,hunit⟩ := phase_exists k j
  let d : ℤ := 2^(precision k+1)
  have hab := abs_le.mp hunit.1
  have hshift : |2*evaluate a.cosine.code| ≤ (2 : ℤ)^(precision k+2) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2),show precision k+2=precision k+1+1 by omega,pow_succ,
      mul_comm d]
    exact mul_le_mul_of_nonneg_left hunit.1 (by norm_num)
  have hfit : ((2 : ℤ)^1*evaluate a.cosine.code).natAbs < 2^width k := by
    have hg : |(2 : ℤ)^1*evaluate a.cosine.code| ≤ (2 : ℤ)^(precision k+2) := by
      simpa only [pow_one] using hshift
    exact fits_int _ _ (hg.trans_lt (bounded_power k _ (by omega)))
  obtain ⟨c,hc,ec⟩ := shift_exists 1 a.cosine hfit
  rw [pow_one] at ec
  have htw : evaluate (PublicGridCoefficients.literal k 2).code = 2*d := by
    apply GeneratedModalReplay.literal_eval
    have h : (2 : ℕ)*2^(precision k+1) = 2^(precision k+2) := by
      calc
        2*2^(precision k+1) = (2 : ℕ)^(precision k+1)*2 := Nat.mul_comm _ _
        _ = 2^(precision k+1+1) := (pow_succ _ _).symm
        _ = _ := rfl
    change 2*2^(precision k+1) < _
    rw [h]
    exact Nat.pow_lt_pow_right (by decide) (by have := capacity k; omega)
  have hdif : 0 ≤ 2*d-2*evaluate a.cosine.code ∧
      2*d-2*evaluate a.cosine.code ≤ (2 : ℤ)^(precision k+3) := by
    have hp : (2 : ℤ)^(precision k+3) = 4*d := by
      rw [show precision k+3=precision k+1+2 by omega,pow_add]
      norm_num [d,mul_comm]
    rw [hp]
    exact ⟨by linarith only [hab.2],by linarith only [hab.1]⟩
  have hx : evaluate (PublicGridCoefficients.literal k 2).code+evaluate (negate c).code =
      2*d-2*evaluate a.cosine.code := by
    unfold negate
    simp only [SizedSignedRuntime.negate_correct,htw,ec]
    ring
  obtain ⟨out,ho,eo⟩ := add_fits (PublicGridCoefficients.literal k 2) (negate c)
    (fits_int _ _ (by rw [hx,abs_of_nonneg hdif.1]; exact hdif.2.trans_lt (bounded_power k _ (by omega))))
  refine ⟨out,?_,?_⟩
  · unfold symbol
    rw [ite_eq_right hz,chain_eq _ _ _ ha,chain_eq _ _ _ hc,
      chain_eq _ _ _ (show (PublicGridCoefficients.literalRun k 2).value =
        some (PublicGridCoefficients.literal k 2) by rfl)]
    exact ho
  · rw [eo,hx]
    exact ⟨hdif.1,hdif.2,fun _ => ⟨a,ha,rfl⟩⟩

/-- The grid scale and the input eigenvalue are generated without any
    supplied word from the caller. -/
theorem scaling_exists (k : ℕ) :
    ∃ (ν β s : Code k),
      (symbol k (setup k).value 1).value = some ν ∧
      (PublicGridCoefficients.shiftRun (2*k) ν).value = some β ∧
      (PublicGridCoefficients.shiftRun k (setup k).value.one).value = some s ∧
      evaluate β.code = 2^(2*k)*evaluate ν.code ∧
      evaluate s.code = (2 : ℤ)^k*2^(precision k+1) := by
  obtain ⟨ν,hν,hpos,hbound,_⟩ := symbol_exists k 1
  have hβ : |(2 : ℤ)^(2*k)*evaluate ν.code| ≤ (2 : ℤ)^(precision k+1+(2*k+2)) := by
    rw [abs_of_nonneg (by positivity),show precision k+1+(2*k+2) = 2*k+(precision k+3) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  obtain ⟨β,hb,eb⟩ := shift_exists (2*k) ν
    (fits_int _ _ (hβ.trans_lt (bounded_power k _ (by omega))))
  have h₀ := (setup_unit k).1
  have hS : |(2 : ℤ)^k*evaluate (setup k).value.one.code| = (2 : ℤ)^(k+(precision k+1)) := by
    rw [h₀,← pow_add,abs_of_nonneg (by positivity)]
  obtain ⟨s,hs,es⟩ := shift_exists k (setup k).value.one
    (fits_int _ _ (by rw [hS]; exact bounded_power k _ (by omega)))
  rw [h₀] at es
  exact ⟨ν,β,s,hν,hb,hs,eb,es⟩


/-- If the inputs fit a symmetric envelope, a unit or larger divisor
    never increases the magnitude of their product in the floor step. -/
theorem quotient_bound (x d L : ℤ) (hd : 1 ≤ d) (hL : 0 ≤ L) (hx : |x| ≤ L) :
    |x/d| ≤ L := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hd' : 0 < d := by omega
  have hp := mul_le_mul_of_nonneg_left hd hL
  have hl' : (-L)*d ≤ x := by linarith
  have hu' : x < (L+1)*d := by linarith [Int.add_mul L 1 d]
  exact abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hd').2 hl',
    Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hd').2 hu')⟩

/-- A uniform mantissa headroom criterion for any rounded coefficient
    multiplication in the public table and rotation code. -/
theorem fixed_fits {w : ℕ} (p : ℕ) (a b : Slot w) (L R : ℤ)
    (ha : |evaluate a.code| ≤ L) (hb : |evaluate b.code| ≤ R)
    (hr : 0 ≤ R) (hl : 0 ≤ L) (h : L*R < (2 : ℤ)^w) :
    ∃ out, (fixedProduct p a b).value = some out ∧ |evaluate out.code| ≤ L*R := by
  have hprod : |evaluate a.code*evaluate b.code| ≤ L*R := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hl
  have hdiv := quotient_bound (evaluate a.code*evaluate b.code) (2^(p+1)) (L*R)
    (one_le_pow₀ (by norm_num)) (mul_nonneg hl hr) hprod
  obtain ⟨out,ho⟩ := product_fits p a b (fits_int _ _ (hdiv.trans_lt h))
  exact ⟨out,ho,(product_eval _ _ _ _ ho) ▸ hdiv⟩


noncomputable section

open CylinderFourier (verticalSymbol symbol_formula)
open Real

def phaseAllowance (k : ℕ) : ℝ :=
  (16 : ℝ)^k*(GeneratedPhaseAccuracy.initialError (precision k)+1/(2 : ℝ)^(precision k+1))

/-- The executable vertical symbol approximates the actual Laplacian
    mode on the dyadic grid. The zero mode is exact. -/
theorem symbol_accuracy (k : ℕ) (hk : 2 ≤ k) (j : ZMod (2^k)) (out : Code k)
    (h : (symbol k (setup k).value j).value = some out) :
    |number (precision k) out-verticalSymbol j| ≤ 2*phaseAllowance k := by
  obtain ⟨v,hv,_,_,he⟩ := symbol_exists k j
  rw [h] at hv
  have hvv := Option.some.inj hv
  subst v
  rcases eq_or_ne j 0 with rfl | hj
  · have h' : BoundedSchurWord.zero (width k) = out := by
      simpa [symbol,skip] using h
    rw [← h',PhysicalModalLoads.zero_symbol]
    have hz : number (precision k) (BoundedSchurWord.zero (width k)) = 0 := by
      unfold number
      have hz' : evaluate (BoundedSchurWord.zero (width k)).code = 0 := rfl
      rw [hz',Int.cast_zero,zero_div]
    rw [hz,sub_zero,abs_zero]
    unfold phaseAllowance GeneratedPhaseAccuracy.initialError
    positivity
  · obtain ⟨a,ha,hd⟩ := he hj
    have hphase := (GeneratedPhaseAccuracy.phase_error k hk j a ha).1
    have heq : number (precision k) out = 2-2*number (precision k) a.cosine := by
      unfold number
      rw [hd]
      push_cast
      field_simp
    rw [heq,symbol_formula,Nat.cast_pow,Nat.cast_ofNat]
    let θ : ℝ := π*(j.val : ℝ)/(2 : ℝ)^k
    have hθ : (j.val : ℝ)*(2*π/(2 : ℝ)^k) = 2*θ := by unfold θ; ring
    rw [hθ] at hphase
    have he' : 2-2*number (precision k) a.cosine-4*(sin θ)^2 =
        -2*(number (precision k) a.cosine-cos (2*θ)) := by
      rw [cos_two_mul]
      nlinarith only [sin_sq_add_cos_sq θ]
    change |2-2*number (precision k) a.cosine-4*(sin θ)^2| ≤ _
    rw [he',abs_mul,abs_of_neg (by norm_num : (-2 : ℝ)<0),neg_neg]
    exact mul_le_mul_of_nonneg_left hphase (by norm_num)

/-- The first vertical symbol yields the actual drive eigenvalue,
    with the error scaled by the same factor n² as the stencil. -/
theorem beta_accuracy (k : ℕ) (hk : 2 ≤ k) (ν β : Code k)
    (hν : (symbol k (setup k).value 1).value = some ν)
    (hβ : (PublicGridCoefficients.shiftRun (2*k) ν).value = some β) :
    |number (precision k) β-PhysicalModalLoads.driveEigenvalue (2^k)| ≤
      2*(2 : ℝ)^(2*k)*phaseAllowance k := by
  have hn : (2 : ℕ)^k ≠ 1 := by
    have hn' := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ k by omega)
    omega
  have he : PhysicalModalLoads.driveEigenvalue (2^k) =
      (2 : ℝ)^(2*k)*verticalSymbol (1 : ZMod (2^k)) := by
    rw [PhysicalModalLoads.driveEigenvalue,symbol_formula,ZMod.val_one'' hn,Nat.cast_one,
      mul_one,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    rw [Nat.mul_comm]
    ring
  have hβ' : number (precision k) β = (2 : ℝ)^(2*k)*number (precision k) ν := by
    unfold number
    rw [shift_eval _ _ _ hβ,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_div_assoc]
  have hp : 0 ≤ (2 : ℝ)^(2*k) := by positivity
  rw [he,hβ',← mul_sub,abs_mul,abs_of_nonneg hp]
  simpa only [mul_assoc,mul_left_comm] using
    mul_le_mul_of_nonneg_left (symbol_accuracy k hk 1 ν hν) hp


/-- For every frequency, the initializer constructs the actual mode
    consumed by the strip solver with the verified Laplacian-symbol error. -/
theorem mode_exists (k : ℕ) (hk : 2 ≤ k) (β : Code k) (j : ZMod (2^k)) :
    ∃ m : Mode k, (makeMode k (setup k).value β j).value = some m ∧
      m.global = (setup k).value ∧ m.j=j ∧ m.beta=β ∧
      |number (precision k) m.symbol-verticalSymbol j| ≤ 2*phaseAllowance k := by
  obtain ⟨ν,hν,_,_,_⟩ := symbol_exists k j
  refine ⟨⟨(setup k).value,j,ν,β⟩,?_,rfl,rfl,rfl,symbol_accuracy k hk j ν hν⟩
  simp only [makeMode,hν,Option.map_some]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseTotal
