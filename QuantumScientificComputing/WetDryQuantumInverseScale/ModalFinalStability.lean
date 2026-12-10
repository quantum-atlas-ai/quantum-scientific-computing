module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CheckedSchurStability
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalRankReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The final scalar circuit has an independent width and forward error
proof. The bit execution and the reference share the same integer
quotient, including its last unit of truncation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalFinalStability

open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)
open ModalRankReadout
open SegmentGenerator (addSlots addSlots_correct)
open CheckedSchurStability (magnitude)
open MeteredBitRuntime (Run)

theorem packed {w : ℕ} (x : SizedSignedRuntime.Word) (h : (evaluate x).natAbs < 2^w) :
    ∃ out, (BoundedSchurWord.pack w x).value = some out :=
  BoundedSchurWord.pack_exists w x (by rwa [← magnitude])

theorem add_fits {w : ℕ} (a b : Slot w) (h : (evaluate a.code+evaluate b.code).natAbs < 2^w) :
    ∃ out, (addSlots a b).value = some out ∧ evaluate out.code = evaluate a.code+evaluate b.code := by
  have he : evaluate (MeteredBitRuntime.Signed.add a.code b.code).value =
      evaluate a.code+evaluate b.code := by
    rw [MeteredBitRuntime.Signed.add_result,SizedSignedRuntime.add_correct]
  obtain ⟨z,hz⟩ := packed (w := w) _ (he.symm ▸ h)
  exact ⟨z,hz,addSlots_correct _ _ _ hz⟩

theorem mul_fits {w : ℕ} (a b : Slot w) (h : (evaluate a.code*evaluate b.code).natAbs < 2^w) :
    ∃ out, (ModalBitReadout.multiplySlots a b).value = some out ∧
      evaluate out.code = evaluate a.code*evaluate b.code := by
  have he : evaluate (MeteredBitRuntime.Signed.multiply a.code b.code).value =
      evaluate a.code*evaluate b.code := by
    rw [MeteredBitRuntime.Signed.multiply_result,SizedSignedRuntime.multiply_correct]
  obtain ⟨z,hz⟩ := packed (w := w) _ (he.symm ▸ h)
  exact ⟨z,hz,ModalBitReadout.multiplySlots_correct _ _ _ hz⟩

theorem sub_fits {w : ℕ} (a b : Slot w) (h : (evaluate a.code-evaluate b.code).natAbs < 2^w) :
    ∃ out, (subtract a b).value = some out ∧ evaluate out.code = evaluate a.code-evaluate b.code := by
  let neg : Slot w := ⟨SizedSignedRuntime.negate b.code,b.bounded⟩
  have hh : (evaluate a.code+evaluate neg.code).natAbs < 2^w := by
    change (evaluate a.code+evaluate (SizedSignedRuntime.negate b.code)).natAbs < _
    rw [SizedSignedRuntime.negate_correct,← sub_eq_add_neg]
    exact h
  obtain ⟨z,hz,_⟩ := add_fits a neg hh
  exact ⟨z,hz,subtract_correct _ _ _ hz⟩

theorem signedPositive_of_positive (x : SizedSignedRuntime.Word) (h : 0 < evaluate x) :
    signedPositive x = true := by
  have hs : x.negative = false := by
    cases ht : x.negative
    · rfl
    · simp only [evaluate,ht,ite_true] at h
      omega
  have hm : 0 < SizedBitRuntime.value x.magnitude := by
    simp only [evaluate,hs,Bool.false_eq_true,ite_false] at h
    exact_mod_cast h
  unfold signedPositive
  rw [hs,Bool.not_false,Bool.true_and]
  exact (SizedSignedRuntime.nonzero_correct _).2 hm

theorem div_fits {w : ℕ} (a b : Slot w) (hb : 0 < evaluate b.code)
    (h : (evaluate a.code/evaluate b.code).natAbs < 2^w) :
    ∃ out, (divideSlots a b).value = some out ∧ evaluate out.code = evaluate a.code/evaluate b.code := by
  have he : evaluate (MeteredBitRuntime.Signed.divide a.code b.code).value =
      evaluate a.code/evaluate b.code := by
    rw [MeteredBitRuntime.Signed.divide_result,SizedSignedRuntime.divide_correct _ _ hb]
  obtain ⟨z,hz⟩ := packed (w := w) _ (he.symm ▸ h)
  have hr : (divideSlots a b).value = some z := by
    unfold divideSlots
    rw [ite_eq_left (signedPositive_of_positive b.code hb)]
    exact hz
  exact ⟨z,hr,(divideSlots_correct _ _ _ hr).2⟩

theorem chain_eq {A B : Type} (r : Run (Option A)) (f : A → Run (Option B)) (a : A)
    (h : r.value = some a) : (chain r f).value = (f a).value := by
  simp only [chain,h]

/-- Sufficient integer headroom for the final ten paid operations.
    The external bound applies to the four emitted inputs and the scale. -/
theorem finish_exists {w : ℕ} (s β : Slot w) (a : ModalBitReadout.Output w) (L : ℤ)
    (hL : 1 ≤ L) (hs : 0 < evaluate s.code)
    (hden : 0 < evaluate β.code*(evaluate s.code+4*evaluate a.contactSum.code))
    (hscale : |evaluate s.code| ≤ L) (hβ : |evaluate β.code| ≤ L)
    (hJ : |evaluate a.drive.code| ≤ L) (hx : |evaluate a.mixed.code| ≤ L)
    (ha : |evaluate a.contactSum.code| ≤ L)
    (hcap : 16*L^3 < (2 : ℤ)^w) :
    ∃ out, (finish s β a).value = some out := by
  have hf (z : ℤ) (h : |z| ≤ 16*L^3) : z.natAbs < 2^w := by
    have hh : |z| < (2 : ℤ)^w := h.trans_lt hcap
    rw [Int.abs_eq_natAbs] at hh
    exact_mod_cast hh
  have hL₀ : 0 ≤ L := by omega
  have p₂ : L ≤ L^2 := by nlinarith only [mul_nonneg hL₀ (show 0 ≤ L-1 by omega)]
  have p₃ : L^2 ≤ L^3 := by nlinarith only [mul_nonneg (sq_nonneg L) (show 0 ≤ L-1 by omega)]
  have hL₃ : 0 ≤ L^3 := by positivity
  have hX₂ : |evaluate a.mixed.code*evaluate a.mixed.code| ≤ L^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx hx (abs_nonneg _) hL₀
  obtain ⟨x₂,hx₂,ex₂⟩ := mul_fits a.mixed a.mixed (hf _ (by linarith only [hX₂,p₃,hL₃]))
  have hx₂' : |evaluate x₂.code| ≤ L^2 := by rwa [ex₂]
  obtain ⟨x₄,hx₄,ex₄⟩ := add_fits x₂ x₂ (hf _ ((abs_add_le _ _).trans (by linarith only [hx₂',p₃,hL₃])))
  have hx₄' : |evaluate x₄.code| ≤ 2*L^2 := by
    rw [ex₄]
    exact (abs_add_le _ _).trans (by linarith only [hx₂'])
  obtain ⟨x₈,hx₈,ex₈⟩ := add_fits x₄ x₄ (hf _ ((abs_add_le _ _).trans (by linarith only [hx₄',p₃,hL₃])))
  have hx₈' : |evaluate x₈.code| ≤ 4*L^2 := by
    rw [ex₈]
    exact (abs_add_le _ _).trans (by linarith only [hx₄'])
  have hnum : |evaluate s.code*evaluate x₈.code| ≤ 4*L^3 := by
    rw [abs_mul]
    have h := mul_le_mul hscale hx₈' (abs_nonneg _) hL₀
    nlinarith only [h]
  obtain ⟨num,hnum',enum⟩ := mul_fits s x₈ (hf _ (by linarith only [hnum,hL₃]))
  obtain ⟨a₂,ha₂,ea₂⟩ := add_fits a.contactSum a.contactSum
    (hf _ ((abs_add_le _ _).trans (by linarith only [ha,p₂,p₃,hL₃])))
  have ha₂' : |evaluate a₂.code| ≤ 2*L := by
    rw [ea₂]
    exact (abs_add_le _ _).trans (by linarith only [ha])
  obtain ⟨a₄,ha₄,ea₄⟩ := add_fits a₂ a₂ (hf _ ((abs_add_le _ _).trans (by linarith only [ha₂',p₂,p₃,hL₃])))
  have ha₄' : |evaluate a₄.code| ≤ 4*L := by
    rw [ea₄]
    exact (abs_add_le _ _).trans (by linarith only [ha₂'])
  obtain ⟨shift,hshift,eshift⟩ := add_fits s a₄
    (hf _ ((abs_add_le _ _).trans (by linarith only [hscale,ha₄',p₂,p₃,hL₃])))
  have hshift' : |evaluate shift.code| ≤ 5*L := by
    rw [eshift]
    exact (abs_add_le _ _).trans (by linarith only [hscale,ha₄'])
  have hd : |evaluate β.code*evaluate shift.code| ≤ 5*L^2 := by
    rw [abs_mul]
    have h := mul_le_mul hβ hshift' (abs_nonneg _) hL₀
    nlinarith only [h]
  obtain ⟨den,hden',eden⟩ := mul_fits β shift (hf _ (by linarith only [hd,p₃,hL₃]))
  have hD : 0 < evaluate den.code := by
    rw [eden,eshift,ea₄,ea₂]
    convert hden using 1
    ring
  have hN : 0 ≤ evaluate num.code := by
    rw [enum,ex₈,ex₄,ex₂]
    have hv : evaluate s.code*((evaluate a.mixed.code*evaluate a.mixed.code+
      evaluate a.mixed.code*evaluate a.mixed.code)+
      (evaluate a.mixed.code*evaluate a.mixed.code+evaluate a.mixed.code*evaluate a.mixed.code)) =
      4*evaluate s.code*(evaluate a.mixed.code)^2 := by ring
    rw [hv]
    positivity
  have hq₀ : 0 ≤ evaluate num.code/evaluate den.code := Int.ediv_nonneg hN hD.le
  have hq₁ : evaluate num.code/evaluate den.code ≤ evaluate num.code := by
    have hmul := Int.ediv_mul_le (evaluate num.code) hD.ne'
    have hmul' := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ evaluate den.code by omega) hq₀
    linarith
  have hq : |evaluate num.code/evaluate den.code| ≤ 4*L^3 := by
    rw [abs_of_nonneg hq₀]
    exact hq₁.trans ((le_abs_self _).trans (by rwa [enum]))
  obtain ⟨gap,hgap,egap⟩ := div_fits num den hD (hf _ (by linarith only [hq,hL₃]))
  obtain ⟨mark,hmark,_⟩ := sub_fits a.drive gap (hf _ ((abs_sub _ _).trans (by
    rw [egap]
    linarith only [hJ,hq,p₂,p₃,hL₃])))
  refine ⟨(a.drive,mark),?_⟩
  unfold finish
  rw [chain_eq _ _ _ hx₂,chain_eq _ _ _ hx₄,chain_eq _ _ _ hx₈,chain_eq _ _ _ hnum',
    chain_eq _ _ _ ha₂,chain_eq _ _ _ ha₄,chain_eq _ _ _ hshift,chain_eq _ _ _ hden',
    chain_eq _ _ _ hgap,chain_eq _ _ _ hmark]


noncomputable section

def realCode (bits : ℕ) (z : ℤ) : ℝ := (z : ℝ)/(2 : ℝ)^bits

def rankValue (J X A B : ℝ) : ℝ := J-4*X^2/(B*(1+4*A))

/-- The real denominator is uniformly positive, including after
    perturbation of both the contact average and the drive eigenvalue. -/
theorem denominator_margin (a β a' β' ε : ℝ) (ha : 0 ≤ a) (hb : 2 ≤ β)
    (hε : ε ≤ 1/8) (ea : |a'-a| ≤ ε) (eb : |β'-β| ≤ ε) :
    1 ≤ β*(1+4*a) ∧ 1/2 ≤ β'*(1+4*a') := by
  have h₀ : 1 ≤ 1+4*a := by linarith
  have h₁ : 1/2 ≤ 1+4*a' := by linarith only [(abs_le.mp ea).1,ha,hε]
  have h₂ : 1 ≤ β' := by linarith only [(abs_le.mp eb).1,hb,hε]
  exact ⟨by simpa only [one_mul] using
    (mul_le_mul (show (1 : ℝ) ≤ β by linarith) h₀ zero_le_one (by linarith)),
    by simpa only [one_mul] using (mul_le_mul h₂ h₁ (by norm_num) (by linarith))⟩

/-- Perturbing the three actual modal quantities and beta produces a
    polynomial error bound on the physical rank-one readout. -/
theorem rank_stable (J X A B j x a b M ε : ℝ)
    (hm : 1 ≤ M) (he : 0 ≤ ε) (hε : ε ≤ 1/8)
    (hA : 0 ≤ A) (hB : 2 ≤ B) (hboundX : |X| ≤ M) (hboundA : |A| ≤ M) (hboundB : |B| ≤ M)
    (hj : |j-J| ≤ ε) (hx : |x-X| ≤ ε) (ha : |a-A| ≤ ε) (hb : |b-B| ≤ ε) :
    |rankValue j x a b-rankValue J X A B| ≤
      (1+3*(2*(M+1))+2*(2*(M+1))^2)*((8*M+9)*ε) := by
  obtain ⟨hd,hD⟩ := denominator_margin A B a b ε hA hB hε ha hb
  have hax : |a| ≤ M+1 := by
    have h := abs_add_le (a-A) A
    rw [sub_add_cancel] at h
    linarith only [h,ha,hboundA,hε]
  have hxx : |x| ≤ M+1 := by
    have h := abs_add_le (x-X) X
    rw [sub_add_cancel] at h
    linarith only [h,hx,hboundX,hε]
  have heq : b*(1+4*a)-B*(1+4*A) = (b-B)*(1+4*a)+4*B*(a-A) := by ring
  have hl : |1+4*a| ≤ 4*M+5 := by
    refine (abs_add_le 1 _).trans ?_
    rw [abs_mul,abs_one,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith
  have hdiff : |b*(1+4*a)-B*(1+4*A)| ≤ (8*M+9)*ε := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (b-B),abs_mul (4*B),abs_mul (4 : ℝ),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    have h₀ := mul_le_mul hb hl (abs_nonneg _) he
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hboundB (by norm_num : (0:ℝ) ≤ 4)) ha
      (abs_nonneg _) (by linarith)
    nlinarith only [h₀,h1,mul_nonneg he (show 0 ≤ 4 by norm_num)]
  let err := (8*M+9)*ε
  have hsmall : 2*ε ≤ err := by dsimp only [err]; nlinarith only [mul_nonneg he (show 0 ≤ 8*M+7 by linarith)]
  have hZ : |2*x-2*X| ≤ err := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hx (by norm_num)).trans hsmall
  have hEx : |2*X| ≤ 2*(M+1) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hAx : |2*x| ≤ 2*(M+1) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have h := RoundedSearch.schurEntry_error J (2*X) (2*X) (B*(1+4*A))
    j (2*x) (2*x) (b*(1+4*a)) (2*(M+1)) err (by linarith) (by linarith) hd hD hEx hAx
    (hj.trans (by linarith)) hZ hZ hdiff
  convert h using 2
  unfold rankValue RoundedSearch.schurEntry
  ring

/-- The decoded output differs from the calculated rank expression only
    by the final integer division. -/
theorem finish_rounds {w bits : ℕ} (n : ℕ) (hn : 0 < n)
    (s β : Slot w) (a : ModalBitReadout.Output w) (out : Slot w × Slot w)
    (hs : evaluate s.code = (n : ℤ)*(2 : ℤ)^bits)
    (h : (finish s β a).value = some out) :
    realCode bits (evaluate out.1.code) = realCode bits (evaluate a.drive.code) ∧
    |realCode bits (evaluate out.2.code)-
      rankValue (realCode bits (evaluate a.drive.code))
        (realCode bits (evaluate a.mixed.code))
        (realCode bits (evaluate a.contactSum.code)/(n : ℝ))
        (realCode bits (evaluate β.code))| ≤ 1/(2 : ℝ)^bits := by
  let N : ℤ := 4*evaluate s.code*evaluate a.mixed.code^2
  let D : ℤ := evaluate β.code*(evaluate s.code+4*evaluate a.contactSum.code)
  obtain ⟨hd,h₀,h₁⟩ := finish_correct s β a out h
  have hD : 0 < D := hd
  have he : ((N/D : ℤ) : ℝ) = ⌊(N : ℝ)/(D : ℝ)⌋ := by
    rw [Int.floor_div_cast_of_nonneg hD.le,Int.floor_intCast]
  have hf : (N : ℝ)/(D : ℝ)/(2 : ℝ)^bits =
      4*(realCode bits (evaluate a.mixed.code))^2/
        (realCode bits (evaluate β.code)*(1+4*(realCode bits (evaluate a.contactSum.code)/(n : ℝ)))) := by
    have hq : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hb : (evaluate β.code : ℝ) ≠ 0 := by
      intro hz
      have hh : evaluate β.code = 0 := by exact_mod_cast hz
      simp only [D,hh,zero_mul,lt_self_iff_false] at hD
    unfold realCode N D
    rw [hs]
    push_cast
    field_simp
  have hq : realCode bits (N/D) = RoundedSearch.truncate bits ((N : ℝ)/(D : ℝ)/(2 : ℝ)^bits) := by
    unfold realCode RoundedSearch.truncate
    rw [he,div_mul_cancel₀ _ (by positivity)]
  refine ⟨by rw [h₀],?_⟩
  change evaluate out.2.code = evaluate a.drive.code-N/D at h₁
  rw [h₁]
  unfold rankValue
  rw [← hf]
  have he' (x y : ℤ) : realCode bits (x-y) = realCode bits x-realCode bits y := by
    unfold realCode
    rw [Int.cast_sub,sub_div]
  rw [he',hq,show ∀ a b c : ℝ, a-b-(a-c) = -(b-c) by intros; ring,abs_neg]
  exact RoundedSearch.truncate_error _ _


/-- A relative error in the contact response changes the rank decrement
    by at most the same relative error divided by the remaining margin. -/
theorem relative_contact (J X A B a ρ : ℝ)
    (hA : 0 ≤ A) (hB : 0 < B) (hρ : 0 ≤ ρ) (hs : ρ < 1)
    (ha : |a-A| ≤ ρ*A) :
    |rankValue J X a B-rankValue J X A B| ≤
      (ρ/(1-ρ))*(4*X^2/(B*(1+4*A))) := by
  have hden : 0 < 1+4*A := by positivity
  have hleft : (1-ρ)*(1+4*A) ≤ 1+4*a := by
    nlinarith only [(abs_le.mp ha).1,hρ]
  have hapos : 0 < 1+4*a :=
    (mul_pos (sub_pos.mpr hs) hden).trans_le hleft
  have he : rankValue J X a B-rankValue J X A B =
      (4*X^2/(B*(1+4*A)))*(4*(a-A)/(1+4*a)) := by
    unfold rankValue
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*X^2/(B*(1+4*A))),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [abs_div,abs_of_pos hapos,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  apply (div_le_div_iff₀ hapos (sub_pos.mpr hs)).2
  have h₀ : 4*|a-A| ≤ ρ*(1+4*A) := by
    nlinarith only [ha,hρ]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hs.le)
  have h₂ := mul_le_mul_of_nonneg_right hleft hρ
  nlinarith only [h₁,h₂]

/-- A finite-bit and a bin approximation can be propagated separately.
    Only the small local bit error incurs its polynomial sensitivity
    factor. -/
theorem output_window {w bits : ℕ} (n : ℕ) (hn : 0 < n)
    (s β : Slot w) (a : ModalBitReadout.Output w) (out : Slot w × Slot w)
    (J X A B A' ε M ρ δ : ℝ)
    (hs : evaluate s.code = (n : ℤ)*(2 : ℤ)^bits) (h : (finish s β a).value = some out)
    (hm : 1 ≤ M) (he : 0 ≤ ε) (hε : ε ≤ 1/8)
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hB : 2 ≤ B)
    (hboundX : |X| ≤ M) (hboundA : |A'| ≤ M) (hboundB : |B| ≤ M)
    (hj : |realCode bits (evaluate a.drive.code)-J| ≤ ε)
    (hx : |realCode bits (evaluate a.mixed.code)-X| ≤ ε)
    (ha : |realCode bits (evaluate a.contactSum.code)/(n : ℝ)-A'| ≤ ε)
    (hb : |realCode bits (evaluate β.code)-B| ≤ ε)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hbin : |A'-A| ≤ ρ*A)
    (hbudget : 1/(2 : ℝ)^bits+(1+3*(2*(M+1))+2*(2*(M+1))^2)*((8*M+9)*ε)+
      (ρ/(1-ρ))*(4*X^2/(B*(1+4*A))) < δ) :
    |realCode bits (evaluate out.1.code)-J| < δ ∧
      |realCode bits (evaluate out.2.code)-rankValue J X A B| < δ := by
  let j := realCode bits (evaluate a.drive.code)
  let x := realCode bits (evaluate a.mixed.code)
  let ai := realCode bits (evaluate a.contactSum.code)/(n : ℝ)
  let b := realCode bits (evaluate β.code)
  obtain ⟨hJ,hr⟩ := finish_rounds n hn s β a out hs h
  have hh := rank_stable J X A' B j x ai b M ε hm he hε hA' hB hboundX hboundA hboundB
    hj hx ha hb
  have hg := relative_contact J X A B A' ρ hA (by linarith) hρ hρ' hbin
  constructor
  · rw [hJ]
    have h₀ : ε ≤ (1+3*(2*(M+1))+2*(2*(M+1))^2)*((8*M+9)*ε) := by
      have h₁ : 1 ≤ 1+3*(2*(M+1))+2*(2*(M+1))^2 := by nlinarith [sq_nonneg (2*(M+1))]
      have h₂ : ε ≤ (8*M+9)*ε := by
        nlinarith only [mul_nonneg he (show 0 ≤ 8*M+8 by linarith)]
      exact h₂.trans (le_mul_of_one_le_left (by positivity) h₁)
    have h₁ : 0 ≤ (ρ/(1-ρ))*(4*X^2/(B*(1+4*A))) := by positivity
    have h₂ : 0 ≤ (1 : ℝ)/(2 : ℝ)^bits := by positivity
    exact hj.trans_lt (by linarith only [h₀,h₁,h₂,hbudget])
  · have ht (a b c : ℝ) : |a-c| ≤ |a-b|+|b-c| := by
      rw [show a-c = (a-b)+(b-c) by ring]
      exact abs_add_le _ _
    exact ((ht _ (rankValue j x ai b) _).trans
      (add_le_add hr ((ht _ (rankValue J X A' B) _).trans (add_le_add hh hg)))).trans_lt
      (by linarith only [hbudget])


end

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalFinalStability
