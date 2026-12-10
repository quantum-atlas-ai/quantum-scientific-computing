module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRotationStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

A uniform error allowance for the actual six-pivot merge and two-pass
rotation. Both costs depend on the precision and the dependency depth
of the public circuit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentErrorBudget

open SchurTrace (growth)
open CheckedSchurStability (Margin)
open SegmentRotationStability (rotationError)
open PublicGridCoefficients (precision)
open PublicSegmentSchedule (width)

noncomputable section

/-- The real input envelope grows only as a fixed power of grid size. -/
def entryBound (k : ℕ) : ℝ := (2 : ℝ)^(8*(k+2))

/-- The prescribed root-phase and initial entry error budget. -/
def seedError (k : ℕ) : ℝ := 1/(2 : ℝ)^(1024*(k+2)^2)

/-- One dependency level multiplies the available error by an amount
    that covers the six-pivot merge and the two-pass rotation. -/
def errorAt (k d : ℕ) : ℝ := (2 : ℝ)^(128*(k+2)*d)*seedError k

/-- The error allowance is positive. -/
theorem error_pos (k d : ℕ) : 0 < errorAt k d := by unfold errorAt seedError; positivity

/-- The input error fits every dependency level. -/
theorem seed_le (k d : ℕ) : seedError k ≤ errorAt k d := by
  unfold errorAt seedError
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- The tracked error is monotone in the depth actually used. -/
theorem error_mono (k : ℕ) {d e : ℕ} (h : d ≤ e) :
    errorAt k d ≤ errorAt k e := by
  unfold errorAt seedError
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h)) (by positivity)

/-- A single merge or rotation advances the same public level. -/
theorem error_succ (k d : ℕ) : errorAt k (d+1) = (2 : ℝ)^(128*(k+2))*errorAt k d := by
  unfold errorAt
  rw [Nat.mul_succ,pow_add]
  ring

private theorem growth_le (k : ℕ) (M : ℝ) (hm : 1 ≤ M) (hx : M ≤ entryBound k) :
    growth M ≤ (2 : ℝ)^(16*(k+2)+4) := by
  have ht : growth M ≤ 16*M^2 := by
    unfold growth
    nlinarith only [hm,sq_nonneg (M-1)]
  have hsq := pow_le_pow_left₀ (show 0 ≤ M by positivity) hx 2
  unfold entryBound at hsq
  refine ht.trans ((mul_le_mul_of_nonneg_left hsq (by norm_num)).trans_eq ?_)
  rw [← pow_mul,show 8*(k+2)*2 = 16*(k+2) by omega,pow_add]
  norm_num
  ring

/-- If both children are accurate at the same depth, the full six-pivot
    bound fits the next depth with room for seam and roundoff errors. -/
theorem merge_budget (k bits d : ℕ) (M : ℝ) (hm : 1 ≤ M) (hx : M ≤ entryBound k)
    (hu : 1/(2 : ℝ)^bits ≤ seedError k) :
    Margin bits M (errorAt k d+errorAt k d+seedError k) 6 ≤ errorAt k (d+1) := by
  have hg := pow_le_pow_left₀ (show 0 ≤ growth M by unfold growth; positivity)
    (growth_le k M hm hx) 6
  rw [← pow_mul] at hg
  have hin := seed_le k d
  have hpos := (error_pos k d).le
  have hw : 0 ≤ errorAt k d+errorAt k d+seedError k+1/(2 : ℝ)^bits := by
    unfold errorAt seedError
    positivity
  have hsum : errorAt k d+errorAt k d+seedError k+1/(2 : ℝ)^bits ≤ 4*errorAt k d := by
    linarith only [hin,hu]
  rw [error_succ]
  unfold Margin
  apply (mul_le_mul hg hsum hw (by positivity)).trans
  rw [← mul_assoc,show (4 : ℝ) = (2 : ℝ)^2 by norm_num,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hpos

/-- The two actual rotation passes use the same level increment as the
    merge. The second pass has twice the exact-row envelope. -/
theorem rotation_budget (k d : ℕ) (M : ℝ) (hm : 1 ≤ M) (hx : M ≤ entryBound k)
    (hu : 1/(2 : ℝ)^(precision k+1) ≤ seedError k) :
    rotationError k (rotationError k (errorAt k d) (seedError k) M) (seedError k) (2*M) ≤
      errorAt k (d+1) := by
  have he := seed_le k d
  have ep := (error_pos k d).le
  have hm₀ : 0 ≤ M := hm.trans' zero_le_one
  have hp := mul_le_mul_of_nonneg_right he hm₀
  have hr := mul_le_mul_of_nonneg_right hm ep
  have ht : rotationError k (rotationError k (errorAt k d) (seedError k) M) (seedError k) (2*M) ≤
      32*M*errorAt k d := by
    unfold rotationError
    nlinarith only [ep,he,hr,hp,hu]
  have hb : 32*M ≤ (2 : ℝ)^(128*(k+2)) := by
    calc
      32*M ≤ 32*entryBound k := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = (2 : ℝ)^(5+8*(k+2)) := by unfold entryBound; rw [pow_add]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [error_succ]
  exact ht.trans (mul_le_mul_of_nonneg_right hb ep)

/-- Every required exact Schur level permits the integer pivot test.
    The same exponential precision also leaves margin for the final
    contact sum and quotient. -/
theorem small_at_public_depth (k d : ℕ) (hd : d ≤ 3*k+6) :
    errorAt k d ≤ 1/(2 : ℝ)^(640*(k+2)^2) := by
  let v := k+2
  have hh : d ≤ 3*v := by dsimp [v]; omega
  have hx : 128*v*d ≤ 384*v^2 := by
    have hp := Nat.mul_le_mul_left (128*v) hh
    convert hp using 1
    ring
  have h₀ : 0 < (2 : ℝ)^(1024*v^2) := by positivity
  have h₁ : 0 < (2 : ℝ)^(640*v^2) := by positivity
  have hadd : 640*v^2+384*v^2 = 1024*v^2 := by ring
  unfold errorAt seedError
  change (2 : ℝ)^(128*v*d)*(1/(2 : ℝ)^(1024*v^2)) ≤ 1/(2 : ℝ)^(640*v^2)
  rw [← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ h₀ h₁).2
  rw [one_mul,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  omega

/-- The public depth bound is small enough for every checked pivot. -/
theorem pivot_margin (k d : ℕ) (hd : d ≤ 3*k+6) : errorAt k d ≤ 1/2 := by
  apply (small_at_public_depth k d hd).trans
  have hk : 1 ≤ 640*(k+2)^2 := by
    have h : 0 < (k+2)^2 := by positivity
    omega
  apply one_div_le_one_div_of_le (by norm_num)
  simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)

/-- The real phase and arithmetic errors leave a separate allowance
    for scaling the cubic stencil and the drive eigenvalue. -/
theorem square_root_precision (k : ℕ) :
    let q := (k+2)^2
    let t : ℝ := 1/(2 : ℝ)^(2048*q)
    let u : ℝ := 1/(2 : ℝ)^(precision k+1)
    Real.sqrt u ≤ t ∧ u ≤ t := by
  let q := (k+2)^2
  let t : ℝ := 1/(2 : ℝ)^(2048*q)
  let u : ℝ := 1/(2 : ℝ)^(precision k+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hqu : u ≤ 1/(2 : ℝ)^(4096*q) := by
    unfold u precision
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hsq : t^2 = 1/(2 : ℝ)^(4096*q) := by
    unfold t
    rw [div_pow,one_pow,← pow_mul,show 2048*q*2 = 4096*q by omega]
  change Real.sqrt u ≤ t ∧ u ≤ t
  constructor
  · apply Real.sqrt_le_iff.mpr
    exact ⟨ht.le,by rw [hsq]; exact hqu⟩
  · apply hqu.trans
    unfold t
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The paid angle generator has ample headroom for all stencil
    shifts, simultaneously for every frequency at the public size. -/
theorem phase_budget (k : ℕ) :
    (2 : ℝ)^(8*k+24)*GeneratedPhaseTotal.phaseAllowance k ≤ seedError k := by
  let q := (k+2)^2
  let t : ℝ := 1/(2 : ℝ)^(2048*q)
  let u : ℝ := 1/(2 : ℝ)^(precision k+1)
  obtain ⟨hs,hu⟩ := square_root_precision k
  have hsum : Real.sqrt u+2*u+u ≤ 4*t := by
    change Real.sqrt u ≤ t at hs
    change u ≤ t at hu
    have h (a b t : ℝ) (ha : a ≤ t) (hb : b ≤ t) : a+2*b+b ≤ 4*t := by
      linarith only [ha,hb]
    exact h _ _ _ hs hu
  have hscale : 0 ≤ (2 : ℝ)^(8*k+24)*(16 : ℝ)^k :=
    mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
  calc
    _ ≤ ((2 : ℝ)^(8*k+24)*(16 : ℝ)^k)*(4*t) := by
      unfold GeneratedPhaseTotal.phaseAllowance GeneratedPhaseAccuracy.initialError
      rw [← mul_assoc]
      have he : 2/(2 : ℝ)^(precision k+1) = 2*u := by unfold u; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hsum hscale
    _ = (2 : ℝ)^(12*k+26)*t := by
      have h16 : (16 : ℝ)^k = (2 : ℝ)^(4*k) := by rw [pow_mul]; norm_num
      have hprod : (2 : ℝ)^(8*k+24)*(16 : ℝ)^k*4 = (2 : ℝ)^(12*k+26) := by
        rw [h16]
        calc
          _ = (2 : ℝ)^(8*k+24+4*k)*(2 : ℝ)^2 := by
            rw [pow_add (2 : ℝ) (8*k+24) (4*k)]
            norm_num
          _ = _ := by rw [← pow_add]; congr 1; omega
      rw [← mul_assoc,hprod]
    _ ≤ seedError k := by
      have hq : k+2 ≤ q := by
        dsimp only [q]
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hexp : 12*k+26+1024*q ≤ 2048*q := by omega
      unfold t seedError
      change (2 : ℝ)^(12*k+26)*(1/(2 : ℝ)^(2048*q)) ≤ 1/(2 : ℝ)^(1024*q)
      rw [← mul_div_assoc,mul_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      rw [one_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp

/-- One word-rounding error is smaller than the public seed allowance. -/
theorem ulp_le_seed (k : ℕ) : 1/(2 : ℝ)^(precision k+1) ≤ seedError k := by
  unfold precision seedError
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Uniform headroom for every checked Schur write at the polynomial
    entry envelope used by the error recurrence. -/
theorem schur_capacity (k : ℕ) :
    (entryBound k+1)*(2 : ℝ)^(precision k+1) < (2 : ℝ)^(width k) := by
  have hB : 1 ≤ entryBound k := by unfold entryBound; exact one_le_pow₀ (by norm_num)
  have hsum : entryBound k+1 ≤ (2 : ℝ)^(8*(k+2)+1) := by
    rw [pow_add,pow_one]
    unfold entryBound at *
    linarith only [hB]
  refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_lt ?_
  rw [← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  unfold precision width
  have hv : k+2 ≤ (k+2)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega


/-- The executable global phase is bounded by the seed error budget. -/
theorem phase_le_seed (k : ℕ) : GeneratedPhaseTotal.phaseAllowance k ≤ seedError k := by
  have hz : 0 ≤ GeneratedPhaseTotal.phaseAllowance k := by
    unfold GeneratedPhaseTotal.phaseAllowance GeneratedPhaseAccuracy.initialError
    positivity
  apply le_trans _ (phase_budget k)
  exact le_mul_of_one_le_left hz (one_le_pow₀ (by norm_num))

/-- The initialized drive eigenvalue error is already below the seed
    allowance after the exact binary shift. -/
theorem beta_le_seed (k : ℕ) :
    2*(2 : ℝ)^(2*k)*GeneratedPhaseTotal.phaseAllowance k ≤ seedError k := by
  have hz : 0 ≤ GeneratedPhaseTotal.phaseAllowance k := by
    unfold GeneratedPhaseTotal.phaseAllowance GeneratedPhaseAccuracy.initialError
    positivity
  apply le_trans _ (phase_budget k)
  apply mul_le_mul_of_nonneg_right _ hz
  calc
    _ = (2 : ℝ)^(1+2*k) := by rw [pow_add,pow_one]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentErrorBudget
