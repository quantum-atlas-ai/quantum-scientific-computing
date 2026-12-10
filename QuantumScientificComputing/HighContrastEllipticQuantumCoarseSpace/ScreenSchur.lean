module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.ScreenCapacity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-!
# Thin-screen capacity and aligned aperture flow


The half-grid impedances are inputs to the reduction. The aperture flow is
the screen trace, with the normalization for one unit of entering current.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- The screen energy includes the row resistance and both half-grid impedances. -/
@[expose] noncomputable def screenImpedance {ι : Type} [DecidableEq ι]
    (H : ι → ι → ℝ) (resistance : ι → ℝ) (i j : ι) : ℝ :=
  H i j + if i = j then resistance i else 0

/-- A row resistance contributes only at the matching row of the screen. -/
theorem screenImpedance_action {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ι → ι → ℝ) (r x : ι → ℝ) (i : ι) :
    screenAction (screenImpedance H r) x i = screenAction H x i + r i * x i := by
  simp [screenAction, screenImpedance, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The recovered small-system solution minimizes full-screen unit-current
dissipation and gives the calibrated readout after the two uniform half-grid losses. -/
theorem thin_screen_schur {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : ι → ι → ℝ) (R : ℝ) (hR : 1 < R)
    (symmetric : ∀ i j, H i j = H j i) (positive : ∀ x, 0 ≤ screenForm H x x)
    (rows : ∀ i, (∑ j, H i j) = 0)
    (openRow : ι → Prop) [DecidablePred openRow]
    (z y : ι → ℝ) (support : ∀ i, ¬ openRow i → z i = 0)
    (response : ∀ i, R * y i + screenAction H y i = z i)
    (reduced : ∀ i, openRow i → R / (R - 1) * z i + R * (z i - R * y i) = 1) :
    let K := screenImpedance H (fun i => if openRow i then 1 else R)
    let c := (Fintype.card ι : ℝ) / R + ∑ i, z i
    0 < c ∧ ∃ f : ι → ℝ, (∑ i, f i) = 1 ∧
      4 + screenForm K f f = 4 + 1 / c ∧
      ∀ g : ι → ℝ, (∑ i, g i) = 1 → 4 + 1 / c ≤ 4 + screenForm K g g := by
  let r : ι → ℝ := fun i => if openRow i then 1 else R
  let K := screenImpedance H r
  let u : ι → ℝ := fun i => 1 / R + R * y i
  have cols (j : ι) : (∑ i, H i j) = 0 := by
    simpa only [symmetric] using rows j
  obtain ⟨hsolve, hsum⟩ := reconstruct_screen_solution H R hR rows cols openRow z y
    support response reduced
  have action (i : ι) : screenAction K u i = 1 := by
    rw [screenImpedance_action]
    have hi := hsolve i
    change R * u i + screenAction H u i - (if openRow i then (R-1) * u i else 0) = 1 at hi
    by_cases hopen : openRow i <;> simp [r, hopen] at hi ⊢ <;> linarith
  have symK (i j : ι) : K i j = K j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp [K, screenImpedance, h, Ne.symm h, symmetric i j]
  have decomp (x : ι → ℝ) : screenForm K x x =
      screenForm H x x + ∑ i, r i * (x i)^2 := by
    change (∑ i, x i * screenAction K x i) =
      (∑ i, x i * screenAction H x i) + ∑ i, r i * (x i)^2
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [screenImpedance_action]
    ring
  have rpos (i : ι) : 0 < r i := by
    by_cases hi : openRow i
    · simp [r, hi]
    · simpa [r, hi] using (show 0 < R by linarith)
  have posK (x : ι → ℝ) : 0 ≤ screenForm K x x := by
    rw [decomp]
    exact add_nonneg (positive x) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (rpos i).le (sq_nonneg _))
  obtain ⟨i⟩ := ‹Nonempty ι›
  have nonzero : ∃ j, u j ≠ 0 := by
    by_contra! hzero
    simpa [screenAction, hzero] using action i
  obtain ⟨j, hj⟩ := nonzero
  have hsumpos : 0 < ∑ i, r i * (u i)^2 := by
    exact lt_of_lt_of_le (mul_pos (rpos j) (sq_pos_of_ne_zero hj))
      (Finset.single_le_sum (fun i _ => mul_nonneg (rpos i).le (sq_nonneg _))
        (Finset.mem_univ j))
  have hc : 0 < ∑ i, u i := by
    have form : screenForm K u u = ∑ i, u i := by
      change (∑ i, u i * screenAction K u i) = _
      simp [action]
    rw [← form, decomp]
    linarith [positive u]
  obtain ⟨hf, henergy, hmin⟩ := screen_minimum K symK posK u action hc
  change (∑ i, u i) = (Fintype.card ι : ℝ) / R + ∑ i, z i at hsum
  rw [hsum] at hc hf henergy hmin
  exact ⟨hc, fun i => u i / ((Fintype.card ι : ℝ) / R + ∑ j, z j), hf,
    congrArg (4 + ·) henergy, fun g hg => add_le_add_right (hmin g hg) 4⟩

/-- Every aperture of width twice the block size contains a full aligned block. -/
theorem aligned_half_aperture (start half : ℕ) (hh : 0 < half) :
    ∃ k : ℕ, start ≤ k * half ∧ k * half + half ≤ start + 2 * half := by
  refine ⟨start / half + 1, ?_, ?_⟩
  have hmod := Nat.mod_lt start hh
  have hdiv := Nat.div_add_mod start half
  rw [Nat.mul_comm] at hdiv
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.add_mul, Nat.one_mul, two_mul]
    simpa only [Nat.add_assoc] using
      Nat.add_le_add_right (Nat.div_mul_le_self start half) (half + half)

/-- Uniform current on the aligned half-aperture has unit mass, zero leakage
and screen resistance energy equal to the reciprocal of the half-width. -/
theorem aligned_half_aperture_flow (start half : ℕ) (hh : 0 < half) :
    ∃ k : ℕ, ∃ f : ℕ → ℝ,
      (∀ i, f i = if i ∈ Finset.Ico (k * half) (k * half + half) then 1 / (half : ℝ) else 0) ∧
      (∀ i, i ∉ Finset.Ico start (start + 2 * half) → f i = 0) ∧
      (∑ i ∈ Finset.Ico start (start + 2 * half), f i) = 1 ∧
      (∑ i ∈ Finset.Ico start (start + 2 * half), (f i)^2) = 1 / (half : ℝ) := by
  obtain ⟨k, hstart, hend⟩ := aligned_half_aperture start half hh
  let block := Finset.Ico (k * half) (k * half + half)
  let aperture := Finset.Ico start (start + 2 * half)
  let f : ℕ → ℝ := fun i => if i ∈ block then 1 / (half : ℝ) else 0
  have subset : block ⊆ aperture := by
    intro i hi
    simp only [block, aperture, Finset.mem_Ico] at hi ⊢
    exact ⟨hstart.trans hi.1, hi.2.trans_le hend⟩
  have outside (i : ℕ) (hi : i ∉ block) : f i = 0 := by simp [f, hi]
  have hs : (0 : ℝ) < half := Nat.cast_pos.mpr hh
  have hcard : block.card = half := by simp [block, Nat.card_Ico]
  refine ⟨k, f, fun _ => rfl, fun i hi => outside i (fun hb => hi (subset hb)), ?_, ?_⟩
  · change (∑ i ∈ aperture, f i) = 1
    rw [← Finset.sum_subset subset (fun i _ hi => outside i hi)]
    calc
      _ = ∑ _ ∈ block, (1 / (half : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, hi]
      _ = 1 := by simp [hcard, nsmul_eq_mul, hs.ne']
  · change (∑ i ∈ aperture, (f i)^2) = 1 / (half : ℝ)
    rw [← Finset.sum_subset subset (fun i _ hi => by simp [outside i hi])]
    calc
      _ = ∑ _ ∈ block, (1 / (half : ℝ))^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, hi]
      _ = 1 / (half : ℝ) := by simp only [Finset.sum_const, hcard, nsmul_eq_mul]; field_simp

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
