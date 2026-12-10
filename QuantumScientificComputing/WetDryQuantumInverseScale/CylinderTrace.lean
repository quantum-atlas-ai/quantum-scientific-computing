module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderFourier
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

A horizontal trace estimate is applied separately to each actual vertical
Fourier mode. The averaging length is inverse to the wave number.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CylinderTrace

open scoped BigOperators ZMod
open Real CylinderFourier CylinderComparison

noncomputable section

/-- The horizontal edge energy of an array of columns. -/
def pathEnergy {F : Type*} [NormedAddCommGroup F] (L : ℕ) (f : ℕ → F) : ℝ :=
  ∑ i ∈ Finset.range (L-1), ‖f (i+1)-f i‖^2

/-- Difference from the endpoint is the sum along the actual path. -/
theorem path_difference {F : Type*} [NormedAddCommGroup F] (L : ℕ)
    (f : ℕ → F) (i : ℕ) (hi : i < L) :
    ‖f i-f 0‖^2 ≤ (i : ℝ)*pathEnergy L f := by
  have he : f i-f 0 = ∑ j ∈ Finset.range i, (f (j+1)-f j) :=
    (Finset.sum_range_sub f i).symm
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range i)
    (fun _ => (1 : ℝ)) (fun j => ‖f (j+1)-f j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
  calc
    _ ≤ (∑ j ∈ Finset.range i, ‖f (j+1)-f j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (he ▸ norm_sum_le _ _) 2
    _ ≤ (i : ℝ) * (∑ j ∈ Finset.range i, ‖f (j+1)-f j‖^2) := hs
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => sq_nonneg _)) (by positivity)

/-- Average over any prefix before applying the horizontal energy estimate. -/
theorem prefix_trace {F : Type*} [NormedAddCommGroup F] (L r : ℕ)
    (f : ℕ → F) (hr : 0 < r) (hL : r ≤ L) :
    ‖f 0‖^2 ≤ (2/(r : ℝ))*(∑ i ∈ Finset.range L, ‖f i‖^2) +
      2*(r : ℝ)*pathEnergy L f := by
  have hpoint (i : ℕ) (hi : i ∈ Finset.range r) :
      ‖f 0‖^2 ≤ 2*‖f i‖^2 + 2*(r : ℝ)*pathEnergy L f := by
    have hin := Finset.mem_range.mp hi
    have htel := path_difference L f i (by omega)
    have hh : ‖f 0‖ ≤ ‖f i‖ + ‖f i-f 0‖ := by
      rw [show f 0 = f i-(f i-f 0) by abel]
      simpa using norm_sub_le (f i) (f i-f 0)
    have hx := pow_le_pow_left₀ (norm_nonneg _) hh 2
    have hE : 0 ≤ pathEnergy L f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hD := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ r by exact_mod_cast hin.le) hE
    nlinarith only [hx, htel, hD, sq_nonneg (‖f i‖-‖f i-f 0‖)]
  have hs := Finset.sum_le_sum hpoint
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  have hmass : (∑ i ∈ Finset.range r, ‖f i‖^2) ≤ ∑ i ∈ Finset.range L, ‖f i‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL) (fun _ _ _ => sq_nonneg _)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  calc
    _ ≤ (2 * (∑ i ∈ Finset.range r, ‖f i‖^2) +
        (r : ℝ)*(2*(r : ℝ)*pathEnergy L f))/(r : ℝ) :=
      (le_div_iff₀ hrR).2 (by linarith only [hs])
    _ ≤ (2 * (∑ i ∈ Finset.range L, ‖f i‖^2) +
        (r : ℝ)*(2*(r : ℝ)*pathEnergy L f))/(r : ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith only [hmass]) hrR.le
    _ = _ := by field_simp

/-- Per-mode energy of the actual unweighted reference cylinder. -/
def modeEnergy {n : ℕ} [NeZero n] (L : ℕ) (u : ℕ → ZMod n → ℝ) (j : ZMod n) : ℝ :=
  pathEnergy L (fun i => 𝓕 (fun x => (u i x : ℂ)) j) +
    verticalSymbol j * (∑ i ∈ Finset.range L, ‖𝓕 (fun x => (u i x : ℂ)) j‖^2)

/-- The inverse-frequency estimate follows from the forward differences and
    an integer averaging prefix of length at most one quarter of the grid. -/
theorem mode_trace {n : ℕ} [NeZero n] (L : ℕ) (hL : 0 < L)
    (hn : n = 4*L) (u : ℕ → ZMod n → ℝ) (j : ZMod n) (hj : j ≠ 0) :
    ‖𝓕 (fun x => (u 0 x : ℂ)) j‖^2 ≤ ((n : ℝ)/(folded j : ℝ))*modeEnergy L u j := by
  let d := folded j
  let r := min L (n/(2*d))
  have hd : 0 < d := folded_pos j hj
  have hw : 2*d ≤ n := folded_width j
  have hdiv : 0 < n/(2*d) := Nat.div_pos hw (by omega)
  have hr : 0 < r := Nat.lt_min.mpr ⟨hL,hdiv⟩
  have hrL : r ≤ L := min_le_left _ _
  have hlow : 2*d*r ≤ n := calc
    _ ≤ 2*d*(n/(2*d)) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ _ := Nat.mul_div_le _ _
  have hhigh : n ≤ 4*d*r := by
    dsimp only [r]
    rcases le_total L (n/(2*d)) with h | h
    · rw [min_eq_left h, hn]
      have hMul := Nat.mul_le_mul_left (4*L) (show 1 ≤ d by omega)
      simpa only [mul_one, mul_assoc, Nat.mul_comm L d] using hMul
    · rw [min_eq_right h]
      have hrem : n < (2*d)*(n/(2*d)+1) := by
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*d)).mp (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm _ _)
      have htwice : n/(2*d)+1 ≤ 2*(n/(2*d)) := by omega
      exact hrem.le.trans <| (Nat.mul_le_mul_left _ htwice).trans_eq (by ring)
  let v := fun i : ℕ => 𝓕 (fun x => (u i x : ℂ)) j
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrlo : 2*(d : ℝ)*(r : ℝ) ≤ n := by exact_mod_cast hlow
  have hrhi : (n : ℝ) ≤ 4*(d : ℝ)*(r : ℝ) := by exact_mod_cast hhigh
  have hpath : 2*(r : ℝ) ≤ (n : ℝ)/d := (le_div_iff₀ hdR).2 (by linarith only [hrlo])
  have hmass : 2/(r : ℝ) ≤ ((n : ℝ)/d)*verticalSymbol j := by
    calc
      _ ≤ 8*(d : ℝ)/n := by
        apply (div_le_div_iff₀ hrR hnR).2
        linarith only [hrhi]
      _ ≤ 16*(d : ℝ)/n := div_le_div_of_nonneg_right (by linarith only [hdR]) hnR.le
      _ = ((n : ℝ)/d)*(16*((d : ℝ)/n)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (vertical_symbol_lower j) (by positivity)
  have ht := prefix_trace L r v hr hrL
  unfold modeEnergy
  change ‖v 0‖^2 ≤ ((n : ℝ)/d)*(pathEnergy L v +
    verticalSymbol j*(∑ i ∈ Finset.range L, ‖v i‖^2))
  refine ht.trans ?_
  calc
    _ ≤ ((n : ℝ)/d)*verticalSymbol j*(∑ i ∈ Finset.range L, ‖v i‖^2) +
        ((n : ℝ)/d)*pathEnergy L v :=
      add_le_add (mul_le_mul_of_nonneg_right hmass
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_le_mul_of_nonneg_right hpath (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by ring

/-- Reindex the two seam bonds and the core bonds by their actual columns. -/
theorem reference_range {n : ℕ} [NeZero n] (c : ℕ) (u : ℕ → ZMod n → ℝ) :
    referenceEnergy c u =
      (∑ i ∈ Finset.range (c+4), vertical u i) +
        ∑ i ∈ Finset.range (c+3), horizontal u i (i+1) := by
  have hv :
      (∑ i ∈ Finset.range (c+4), vertical u i) =
        (∑ i ∈ Finset.range (c+2), vertical u (i+1)) + vertical u 0 + vertical u (c+3) := by
    rw [show c+4 = (c+3)+1 by omega, Finset.sum_range_succ]
    rw [show c+3 = (c+2)+1 by omega, Finset.sum_range_succ']
  have hh :
      (∑ i ∈ Finset.range (c+3), horizontal u i (i+1)) =
        (∑ i ∈ Finset.range (c+1), horizontal u (i+1) (i+2)) +
          horizontal u 0 1 + horizontal u (c+3) (c+2) := by
    rw [show c+3 = (c+2)+1 by omega, Finset.sum_range_succ]
    rw [show c+2 = (c+1)+1 by omega, Finset.sum_range_succ']
    have h : horizontal u (c+2) (c+3) = horizontal u (c+3) (c+2) := by
      unfold horizontal
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h]
  rw [hv, hh, referenceEnergy]
  ring

/-- Parseval on every horizontal and vertical bond of the unit cylinder. -/
theorem modes_energy {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L) (u : ℕ → ZMod n → ℝ) :
    (∑ j, modeEnergy L u j) = (n : ℝ)*referenceEnergy (L-4) u := by
  rw [reference_range, show L-4+4 = L by omega, show L-4+3 = L-1 by omega]
  unfold modeEnergy pathEnergy
  rw [Finset.sum_add_distrib, add_comm, mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vertical_energy]
    simp only [vertical, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [show ∀ j : ZMod n,
      𝓕 (fun x => (u (i+1) x : ℂ)) j - 𝓕 (fun x => (u i x : ℂ)) j =
        𝓕 (fun x => ((u (i+1) x-u i x : ℝ) : ℂ)) j by
      intro j
      have h := congrFun (map_sub (ZMod.dft (N := n))
        (fun x => (u (i+1) x : ℂ)) (fun x => (u i x : ℂ))) j
      have he : ((fun x : ZMod n => (u (i+1) x : ℂ)) - (fun x => (u i x : ℂ))) =
          (fun x => ((u (i+1) x-u i x : ℝ) : ℂ)) := by
        funext x
        exact (Complex.ofReal_sub _ _).symm
      exact h.symm.trans (congrArg (fun v : ZMod n → ℂ => 𝓕 v j) he)]
    rw [parseval]
    simp only [horizontal, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The exact normalized constant vertical coefficient of one column. -/
def rowMean {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i : ℕ) : ℝ :=
  (∑ y, u i y)/(n : ℝ)

/-- Harmonic budget for both signs of the nonzero vertical modes. -/
def harmonic (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1/((i : ℝ)+1)

private theorem shifted_harmonic {n : ℕ} [NeZero n] :
    (∑ j : ZMod n, 1/((j.val : ℝ)+1)) = harmonic n := by
  unfold harmonic
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (ZMod.finEquiv n).symm _ _ (fun _ => by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl)

theorem folded_harmonic {n : ℕ} [NeZero n] :
    (∑ j ∈ Finset.univ.erase (0 : ZMod n), 1/(folded j : ℝ)) ≤ 4*harmonic n := by
  have hb (j : ZMod n) : 0 ≤ 1/((j.val : ℝ)+1) := by positivity
  have hn (j : ZMod n) (hj : j ≠ 0) :
      1/(folded j : ℝ) ≤ 2*(1/((j.val : ℝ)+1))+2*(1/(((-j).val : ℝ)+1)) := by
    let _ : NeZero j := ⟨hj⟩
    have hval := ZMod.val_neg_of_ne_zero j
    have hmin : folded j = min j.val (-j).val := by rw [folded, hval]
    have hp (a : ZMod n) (ha : a ≠ 0) : 1/(a.val : ℝ) ≤ 2*(1/((a.val : ℝ)+1)) := by
      have ha1 : 1 ≤ a.val := by
        have := (ZMod.val_eq_zero a).not.mpr ha
        omega
      have hR : (1 : ℝ) ≤ a.val := by exact_mod_cast ha1
      have hR' : 0 < (a.val : ℝ) := by linarith
      rw [show (2 : ℝ)*(1/((a.val : ℝ)+1)) = 2/((a.val : ℝ)+1) by ring]
      exact (div_le_div_iff₀ hR' (by positivity)).2 (by linarith)
    have hneg : -j ≠ 0 := neg_ne_zero.mpr hj
    rw [hmin]
    rcases le_total j.val (-j).val with h | h
    · rw [min_eq_left h]
      linarith only [hp j hj, hb (-j)]
    · rw [min_eq_right h]
      linarith only [hp (-j) hneg, hb j]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod n),
          (2*(1/((j.val : ℝ)+1))+2*(1/(((-j).val : ℝ)+1))) :=
      Finset.sum_le_sum fun j hj => hn j (Finset.ne_of_mem_erase hj)
    _ ≤ ∑ j : ZMod n, (2*(1/((j.val : ℝ)+1))+2*(1/(((-j).val : ℝ)+1))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => add_nonneg (mul_nonneg (by norm_num) (hb _)) (mul_nonneg (by norm_num) (hb _)))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ j : ZMod n, 1/(((-j).val : ℝ)+1)) = ∑ j : ZMod n, 1/((j.val : ℝ)+1) from
        Equiv.sum_comp (Equiv.neg (ZMod n)) (fun j : ZMod n => 1/((j.val : ℝ)+1))]
      rw [shifted_harmonic]
      ring

theorem modeEnergy_nonneg {n : ℕ} [NeZero n] (L : ℕ)
    (u : ℕ → ZMod n → ℝ) (j : ZMod n) : 0 ≤ modeEnergy L u j :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Remove exactly the vertical zero mode from evaluation at the contact. -/
theorem endpoint_nonzero_dft {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (m : ZMod n) :
    (↑((n : ℝ)*(u 0 m-rowMean u 0)) : ℂ) =
      ∑ j ∈ Finset.univ.erase (0 : ZMod n), ZMod.stdAddChar (j*m)*𝓕 (fun x => (u 0 x : ℂ)) j := by
  let f := fun x : ZMod n => (u 0 x : ℂ)
  let g := fun j : ZMod n => ZMod.stdAddChar (j*m)*𝓕 f j
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := congrFun (ZMod.dft.symm_apply_apply f) m
  rw [ZMod.invDFT_apply] at h
  have hfull : (∑ j : ZMod n, g j) = (n : ℂ)*f m :=
    (inv_mul_eq_iff_eq_mul₀ hn).mp (by simpa only [smul_eq_mul] using h)
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (ZMod n)) g
    (Finset.mem_univ (0 : ZMod n))
  have hzero : g 0 = ∑ x, f x := by
    simp only [g, zero_mul, AddChar.map_zero_eq_one, one_mul, ZMod.dft_apply_zero]
  rw [hfull, hzero] at hsum
  change _ = ∑ j ∈ Finset.univ.erase (0 : ZMod n), g j
  simp only [rowMean, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  simp only [f] at hsum
  calc
    _ = (n : ℂ)*(u 0 m : ℂ) - ∑ x, (u 0 x : ℂ) := by field_simp
    _ = _ := (eq_sub_of_add_eq hsum).symm

/-- Spectral endpoint Green bound using the exact forward differences and
    the actual positive and negative vertical modes. -/
theorem endpoint_nonzero_green {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L)
    (hn : n = 4*L) (u : ℕ → ZMod n → ℝ) (m : ZMod n) :
    (u 0 m-rowMean u 0)^2 ≤ 4*harmonic n*referenceEnergy (L-4) u := by
  let f := fun x : ZMod n => (u 0 x : ℂ)
  let C := fun j : ZMod n => (n : ℝ)/(folded j : ℝ)
  let E := modeEnergy L u
  let s := Finset.univ.erase (0 : ZMod n)
  have hC (j : ZMod n) : 0 ≤ C j := by positivity
  have hE (j : ZMod n) : 0 ≤ E j := modeEnergy_nonneg L u j
  have hCS :
      (∑ j ∈ s, ‖𝓕 f j‖)^2 ≤ (∑ j ∈ s, C j)*(∑ j ∈ s, E j) := by
    have hes := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => √(C j)) (fun j => √(E j))
    simp only [sq_sqrt (hC _), sq_sqrt (hE _)] at hes
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_le_sum fun j hj => ?_) 2).trans hes
    have he := mode_trace L (by omega) hn u j (Finset.ne_of_mem_erase hj)
    have hp := sqrt_le_sqrt he
    rw [sqrt_sq (norm_nonneg _), sqrt_mul (hC j)] at hp
    exact hp
  have hC' : (∑ j ∈ s, C j) ≤ (n : ℝ)*(4*harmonic n) := by
    simp only [C, div_eq_mul_inv, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using (folded_harmonic (n := n)))
      (by positivity)
  have hE' : (∑ j ∈ s, E j) ≤ (n : ℝ)*referenceEnergy (L-4) u := by
    rw [← modes_energy L hL u]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => hE j)
  have hs : ‖(↑((n : ℝ)*(u 0 m-rowMean u 0)) : ℂ)‖ ≤ ∑ j ∈ s, ‖𝓕 f j‖ := by
    rw [endpoint_nonzero_dft]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, char_norm, one_mul])
  have hmain := (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    (hCS.trans (mul_le_mul hC' hE'
      (Finset.sum_nonneg fun _ _ => hE _) ((Finset.sum_nonneg (fun j _ => hC j)).trans hC')))
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow] at hmain
  have he : (n : ℝ)*(4*harmonic n)*((n : ℝ)*referenceEnergy (L-4) u) =
      (n : ℝ)^2*(4*harmonic n*referenceEnergy (L-4) u) := by ring
  rw [he] at hmain
  exact le_of_mul_le_mul_left hmain (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)

private theorem rowMean_edge {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i : ℕ) :
    ‖rowMean u (i+1)-rowMean u i‖^2 ≤ horizontal u i (i+1)/(n : ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : rowMean u (i+1)-rowMean u i = (∑ y, (u (i+1) y-u i y))/(n : ℝ) := by
    simp only [rowMean, ← sub_div, Finset.sum_sub_distrib]
  rw [he, Real.norm_eq_abs, sq_abs, div_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod n))
    (fun _ => (1 : ℝ)) (fun y => u (i+1) y-u i y)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one] at hcs
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
  rw [div_mul_eq_mul_div, mul_div_assoc, show (n : ℝ)^2/(n : ℝ) = n by field_simp]
  simpa only [horizontal, mul_comm] using hcs

/-- The constant vertical mode is a path estimate on the same cylinder. -/
theorem mean_path_green {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L) (hn : n = 4*L)
    (u : ℕ → ZMod n → ℝ) (i : ℕ) (hi : i < L) :
    (rowMean u i-rowMean u 0)^2 ≤ referenceEnergy (L-4) u / 4 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hE := path_difference L (rowMean u) i hi
  rw [Real.norm_eq_abs, sq_abs] at hE
  have hpath : pathEnergy L (rowMean u) ≤ referenceEnergy (L-4) u/(n : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (L-1), horizontal u j (j+1)/(n : ℝ) :=
        Finset.sum_le_sum fun j _ => rowMean_edge u j
      _ ≤ _ := by
        rw [← Finset.sum_div, reference_range, show L-4+4 = L by omega, show L-4+3 = L-1 by omega]
        apply div_le_div_of_nonneg_right _ hnR.le
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => vertical_nonneg u j)
  have hE' : 0 ≤ referenceEnergy (L-4) u/(n : ℝ) :=
    (Finset.sum_nonneg (fun j _ => sq_nonneg _)).trans hpath
  have hiR : (i : ℝ) ≤ L := by exact_mod_cast hi.le
  calc
    _ ≤ (i : ℝ)*pathEnergy L (rowMean u) := hE
    _ ≤ (L : ℝ)*(referenceEnergy (L-4) u/(n : ℝ)) :=
      mul_le_mul hiR hpath (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
    _ = _ := by
      have hnEq : (n : ℝ) = 4*(L : ℝ) := by exact_mod_cast hn
      rw [hnEq]
      have hL' : (L : ℝ) ≠ 0 := by positivity
      field_simp

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CylinderTrace
