module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Explicit folded cosine–Fourier point-contact spectrum of the unit-weight cylinder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact

open scoped BigOperators
open Real

noncomputable section

/-- The path length at the strict cubic geometry's horizontal resolution. -/
def width (n : ℝ) : ℝ := n / 4

/-- Eigenvalue of a path cosine mode and a folded periodic Fourier mode. -/
def eigenvalue (n : ℝ) (j k : ℕ) : ℝ :=
  4 * n^2 * (sin (π * j / (2 * width n))^2 + sin (π * k / n)^2)

/-- Squared normalized mode coefficient at one path endpoint and one periodic vertex. -/
def endpointWeight (n : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then 1 else 2) / (width n * n) *
    cos (π * j / (2 * width n))^2

/-- The folded frequency multiplicity distinguishes the constant and Nyquist modes. -/
def multiplicity (n k : ℕ) : ℝ :=
  if k = 0 ∨ 2 * k = n then 1 else 2

/-- The summand is zero outside the physical path and folded periodic ranges. -/
def greenTerm (n j k : ℕ) : ℝ :=
  if j < n / 4 ∧ 2 * k ≤ n then
    multiplicity n k * endpointWeight n j / eigenvalue n j k
  else 0

/-- Each nonzero square shell is the disjoint union of its two outer sides. -/
def shell (n r : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (r + 1), greenTerm n r k) +
    ∑ j ∈ Finset.range r, greenTerm n j r

/-- The finite point-contact diagonal in the explicit cylinder mode representation. -/
def green (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range n, shell n (r + 1)

/-- Both sine symbols on the folded physical range have their linear lower bounds. -/
theorem eigenvalue_lower {n : ℝ} {j k : ℕ} (hn : 0 < n)
    (hj : (j : ℝ) ≤ width n) (hk : 2 * (k : ℝ) ≤ n) :
    16 * ((j : ℝ)^2 + (k : ℝ)^2) ≤ eigenvalue n j k := by
  have hw : 0 < width n := by unfold width; positivity
  have hx : 0 ≤ π * (j : ℝ) / (2 * width n) := by positivity
  have hy : 0 ≤ π * (k : ℝ) / n := by positivity
  have hx' : π * (j : ℝ) / (2 * width n) ≤ π / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * width n)).2
    nlinarith [mul_le_mul_of_nonneg_left hj pi_pos.le]
  have hy' : π * (k : ℝ) / n ≤ π / 2 := by
    apply (div_le_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_left hk pi_pos.le]
  have hj' := mul_le_sin hx hx'
  have hk' := mul_le_sin hy hy'
  have h1 : 4 * (j : ℝ) / n ≤ sin (π * (j : ℝ) / (2 * width n)) := by
    convert hj' using 1
    unfold width
    field_simp [hn.ne', pi_ne_zero]
  have h2 : 2 * (k : ℝ) / n ≤ sin (π * (k : ℝ) / n) := by
    convert hk' using 1
    field_simp [hn.ne', pi_ne_zero]
  have hx'' := mul_le_mul_of_nonneg_left h1 hn.le
  have hy'' := mul_le_mul_of_nonneg_left h2 hn.le
  have hje : n * (4 * (j : ℝ) / n) = 4 * j := by field_simp
  have hke : n * (2 * (k : ℝ) / n) = 2 * k := by field_simp
  rw [hje] at hx''
  rw [hke] at hy''
  have hj2 := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * (j : ℝ)) hx'' 2
  have hk2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (k : ℝ)) hy'' 2
  unfold eigenvalue
  nlinarith only [hj2, hk2, sq_nonneg (j : ℝ)]

/-- The normalized endpoint weight is bounded by the largest cosine-mode prefactor. -/
theorem endpointWeight_upper {n : ℝ} (hn : 0 < n) (j : ℕ) :
    endpointWeight n j ≤ 8 / n^2 := by
  have hcos := cos_sq_le_one (π * (j : ℝ) / (2 * width n))
  have hw : 0 < width n * n := by unfold width; positivity
  unfold endpointWeight
  split <;>
    calc
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ ≤ 8 / n^2 := by
        unfold width
        have hnn : 0 < n^2 := by positivity
        apply (le_div_iff₀ hnn).2
        field_simp [hn.ne']
        all_goals nlinarith

/-- On a positive shell the physical (or padded zero) contribution is bounded by its radius. -/
theorem greenTerm_upper {n j k r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hj : j = r ∨ k = r) :
    greenTerm n j k ≤ 1 / ((n : ℝ)^2 * (r : ℝ)^2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr : 0 < (n : ℝ)^2 * (r : ℝ)^2 := by positivity
  unfold greenTerm
  split
  next h =>
    have hj' : (j : ℝ) ≤ width n := by
      unfold width
      have hh : 4 * j ≤ n := by omega
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      exact_mod_cast (show j * 4 ≤ n by omega)
    have hk' : 2 * (k : ℝ) ≤ n := by exact_mod_cast h.2
    have he := eigenvalue_lower hn' hj' hk'
    have he' : 16 * (r : ℝ)^2 ≤ eigenvalue n j k := by
      rcases hj with rfl | rfl
      · linarith [sq_nonneg (k : ℝ)]
      · linarith [sq_nonneg (j : ℝ)]
    have hepos : 0 < eigenvalue n j k := lt_of_lt_of_le (by positivity) he'
    have hw := endpointWeight_upper hn' j
    have hmw : multiplicity n k * endpointWeight n j ≤ 16 / (n : ℝ)^2 := by
      unfold multiplicity
      split
      · rw [one_mul]
        exact hw.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      · simpa only [show 2 * (8 / (n : ℝ)^2) = 16 / (n : ℝ)^2 by ring] using
          mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 2 by norm_num)
    calc
      _ ≤ (16 / (n : ℝ)^2) / (16 * (r : ℝ)^2) :=
        div_le_div₀ (by positivity) hmw (by positivity) he'
      _ = _ := by field_simp
  next => positivity

/-- The two sides contain (2r+1) modes before padding, hence at most (3r) for (r>0). -/
theorem shell_upper {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    shell n r ≤ 3 / ((n : ℝ)^2 * (r : ℝ)) := by
  let c := 1 / ((n : ℝ)^2 * (r : ℝ)^2)
  have ha : (∑ k ∈ Finset.range (r + 1), greenTerm n r k) ≤
      ∑ _k ∈ Finset.range (r + 1), c :=
    Finset.sum_le_sum fun _ _ => greenTerm_upper hn hr (Or.inl rfl)
  have hb : (∑ j ∈ Finset.range r, greenTerm n j r) ≤
      ∑ _j ∈ Finset.range r, c :=
    Finset.sum_le_sum fun _ _ => greenTerm_upper hn hr (Or.inr rfl)
  have hh := add_le_add ha hb
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hh
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold shell
  calc
    _ ≤ ((r : ℝ) + 1) * c + (r : ℝ) * c := hh
    _ ≤ _ := by
      dsimp [c]
      have hpos : 0 < (n : ℝ)^2 * (r : ℝ)^2 := by positivity
      have he : 3 / ((n : ℝ)^2 * (r : ℝ)) =
          (3 * r) / ((n : ℝ)^2 * (r : ℝ)^2) := by field_simp
      rw [he, ← add_mul, mul_one_div]
      apply (div_le_div_iff_of_pos_right hpos).2
      linarith

/-- Summing the actual folded spectral expression yields the harmonic Green bound. -/
theorem green_upper {n : ℕ} (hn : 0 < n) :
    green n ≤ 3 / (n : ℝ)^2 * ∑ r ∈ Finset.range n, 1 / ((r : ℝ) + 1) := by
  unfold green
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  calc
    _ ≤ 3 / ((n : ℝ)^2 * ((r + 1 : ℕ) : ℝ)) := shell_upper hn (by omega)
    _ = _ := by
      push_cast
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp

/-- In the wedge from the first transverse sector, the endpoint cosine retains
    at least half its squared amplitude. -/
theorem wedge_weight {n : ℝ} {j : ℕ} (hn : 0 < n) (hj0 : 0 < j)
    (hj : 8 * (j : ℝ) ≤ n) :
    4 ≤ n^2 * endpointWeight n j := by
  let θ := π * (j : ℝ) / (2 * width n)
  have hθ0 : 0 ≤ θ := by unfold θ width; positivity
  have hθ1 : θ ≤ π/4 := by
    unfold θ width
    apply (div_le_iff₀ (show 0 < 2*(n/4) by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hj pi_pos.le]
  have h := cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos]) hθ1
  rw [cos_pi_div_four] at h
  have hh : (√2 / 2)^2 ≤ cos θ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h _
  have hsq : (√(2 : ℝ) / 2)^2 = 1/2 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [hsq] at hh
  unfold endpointWeight
  simp only [ite_eq_right (Nat.ne_of_gt hj0)]
  change 4 ≤ n^2 * (2 / (width n * n) * cos θ ^ 2)
  rw [← mul_assoc]
  rw [show n^2 * (2 / (width n * n)) = 8 by unfold width; field_simp; ring]
  linarith

/-- The explicit physical eigenvalue on the wedge is bounded above by
    twenty times pi squared times the squared transverse frequency. -/
theorem wedge_eigenvalue {n : ℝ} {j k : ℕ} (hn : 0 < n)
    (hj : 8 * (j : ℝ) ≤ n) (hk : k ≤ j) :
    eigenvalue n j k ≤ 20 * π^2 * (j : ℝ)^2 := by
  let x := π * (j : ℝ) / (2*width n)
  let y := π * (k : ℝ) / n
  have hx : 0 ≤ x := by unfold x width; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hx' : x ≤ π := by
    unfold x width
    apply (div_le_iff₀ (show 0 < 2*(n/4) by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hj pi_pos.le, mul_pos pi_pos hn]
  have hk' : (k : ℝ) ≤ j := by exact_mod_cast hk
  have hy' : y ≤ π := by
    unfold y
    apply (div_le_iff₀ hn).2
    nlinarith only [mul_le_mul_of_nonneg_left hk' pi_pos.le,
      mul_le_mul_of_nonneg_left hj pi_pos.le, mul_pos pi_pos hn]
  have hxs := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx hx') (sin_le hx) 2
  have hys := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hy hy') (sin_le hy) 2
  have hks := pow_le_pow_left₀ (show 0 ≤ (k : ℝ) by positivity) hk' 2
  change 4*n^2*(sin x^2 + sin y^2) ≤ _
  calc
    _ ≤ 4*n^2*(x^2+y^2) := mul_le_mul_of_nonneg_left (add_le_add hxs hys) (by positivity)
    _ = 16*π^2*(j : ℝ)^2 + 4*π^2*(k : ℝ)^2 := by
      unfold x y width
      field_simp
      ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hks (show 0 ≤ 4*π^2 by positivity)]

/-- A single mode in the contact wedge provides its explicit contribution to
    the shifted reference-cylinder resolvent. -/
theorem wedge_resolvent_term {n τ : ℝ} {j k : ℕ} (hn : 0 < n)
    (hτ : 1 ≤ τ) (hj0 : 0 < j) (hj : 8 * (j : ℝ) ≤ n) (hk : k ≤ j) :
    4 / (201*τ*(j : ℝ)^2) ≤ n^2 * endpointWeight n j / (1/16 + τ*eigenvalue n j k) := by
  have hτ0 : 0 < τ := by linarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hj2 : (1 : ℝ) ≤ (j : ℝ)^2 := by nlinarith [sq_nonneg ((j : ℝ)-1)]
  have htj : 1 ≤ τ*(j : ℝ)^2 := by nlinarith [mul_le_mul hτ hj2 (by norm_num) hτ0.le]
  have hπ : π^2 ≤ 10 := by
    nlinarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
  have he := wedge_eigenvalue hn hj hk
  have he' : eigenvalue n j k ≤ 200 * (j : ℝ)^2 := by
    nlinarith only [he, mul_le_mul_of_nonneg_right hπ (sq_nonneg (j : ℝ))]
  have hs : 1/16 + τ*eigenvalue n j k ≤ 201*τ*(j : ℝ)^2 := by
    nlinarith only [htj, mul_le_mul_of_nonneg_left he' hτ0.le]
  have hnonneg : 0 ≤ eigenvalue n j k := by unfold eigenvalue; positivity
  have hw := wedge_weight hn hj0 hj
  have hden : 0 < 1/16 + τ*eigenvalue n j k :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hτ0.le hnonneg)
  exact div_le_div₀ (by linarith) hw hden hs

/-- Each transverse frequency in the wedge has exactly that many retained
    positive periodic frequencies, producing the harmonic lower bound. -/
theorem wedge_resolvent_sum {n τ : ℝ} {m : ℕ} (hn : 0 < n) (hτ : 1 ≤ τ)
    (hm : 8 * (m : ℝ) ≤ n) :
    (4/(201*τ)) * (∑ r ∈ Finset.range m, 1/((r : ℝ)+1)) ≤
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range (r+1),
        n^2 * endpointWeight n (r+1) / (1/16 + τ*eigenvalue n (r+1) (s+1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' : r + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
  have hrR : ((r+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hr'
  have hj := (mul_le_mul_of_nonneg_left hrR (by norm_num : (0 : ℝ) ≤ 8)).trans hm
  let q := 4 / (201*τ*((r+1 : ℕ) : ℝ)^2)
  calc
    _ = ∑ _s ∈ Finset.range (r+1), q := by
      dsimp [q]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have ht : 0 < τ := by linarith
      have hp : 0 < (r : ℝ)+1 := by positivity
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun s hs => wedge_resolvent_term hn hτ (Nat.succ_pos r) hj
      (Nat.succ_le_of_lt (Finset.mem_range.mp hs))

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact
