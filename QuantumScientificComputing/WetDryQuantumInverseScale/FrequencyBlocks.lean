module

public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

Positive vertical frequencies are binned within dyadic levels. The
generator visits only representatives; it never scans the interior of a bin.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.FrequencyBlocks

open scoped BigOperators

/-- Reciprocal relative tolerance for the fixed readout window. -/
def scale (k : ℕ) : ℕ := 2^32*(k+2)

/-- All indices in level `q` lie between `2^q` and `2^(q+1)-1`. -/
def span (q : ℕ) : ℕ := 2^q

def stride (d q : ℕ) : ℕ := max 1 (span q/d)

def count (d q : ℕ) : ℕ := (span q-1)/stride d q+1

theorem span_pos (q : ℕ) : 0 < span q := Nat.two_pow_pos q

theorem stride_pos (d q : ℕ) : 0 < stride d q :=
  (Nat.zero_lt_succ 0).trans_le (le_max_left _ _)

/-- One public representative, together with the number of original
    frequencies it represents before duplicating the reflected negatives. -/
structure Bin where
  first : ℕ
  width : ℕ
  deriving DecidableEq

def bin (d q i : ℕ) : Bin :=
  ⟨span q+i*stride d q, min (stride d q) (span q-i*stride d q)⟩

theorem count_le (d q : ℕ) (hd : 0 < d) : count d q ≤ 2*d := by
  let n := span q
  let t := stride d q
  have ht := stride_pos d q
  have hd' : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h₁ : n/d ≤ t := le_max_right _ _
  have h₂ : n/d+1 ≤ 2*t := by omega
  have h₃ : n ≤ 2*d*t := hd'.le.trans ((Nat.mul_le_mul_right d h₂).trans_eq (by ac_rfl))
  have hn : 0 < n := span_pos q
  have h₄ : (n-1)/t < 2*d := (Nat.div_lt_iff_lt_mul ht).2 ((Nat.sub_lt hn Nat.one_pos).trans_le h₃)
  change (n-1)/t+1 ≤ 2*d
  exact h₄

theorem bin_width_pos (d q i : ℕ) (hi : i < count d q) : 0 < (bin d q i).width := by
  have hp := stride_pos d q
  have hh : i ≤ (span q-1)/stride d q := by unfold count at hi; omega
  have hk := (Nat.le_div_iff_mul_le hp).mp hh
  have hn := span_pos q
  apply Nat.lt_min.mpr
  exact ⟨hp,by omega⟩

/-- Every original frequency has exactly the quotient/remainder position
    in a public bin. -/
theorem bin_cover (d q r : ℕ) (h₀ : span q ≤ r) (h₁ : r < 2*span q) :
    let i := (r-span q)/stride d q
    i < count d q ∧ (bin d q i).first ≤ r ∧
      r < (bin d q i).first+(bin d q i).width := by
  dsimp only
  let t := stride d q
  let j := (r-span q)/t
  have ht := stride_pos d q
  have hdiv : j*t ≤ r-span q := Nat.div_mul_le_self _ _
  have hn : (r-span q) ≤ span q-1 := by omega
  have hj : j ≤ (span q-1)/t := Nat.div_le_div_right hn
  have hr : (r-span q)%t < t := Nat.mod_lt _ ht
  have hs : t*j+(r-span q)%t = r-span q := Nat.div_add_mod _ _
  rw [Nat.mul_comm t j] at hs
  have hband : j*t ≤ span q := hdiv.trans (by omega)
  change j < (span q-1)/t+1 ∧ span q+j*t ≤ r ∧
    r < span q+j*t+min t (span q-j*t)
  rcases le_total t (span q-j*t) with g | g
  · rw [min_eq_left g]
    omega
  · rw [min_eq_right g]
    omega

/-- All members of a bin are within the promised relative tolerance of
    its representative. The stride-one case is exact. -/
theorem bin_relative (d q i r : ℕ) (hd : 0 < d)
    (lower : (bin d q i).first ≤ r) (upper : r < (bin d q i).first+(bin d q i).width) :
    (r : ℝ) ≤ (1+1/(d : ℝ))*((bin d q i).first : ℝ) := by
  let b := (bin d q i).first
  let t := stride d q
  have hw : (bin d q i).width ≤ t := min_le_left _ _
  have hb : b ≤ r := lower
  have ht : r-b < t := by omega
  have h : (r-b)*d ≤ b := by
    by_cases hsmall : span q/d ≤ 1
    · have hte : t = 1 := max_eq_left hsmall
      have he : r-b = 0 := by omega
      simp [he]
    · have hte : t = span q/d := max_eq_right (by omega)
      have hh := Nat.mul_le_mul_right d ht.le
      rw [hte] at hh
      exact hh.trans ((Nat.div_mul_le_self _ _).trans (Nat.le_add_right _ _))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc' : (((r-b : ℕ) : ℝ))*(d : ℝ) ≤ b := by exact_mod_cast h
  rw [Nat.cast_sub hb] at hc'
  have hc := (le_div_iff₀ hdR).2 hc'
  change (r : ℝ) ≤ (1+1/(d : ℝ))*(b : ℝ)
  have he : (1+1/(d : ℝ))*(b : ℝ) = (b : ℝ)+(b : ℝ)/d := by ring
  rw [he]
  linarith only [hc]

/-- Membership in the actual half-open interval identifies a unique
    representative, even when the final bin is shorter than the stride. -/
theorem bin_unique (d q r i : ℕ) (h₀ : span q ≤ r)
    (lo : (bin d q i).first ≤ r) (hi : r < (bin d q i).first+(bin d q i).width) :
    i = (r-span q)/stride d q := by
  let t := stride d q
  have ht : 0 < t := stride_pos d q
  have h₁ : i*t ≤ r-span q := by
    change span q+i*t ≤ r at lo
    omega
  have h₂ : r-span q < (i+1)*t := by
    have hw : (bin d q i).width ≤ t := min_le_left _ _
    change r < span q+i*t+(bin d q i).width at hi
    rw [Nat.succ_mul]
    omega
  exact le_antisymm ((Nat.le_div_iff_mul_le ht).2 h₁)
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul ht).2 h₂))

/-- Iterate a public level using explicit fuel and the next representative.
    Each recursive call consumes one representative and advances by one
    stride. No list is traversed to determine the loop bound. -/
def foldBins {A : Type*} (step : Bin → A → A) (n t : ℕ) : ℕ → ℕ → A → A
  | 0, _, acc => acc
  | fuel+1, offset, acc =>
    foldBins step n t fuel (offset+t) (step ⟨n+offset,min t (n-offset)⟩ acc)

def foldLevel {A : Type*} (d q : ℕ) (step : Bin → A → A) (initial : A) : A :=
  foldBins step (span q) (stride d q) (count d q) 0 initial

/-- Higher-level fuel is also explicit. The two exceptional modes are
    outside this loop and can be charged separately. -/
def foldLevels {A : Type*} (d : ℕ) (step : Bin → A → A) : ℕ → ℕ → A → A
  | 0, _, initial => initial
  | fuel+1, q, initial => foldLevels d step fuel (q+1) (foldLevel d q step initial)

theorem foldBins_count (n t fuel offset initial : ℕ) :
    foldBins (fun _ acc => acc+1) n t fuel offset initial = initial+fuel := by
  induction fuel generalizing initial offset with
  | zero => exact (Nat.add_zero _).symm
  | succ f ih =>
    rw [foldBins, ih]
    omega

theorem foldLevels_count_le (d fuel q initial : ℕ) (hd : 0 < d) :
    foldLevels d (fun _ acc => acc+1) fuel q initial ≤ initial+fuel*(2*d) := by
  induction fuel generalizing q initial with
  | zero => simp [foldLevels]
  | succ f ih =>
    rw [foldLevels, foldLevel, foldBins_count, Nat.succ_mul]
    have h := ih (q+1) (initial+count d q)
    have hb := count_le d q hd
    omega

/-- Sum of the width of each visited frequency bin in one level. -/
theorem foldBins_width (n t fuel offset initial : ℕ) :
    foldBins (fun b acc => acc+b.width) n t fuel offset initial =
      initial + min (fuel*t) (n-offset) := by
  induction fuel generalizing offset initial with
  | zero => simp [foldBins]
  | succ f ih =>
    rw [foldBins, ih, Nat.succ_mul]
    change initial + min t (n-offset) + min (f*t) (n-(offset+t)) =
      initial+min (f*t+t) (n-offset)
    omega

theorem level_width (d q : ℕ) :
    foldLevel d q (fun b acc => acc+b.width) 0 = span q := by
  rw [foldLevel, foldBins_width, Nat.zero_add, Nat.sub_zero]
  have h := (Nat.div_lt_iff_lt_mul (stride_pos d q)).mp
    (Nat.lt_succ_self ((span q-1)/stride d q))
  change span q-1 < count d q*stride d q at h
  have hn := span_pos q
  exact min_eq_right (by omega)


/-- The positive representatives cover precisely all frequencies below
    Nyquist when the public stage count is k-1. -/
theorem below_nyquist (d k r : ℕ) (h₀ : 0 < r) (h₁ : r < 2^(k-1)) :
    ∃ q < k-1, ∃ i < count d q, (bin d q i).first ≤ r ∧
      r < (bin d q i).first+(bin d q i).width := by
  let q := r.log2
  have hq : q < k-1 := (Nat.log2_lt h₀.ne').2 h₁
  have hr₀ : span q ≤ r := (Nat.le_log2 h₀.ne').1 le_rfl
  have hr₁ : r < 2*span q := by
    have h := (Nat.log2_lt h₀.ne').1 (Nat.lt_succ_self q)
    rw [Nat.pow_succ,Nat.mul_comm] at h
    exact h
  obtain ⟨hi,hl,hu⟩ := bin_cover d q r hr₀ hr₁
  exact ⟨q,hq,_,hi,hl,hu⟩

end QuantumScientificComputing.WetDryQuantumInverseScale.FrequencyBlocks
