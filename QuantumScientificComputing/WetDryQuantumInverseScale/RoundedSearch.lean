module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CubicReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Rounded Schur updates and the charged, verified single-mark Grover readout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch
open scoped BigOperators
open Real

noncomputable section

/-- Truncation to a fixed dyadic grid, including for negative numbers. -/
def truncate (bits : ℕ) (x : ℝ) : ℝ :=
  (⌊x * (2 : ℝ)^bits⌋ : ℝ) / (2 : ℝ)^bits

/-- One fixed-point truncation costs less than one unit on its grid. -/
theorem truncate_error (bits : ℕ) (x : ℝ) :
    |truncate bits x - x| ≤ 1 / (2 : ℝ)^bits := by
  have hp : 0 < (2 : ℝ)^bits := by positivity
  have hlo := Int.lt_floor_add_one (x * (2 : ℝ)^bits)
  have hhi := Int.floor_le (x * (2 : ℝ)^bits)
  unfold truncate
  rw [abs_le]
  constructor
  · have hh : x - 1 / (2 : ℝ)^bits <
        (⌊x * (2 : ℝ)^bits⌋ : ℝ) / (2 : ℝ)^bits := by
      apply (lt_div_iff₀ hp).2
      rw [sub_mul, div_mul_cancel₀ _ hp.ne']
      linarith
    linarith
  · have hh := (div_le_iff₀ hp).2 hhi
    linarith [show 0 ≤ 1 / (2 : ℝ)^bits by positivity]

/-- One exact Schur update of a retained entry. -/
def schurEntry (a b c x : ℝ) : ℝ := a - b * c / x

/-- Positive pivot bounds give an explicit forward error for one scalar Schur update. -/
theorem schurEntry_error (a b c x A B C X M ε : ℝ)
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hx : 1 ≤ x) (hX : 1 / 2 ≤ X)
    (hb : |b| ≤ M) (hC : |C| ≤ M)
    (ha : |A - a| ≤ ε) (hB : |B - b| ≤ ε) (hc : |C - c| ≤ ε)
    (hP : |X - x| ≤ ε) :
    |schurEntry A B C X - schurEntry a b c x| ≤
      (1 + 3 * M + 2 * M^2) * ε := by
  have hM0 : 0 ≤ M := by linarith
  have hx' : 0 < x := by linarith
  have hX' : 0 < X := by linarith
  have hright : |b*C * (X-x) / (X*x)| ≤ 2*M^2*ε := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hX' hx')]
    apply (div_le_iff₀ (mul_pos hX' hx')).2
    have hh := mul_le_mul (mul_le_mul hb hC (abs_nonneg _) hM0)
      hP (abs_nonneg _) (mul_nonneg hM0 hM0)
    have hh' : 1 / 2 ≤ X*x :=
      hX.trans (by nlinarith [mul_nonneg hX'.le (sub_nonneg.mpr hx)])
    have hh'' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*M^2*ε by positivity)
    nlinarith only [hh, hh'']
  have hcross : |b*(C-c) / x| ≤ M*ε := by
    rw [abs_div, abs_mul, abs_of_pos hx']
    apply (div_le_iff₀ hx').2
    exact (mul_le_mul hb hc (abs_nonneg _) hM0).trans
      (by nlinarith [mul_nonneg (mul_nonneg hM0 hε) (sub_nonneg.mpr hx)])
  have hfirst : |(B-b)*C / X| ≤ 2*M*ε := by
    rw [abs_div, abs_mul, abs_of_pos hX']
    apply (div_le_iff₀ hX').2
    have hh := mul_le_mul hB hC (abs_nonneg _) hε
    have hh' := mul_le_mul_of_nonneg_left hX (show 0 ≤ 2*M*ε by positivity)
    nlinarith only [hh, hh']
  unfold schurEntry
  rw [show A - B*C/X - (a-b*c/x) =
      ((A-a) - (B-b)*C/X) + (b*C*(X-x)/(X*x) - b*(C-c)/x) by
    field_simp [hx'.ne', hX'.ne']
    ring]
  have hsum := (abs_add_le ((A-a) - (B-b)*C/X)
    (b*C*(X-x)/(X*x) - b*(C-c)/x)).trans
    (add_le_add (abs_sub _ _) (abs_sub _ _))
  nlinarith only [hsum, hfirst, hright, hcross, ha]

/-- Local error plus dyadic rounding amplifies at most geometrically in the depth. -/
theorem elimination_error (bits depth : ℕ) (K : ℝ) (err : ℕ → ℝ)
    (hK : 1 ≤ K) (hfirst : err 0 ≤ 1 / (2 : ℝ)^bits)
    (hstep : ∀ i < depth, err (i+1) ≤ K * err i + 1 / (2 : ℝ)^bits) :
    err depth ≤ (K+1)^depth / (2 : ℝ)^bits := by
  have hpos : 0 < (2 : ℝ)^bits := by positivity
  have go : ∀ i ≤ depth, err i ≤ (K+1)^i / (2 : ℝ)^bits := by
    intro i
    induction i with
    | zero => simpa using hfirst
    | succ i ih =>
      intro hi
      have hpow : 1 ≤ (K+1)^i := one_le_pow₀ (by linarith)
      calc
        err (i+1) ≤ K * err i + 1 / (2 : ℝ)^bits := hstep i (by omega)
        _ ≤ K * ((K+1)^i / (2 : ℝ)^bits) + (K+1)^i / (2 : ℝ)^bits :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
            (div_le_div_of_nonneg_right hpow hpos.le)
        _ = _ := by rw [pow_succ]; ring
  exact go depth le_rfl

/-- A sufficient number of fraction bits makes the final error at most the budget. -/
theorem elimination_precision (bits depth : ℕ) (K ζ : ℝ) (err : ℕ → ℝ)
    (hK : 1 ≤ K) (hbits : (K+1)^depth ≤ ζ * (2 : ℝ)^bits)
    (hfirst : err 0 ≤ 1 / (2 : ℝ)^bits)
    (hstep : ∀ i < depth, err (i+1) ≤ K * err i + 1 / (2 : ℝ)^bits) :
    err depth ≤ ζ :=
  (elimination_error bits depth K err hK hfirst hstep).trans
    ((div_le_iff₀ (by positivity)).2 hbits)

/-- Marked and unmarked amplitudes after the specified number of reflections. -/
def grover (ω : ℝ) : ℕ → ℝ × ℝ
  | 0 => (sin ω, cos ω)
  | m+1 =>
    let v := grover ω m
    (cos (2*ω)*v.1 + sin (2*ω)*v.2, cos (2*ω)*v.2 - sin (2*ω)*v.1)

/-- The Grover operation rotates the two amplitudes by twice the initial angle. -/
theorem grover_angle (ω : ℝ) (m : ℕ) :
    grover ω m = (sin ((2*(m : ℝ)+1)*ω), cos ((2*(m : ℝ)+1)*ω)) := by
  induction m with
  | zero => simp [grover]
  | succ m ih =>
    rw [grover, ih]
    push_cast
    rw [show (2*((m : ℝ)+1)+1)*ω = (2*(m : ℝ)+1)*ω+2*ω by ring, sin_add, cos_add]
    congr 1 <;> ring

/-- Taking the floor of the ideal quarter-period leaves at most one initial angle of error. -/
theorem grover_floor_angle {ω : ℝ} (hω : 0 < ω) :
    let m := ⌊π/(4*ω)⌋₊
    |(2*(m : ℝ)+1)*ω - π/2| ≤ ω := by
  dsimp
  rw [abs_le]
  have hp : 0 < 4*ω := by positivity
  have hlo := Nat.floor_le (show 0 ≤ π/(4*ω) by positivity)
  have hhi := Nat.lt_floor_add_one (π/(4*ω))
  have hl := (le_div_iff₀ hp).1 hlo
  have hh := (div_lt_iff₀ hp).1 hhi
  constructor <;> linarith only [hl, hh]

/-- The exact two-amplitude circuit succeeds with probability at least one minus the reciprocal size. -/
theorem grover_probability {n : ℝ} (hn : 1 ≤ n) :
    let ω := arcsin (1 / √n)
    let m := ⌊π/(4*ω)⌋₊
    1 - 1/n ≤ (grover ω m).1^2 := by
  dsimp
  set ω := arcsin (1 / √n) with hω
  have hn0 : 0 < n := by linarith
  have hs : 0 < √n := sqrt_pos.2 hn0
  have hs1 : 1 ≤ √n := by
    calc
      1 = √1 := by norm_num
      _ ≤ _ := sqrt_le_sqrt hn
  have hd0 : 0 < 1 / √n := by positivity
  have hd1 : 1 / √n ≤ 1 := (div_le_iff₀ hs).2 (by simpa using hs1)
  have hω0 : 0 < ω := by
    rw [hω, ← arcsin_zero]
    exact arcsin_lt_arcsin (by norm_num) hd0 hd1
  have hω1 : ω ≤ π/2 := arcsin_le_pi_div_two _
  rw [grover_angle]
  let θ := (2*(↑⌊π/(4*ω)⌋₊ : ℝ)+1)*ω
  change 1 - 1/n ≤ sin θ ^ 2
  have he : |θ-π/2| ≤ ω := grover_floor_angle hω0
  have hangle : |θ-π/2| ≤ π/2 := he.trans hω1
  have hsn : sin |θ-π/2| ≤ sin ω :=
    strictMonoOn_sin.monotoneOn
      ⟨by linarith [abs_nonneg (θ-π/2), pi_pos], hangle⟩
      ⟨by linarith [pi_pos], hω1⟩ he
  have hsa : 0 ≤ sin |θ-π/2| :=
    sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
  have hsq : sin |θ-π/2| ^ 2 ≤ sin ω ^ 2 := by
    exact pow_le_pow_left₀ hsa hsn _
  have hy : sin θ ^ 2 + sin |θ-π/2| ^ 2 = 1 := by
    have hsquare : sin |θ-π/2| ^ 2 = sin (θ-π/2) ^ 2 := by
      rcases abs_cases (θ-π/2) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, sin_neg, neg_sq]
    rw [hsquare, sin_sub]
    simp [sin_sq_add_cos_sq]
  have hsin : sin ω = 1 / √n := sin_arcsin (by linarith) hd1
  have herr : sin ω ^ 2 = 1/n := by
    rw [hsin, div_pow, one_pow, sq_sqrt hn0.le]
  linarith only [hy, herr, hsq]

/-- The phase computation and its inverse cost two accesses; the final query verifies the candidate. -/
def rawQueries (rounds : ℕ) : ℕ := 2 * rounds + 1

/-- Charge public readout, raw accesses, and all per-round and verification work. -/
def totalWork (rounds precompute perRound verify oracle : ℕ) : ℕ :=
  precompute + rounds * perRound + verify + rawQueries rounds * oracle

/-- The verified Grover circuit selects the promised finite-precision scalar
    and separates from the classical cost whenever the charged work is below its lower bound. -/
theorem readout_cost_separation (n precompute perRound verify oracle q : ℕ)
    (J₀ J₁ x₀ x₁ δ : ℝ)
    (hn : 32 ≤ n) (hgap : 2*δ < J₀-J₁)
    (ha : |x₀-J₀| ≤ δ) (hb : |x₁-J₁| ≤ δ)
    (classical : n ≤ 4*q) :
    let ω := arcsin (1 / √(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    let markedSuccess := if |x₁-J₁| ≤ δ then (grover ω rounds).1^2 else 0
    let emptySuccess : ℝ := if |x₀-J₀| ≤ δ then 1 else 0
    2/3 ≤ markedSuccess ∧ 2/3 ≤ emptySuccess ∧
      ¬x₀ < (J₀+J₁)/2 ∧ x₁ < (J₀+J₁)/2 ∧
      (4 * totalWork rounds precompute perRound verify oracle < n →
        totalWork rounds precompute perRound verify oracle < q) := by
  dsimp only
  simp only [ite_eq_left hb, ite_eq_left ha]
  have h32 : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by linarith
  have hp := grover_probability h1
  dsimp only at hp
  have hrecip : 1 / (n : ℝ) ≤ 1/32 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) h32
  exact ⟨by linarith only [hp, hrecip], by norm_num,
    (midpoint_decision hgap).1 ha, (midpoint_decision hgap).2 hb,
    fun h => by omega⟩

/-- The physical no-mark and marked numbers use the same rounded baseline and gap. -/
def roundedOutputs (bits : ℕ) (baseline gap : ℝ) : ℝ × ℝ :=
  (truncate bits baseline, truncate bits (baseline-gap))

/-- A baseline and a rank-one gap known to one-quarter of the target accuracy,
    followed by one dyadic truncation, meet both physical error budgets. -/
theorem roundedOutputs_error (bits : ℕ) (J₀ J₁ baseline gap δ : ℝ) (hδ : 0 ≤ δ)
    (hbits : 1 / (2 : ℝ)^bits ≤ δ/4)
    (hb : |baseline-J₀| ≤ δ/4) (hg : |gap-(J₀-J₁)| ≤ δ/4) :
    |(roundedOutputs bits baseline gap).1-J₀| ≤ δ ∧
      |(roundedOutputs bits baseline gap).2-J₁| ≤ δ := by
  have hbase := (truncate_error bits baseline).trans hbits
  have hsum := (truncate_error bits (baseline-gap)).trans hbits
  unfold roundedOutputs
  constructor
  · dsimp
    rw [show truncate bits baseline-J₀ = (truncate bits baseline-baseline)+(baseline-J₀) by ring]
    linarith only [abs_add_le (truncate bits baseline-baseline) (baseline-J₀), hδ, hbase, hb]
  · dsimp
    rw [show truncate bits (baseline-gap)-J₁ =
        (truncate bits (baseline-gap)-(baseline-gap))+((baseline-J₀)-(gap-(J₀-J₁))) by ring]
    have h := abs_add_le (truncate bits (baseline-gap)-(baseline-gap))
      ((baseline-J₀)-(gap-(J₀-J₁)))
    have hsub := abs_sub (baseline-J₀) (gap-(J₀-J₁))
    linarith only [h, hsub, hδ, hsum, hb, hg]

/-- The exact reflection schedule has at most the square root of the number of rows. -/
theorem grover_rounds_upper {n : ℝ} (hn : 1 ≤ n) :
    (↑⌊π/(4*arcsin (1 / √n))⌋₊ : ℝ) ≤ √n := by
  have hn0 : 0 < n := by linarith
  have hs : 0 < √n := sqrt_pos.2 hn0
  have hs1 : 1 ≤ √n := by
    simpa using sqrt_le_sqrt (show (1 : ℝ) ≤ n from hn)
  have hd : 0 < 1 / √n := by positivity
  have hdu : 1 / √n ≤ 1 := (div_le_iff₀ hs).2 (by simpa using hs1)
  let ω := arcsin (1 / √n)
  have hw : 0 ≤ ω := by
    unfold ω
    rw [← arcsin_zero]
    exact arcsin_le_arcsin hd.le
  have ha := sin_le hw
  rw [show sin ω = 1 / √n from sin_arcsin (by linarith) hdu] at ha
  have hw' : 0 < 4*ω := mul_pos (by norm_num) (hd.trans_le ha)
  have h := Nat.floor_le (show 0 ≤ π/(4*ω) by positivity)
  apply h.trans
  apply (div_le_iff₀ hw').2
  have hh := (div_le_iff₀ hs).1 ha
  linarith only [hh, pi_lt_four]

/-- The rounded outputs, verified two-amplitude search, and paid work comparison
    use the same physical gap, accuracy, schedule and classical lower bound. -/
theorem rounded_readout_cost_separation (n bits precompute perRound verify oracle q : ℕ)
    (J₀ J₁ baseline gap δ : ℝ)
    (hn : 32 ≤ n) (hδ : 0 ≤ δ) (hgap : 2*δ < J₀-J₁)
    (hbits : 1/(2 : ℝ)^bits ≤ δ/4)
    (hb : |baseline-J₀| ≤ δ/4) (hg : |gap-(J₀-J₁)| ≤ δ/4)
    (classical : n ≤ 4*q) :
    let outputs := roundedOutputs bits baseline gap
    let ω := arcsin (1 / √(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    |outputs.1-J₀| ≤ δ ∧ |outputs.2-J₁| ≤ δ ∧
      2/3 ≤ (grover ω rounds).1^2 ∧
      (rawQueries rounds : ℝ) ≤ 2*√(n : ℝ)+1 ∧
      (4 * totalWork rounds precompute perRound verify oracle < n →
        totalWork rounds precompute perRound verify oracle < q) := by
  obtain ⟨h₀,h₁⟩ := roundedOutputs_error bits J₀ J₁ baseline gap δ hδ hbits hb hg
  have h := readout_cost_separation n precompute perRound verify oracle q J₀ J₁
    (roundedOutputs bits baseline gap).1 (roundedOutputs bits baseline gap).2
    δ hn hgap h₀ h₁ classical
  dsimp only at h ⊢
  simp only [ite_eq_left h₁, ite_eq_left h₀] at h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr := grover_rounds_upper hn'
  refine ⟨h₀,h₁,h.1, ?_,h.2.2.2.2⟩
  unfold rawQueries
  push_cast
  linarith

/-- The raw spectral upper comparison bounds the actual contact denominator
    in terms of the same cylinder's Green expression. -/
theorem contact_denominator_upper (n : ℕ) (τ a kernel : ℝ)
    (hn : 0 < n) (ht : 64 ≤ τ) (hk : kernel ≤ 8192)
    (hmodal : τ*(a-kernel) ≤ 112 * (n : ℝ)^2 * CylinderContact.green n + 28) :
    16 + τ*a ≤ 8200 * (τ + ∑ r ∈ Finset.range n, 1/((r : ℝ)+1)) := by
  let H := ∑ r ∈ Finset.range n, 1 / ((r : ℝ)+1)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale : 0 ≤ 112 * (n : ℝ)^2 := by positivity
  have he := mul_le_mul_of_nonneg_left (CylinderContact.green_upper hn) hscale
  change _ ≤ 112 * (n : ℝ)^2 * (3 / (n : ℝ)^2 * H) at he
  have he' : 112 * (n : ℝ)^2 * (3 / (n : ℝ)^2 * H) = 336 * H := by
    field_simp
    ring
  rw [he'] at he
  have htk := mul_le_mul_of_nonneg_left hk (show 0 ≤ τ by linarith)
  change 16+τ*a ≤ 8200*(τ+H)
  linarith only [hmodal, he, htk, ht, hH]

/-- A finite-grid raw contact solve has the advertised fixed-step error window
    after the cylinder comparison and the harmonic budget are applied. -/
theorem fixed_cubic_gap (n k : ℕ) (a f y J₀ J₁ kernel : ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hk : kernel ≤ 8192) (hf : 1/16 ≤ f)
    (hmodal : 64*(a-kernel) ≤ 112 * (n : ℝ)^2 * CylinderContact.green n + 28)
    (hH : (∑ r ∈ Finset.range n, 1/((r : ℝ)+1)) ≤ (k : ℝ)+1)
    (hy : (16+64*a)*y = 16*f) (hj : J₁ = J₀-(64/16)*f*y) :
    2 * (1 / (2^24 * ((k : ℝ)+2))) < J₀-J₁ := by
  let H := ∑ r ∈ Finset.range n, 1 / ((r : ℝ)+1)
  let δ := 1 / (2^24 * ((k : ℝ)+2))
  have hgap := CubicReadout.rank_one_drop 64 a f y J₀ J₁ (by norm_num) ha hy hj
  have hd := contact_denominator_upper n 64 a kernel hn (by norm_num) hk hmodal
  change 16 + 64*a ≤ 8200*(64+H) at hd
  have hf2 : (1/256 : ℝ) ≤ f^2 := by nlinarith only [hf, sq_nonneg (f-1/16)]
  have hd0 : 0 < 16 + 64*a := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  change 2*δ < J₀-J₁
  rw [hgap]
  apply (lt_div_iff₀ hd0).2
  have hbound := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*δ by positivity)
  have hnum : (2*δ)*(8200*(64+H)) < 64*(1/256 : ℝ) := by
    have hh : H ≤ (k : ℝ)+1 := hH
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    dsimp [δ]
    have hpositive : 0 < (2 : ℝ)^24*((k : ℝ)+2) := by positivity
    rw [show 2 * (1 / (2^24*((k : ℝ)+2))) * (8200*(64+H)) =
      (16400*(64+H)) / (2^24*((k : ℝ)+2)) by ring]
    exact (div_lt_iff₀ hpositive).2 (by norm_num; linarith only [hh, hk0])
  linarith only [hbound, hnum, hf2]

/-- The explicit square-root ledger bounds the total work of the same verified
    circuit whose marked amplitude is used for success. -/
theorem search_work_upper {n : ℝ} (hn : 1 ≤ n) (precompute perRound verify oracle : ℕ) :
    let rounds := ⌊π/(4*arcsin (1/√n))⌋₊
    (totalWork rounds precompute perRound verify oracle : ℝ) ≤
      (precompute : ℝ) + √n * perRound + verify + (2*√n+1) * oracle := by
  dsimp only
  have hr := grover_rounds_upper hn
  unfold totalWork rawQueries
  push_cast
  have hround := mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤ (perRound : ℝ) by positivity)
  have horacle := mul_le_mul_of_nonneg_right
    (show 2*(↑⌊π/(4*arcsin (1/√n))⌋₊ : ℝ)+1 ≤ 2*√n+1 by linarith)
    (show (0 : ℝ) ≤ (oracle : ℝ) by positivity)
  linarith only [hround, horacle]

/-- The fixed-step cubic solve and raw-edge decision trees share the same
    physical readout contract, including the actual dyadic outputs and paid work. -/
theorem fixed_cubic_search_of_solve {E : Type*} {Row Addr S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Row] [Fintype Row] [Fintype S]
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ) (b d x : E)
    (left right : Addr → Row) (trees : S → QueryTree Addr) (weight : S → ℝ)
    (k bits precompute perRound verify oracle q : ℕ) (kernel baseline gap : ℝ)
    (inverse : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (solve : base x + ((64 : ℝ)/16 * contact x) • d = b)
    (hn : 32 ≤ Fintype.card Row)
    (ha : 0 ≤ contact (inv d)) (hk : kernel ≤ 8192) (hf : 1/16 ≤ contact (inv b))
    (hmodal : 64*(contact (inv d)-kernel) ≤
      112 * (Fintype.card Row : ℝ)^2 * CylinderContact.green (Fintype.card Row) + 28)
    (hH : (∑ r ∈ Finset.range (Fintype.card Row), 1/((r : ℝ)+1)) ≤ (k : ℝ)+1)
    (hbits : 1/(2 : ℝ)^bits ≤ (1 / (2^24 * ((k : ℝ)+2)))/4)
    (hb : |baseline-observe (inv b)| ≤ (1 / (2^24 * ((k : ℝ)+2)))/4)
    (hg : |gap-(observe (inv b)-observe x)| ≤ (1 / (2^24 * ((k : ℝ)+2)))/4)
    (depth : ∀ s, (trees s).depth ≤ q)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance (fun a => ({left a, right a} : Finset Row)) trees weight none ≤ 1/3)
    (hit : ∀ m, 2/3 ≤ QueryTree.acceptance (fun a => ({left a, right a} : Finset Row)) trees weight (some m)) :
    let n := Fintype.card Row
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let ω := arcsin (1 / √(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    let outputs := roundedOutputs bits baseline gap
    |outputs.1-observe (inv b)| ≤ δ ∧ |outputs.2-observe x| ≤ δ ∧
    2/3 ≤ (grover ω rounds).1^2 ∧
    (rawQueries rounds : ℝ) ≤ 2*√(n : ℝ)+1 ∧
    ((precompute : ℝ) + √(n : ℝ)*perRound + verify + (2*√(n : ℝ)+1)*oracle < (n : ℝ)/4 →
      totalWork rounds precompute perRound verify oracle < q) := by
  let n := Fintype.card Row
  let δ : ℝ := 1/(2^24*((k : ℝ)+2))
  obtain ⟨hy, hj⟩ := CubicReadout.rank_one_equations base inv contact observe b d x 64
    inverse reciprocal solve
  have hgap := fixed_cubic_gap n k (contact (inv d)) (contact (inv b)) (contact x)
    (observe (inv b)) (observe x) kernel (by omega) ha hk hf hmodal hH hy hj
  have hclassical := CubicReadout.edge_query_lower_bound left right trees weight q
    depth nonneg total empty hit
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ⟨h₀, h₁, hsuccess, hquery, hcost⟩ :=
    rounded_readout_cost_separation n bits precompute perRound verify oracle q
      (observe (inv b)) (observe x) baseline gap δ hn (by unfold δ; positivity)
      hgap hbits hb hg hclassical
  refine ⟨h₀, h₁, hsuccess, hquery, fun h => hcost ?_⟩
  have hwork := (search_work_upper hn' precompute perRound verify oracle).trans_lt h
  have hwork' : (4 * totalWork ⌊π/(4*arcsin (1/√(n : ℝ)))⌋₊
      precompute perRound verify oracle : ℝ) < n := by linarith only [hwork]
  exact_mod_cast hwork'

end

end QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch
