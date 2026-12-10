module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Raw coherent access induces the actual marked phase on the modular row space.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle

open Real
open scoped BigOperators

noncomputable section

/-- The phase computed by the XOR circuit acts on each row amplitude and its
    scratch returns to zero by phase_compute_uncompute. -/
def rawPhase {n : ℕ} (mark : Option (ZMod n)) (v : ZMod n → ℝ) (r : ZMod n) : ℝ :=
  if rawWord mark (candidate r) 0 then -v r else v r

/-- Reflection about the prepared uniform row state. -/
def rowReflection {n : ℕ} [NeZero n] (v : ZMod n → ℝ) (r : ZMod n) : ℝ :=
  (2/(n : ℝ)) * (∑ j, v j) - v r

/-- Iteration of the circuit with no hidden dependence in its schedule. -/
def rowExecution {n : ℕ} [NeZero n] (mark : Option (ZMod n)) : ℕ → ZMod n → ℝ
  | 0 => fun _ => 1/√(n : ℝ)
  | j+1 => rowReflection (rawPhase mark (rowExecution mark j))

/-- Embed the normalized marked and unmarked directions into the real row space. -/
def pairState {n : ℕ} (m : ZMod n) (a b : ℝ) (r : ZMod n) : ℝ :=
  if r = m then a else b / √((n : ℝ)-1)

/-- The prepared uniform state has the usual normalized amplitudes in the marked plane. -/
theorem row_angles {N : ℝ} (hN : 1 < N) :
    let w := arcsin (1/√N)
    sin w = 1/√N ∧ cos w = √(N-1)/√N ∧
    sin (2*w) = 2*√(N-1)/N ∧ cos (2*w) = 1-2/N := by
  intro w
  have h0 : 0 < N := by linarith
  have hs : 0 < √N := sqrt_pos.mpr h0
  have hs1 : 1 ≤ √N := by simpa using sqrt_le_sqrt (show 1 ≤ N by linarith)
  have hs2 : (√N)^2 = N := sq_sqrt h0.le
  have hd : 0 ≤ 1/√N := by positivity
  have hsin : sin w = 1/√N :=
    sin_arcsin (by linarith) ((div_le_iff₀ hs).2 (by simpa using hs1))
  have harg : 1 - (1/√N)^2 = (N-1)/N := by
    rw [div_pow, one_pow, hs2]
    field_simp
  have hcos : cos w = √(N-1)/√N := by
    change cos (arcsin (1/√N)) = _
    rw [cos_arcsin, harg, sqrt_div (by linarith)]
  refine ⟨hsin,hcos,?_,?_⟩
  · rw [sin_two_mul, hsin, hcos]
    calc
      _ = 2*√(N-1)/(√N)^2 := by field_simp
      _ = _ := by rw [hs2]
  · rw [cos_two_mul_eq_one_sub, hsin, div_pow, one_pow, hs2]
    ring

/-- The actual raw XOR gate flips only the marked row's phase, regardless of
    the unknown location. -/
theorem rawPhase_pair {n : ℕ} (hn : 32 ≤ n) (m : ZMod n) (a b : ℝ) :
    rawPhase (some m) (pairState m a b) = pairState m (-a) b := by
  funext r
  unfold rawPhase pairState
  rw [candidate_bit hn]
  by_cases h : r = m
  · simp [h]
  · have hh := Ne.symm h
    simp [h,hh]

/-- The sum of a plane state consists of one marked amplitude and the
    appropriately normalized unmarked contribution. -/
theorem pairState_sum {n : ℕ} [NeZero n] (hn : 32 ≤ n) (m : ZMod n) (a b : ℝ) :
    (∑ r, pairState m a b r) = a + √((n : ℝ)-1)*b := by
  classical
  have hc : ((Finset.univ : Finset (ZMod n)).erase m).card = n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, ZMod.card]
  have hnm : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega), Nat.cast_one]
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √((n : ℝ)-1) := sqrt_pos.mpr (by linarith)
  have hs2 : (√((n : ℝ)-1))^2 = (n : ℝ)-1 := sq_sqrt (by linarith)
  rw [← Finset.sum_erase_add Finset.univ (pairState m a b) (Finset.mem_univ m)]
  have he : (∑ r ∈ (Finset.univ : Finset (ZMod n)).erase m, pairState m a b r) =
      ∑ _r ∈ (Finset.univ : Finset (ZMod n)).erase m, b / √((n : ℝ)-1) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [pairState, ite_eq_right (Finset.mem_erase.mp hr).1]
  rw [he, Finset.sum_const, hc, nsmul_eq_mul, hnm, pairState, ite_eq_left rfl]
  set s := √((n : ℝ)-1)
  rw [← hs2]
  field_simp [hs.ne']
  ring

/-- One concrete addressed search iteration is the two-amplitude Grover rotation. -/
theorem rowGrover_step {n : ℕ} [NeZero n] (hn : 32 ≤ n) (m : ZMod n) (a b : ℝ) :
    let w := arcsin (1/√(n : ℝ))
    rowReflection (rawPhase (some m) (pairState m a b)) =
      pairState m (cos (2*w)*a+sin (2*w)*b) (cos (2*w)*b-sin (2*w)*a) := by
  intro w
  rw [rawPhase_pair hn]
  funext r
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 < √((n : ℝ)-1) := sqrt_pos.mpr (by linarith)
  have hs2 : (√((n : ℝ)-1))^2 = (n : ℝ)-1 := sq_sqrt (by linarith)
  obtain ⟨_,_,hsin,hcos⟩ := row_angles (N := (n : ℝ)) (by linarith)
  change sin (2*w) = _ at hsin
  change cos (2*w) = _ at hcos
  rw [rowReflection, pairState_sum hn, hsin,hcos]
  by_cases h : r = m
  · simp only [pairState, h, ite_true]
    ring
  · simp only [pairState, h, ite_false]
    field_simp [hn0.ne', hs.ne']
    nlinarith only [congrArg (fun x : ℝ => 2*b*x) hs2]

/-- The exact raw circuit realizes the real Grover amplitudes for all marked
    rows with the same preparation, schedule, and scratch behavior. -/
theorem rowExecution_eq {n : ℕ} [NeZero n] (hn : 32 ≤ n) (m : ZMod n) (j : ℕ) :
    let w := arcsin (1/√(n : ℝ))
    rowExecution (some m) j =
      pairState m (RoundedSearch.grover w j).1 (RoundedSearch.grover w j).2 := by
  intro w
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √((n : ℝ)-1) := sqrt_pos.mpr (by linarith)
  have hS : 0 < √(n : ℝ) := sqrt_pos.mpr (by linarith)
  induction j with
  | zero =>
    obtain ⟨hsin,hcos,_,_⟩ := row_angles (N := (n : ℝ)) (by linarith)
    change sin w = _ at hsin
    change cos w = _ at hcos
    funext r
    rw [rowExecution, RoundedSearch.grover, pairState, hsin,hcos]
    split
    · rfl
    · field_simp [hs.ne', hS.ne']
  | succ j ih =>
    rw [rowExecution, ih, rowGrover_step hn, RoundedSearch.grover]

/-- The same scheduled circuit achieves the promised success on every raw
    singleton oracle, charging its real trace rather than supplied cost fields. -/
theorem raw_search_certificate {n : ℕ} [NeZero n] (hn : 32 ≤ n) (bits : ℕ) :
    let ω := arcsin (1/√(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    let trace := searchTrace bits rounds
    (∀ m : ZMod n, 2/3 ≤ (rowExecution (some m) rounds m)^2) ∧
    (∀ r : ZMod n, rawWord none (candidate r) 0 = false) ∧
    trace.count .rawXor = 2*rounds+1 ∧ trace.length = bits+rounds*(4+2*bits)+2 := by
  dsimp only
  refine ⟨?_, ?_, searchTrace_raw_count _ _, searchTrace_length _ _⟩
  · intro m
    rw [rowExecution_eq hn, pairState, ite_eq_left rfl]
    have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := RoundedSearch.grover_probability (n := (n : ℝ)) (by linarith)
    have hr : 1/(n : ℝ) ≤ 1/32 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hnR
    linarith only [hs,hr]
  · intro r
    simp [candidate_bit hn]

/-- The same program's exact XOR count is strictly below the randomized
    classical raw-edge lower bound on all sufficiently large admissible grids. -/
theorem grid_search_vs_classical {n : ℕ} [NeZero n] {S : Type} [Fintype S]
    (hn : 256 ≤ n) (bits q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (depth : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ m, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some m)) :
    let ω := arcsin (1/√(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    (∀ m : ZMod n, 2/3 ≤ (rowExecution (some m) rounds m)^2) ∧
    (searchTrace bits rounds).count .rawXor < q := by
  have hn' : 32 ≤ n := by omega
  have hclass := grid_classical_lower trees weight q depth nonneg total empty hit
  obtain ⟨hquant,_,hc,_⟩ := raw_search_certificate hn' bits
  refine ⟨hquant, ?_⟩
  rw [hc]
  have hnR : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (16 : ℝ) ≤ √(n : ℝ) := by
    have h := sqrt_le_sqrt hnR
    rw [show √(256 : ℝ) = 16 by
      rw [show (256 : ℝ) = 16^2 by norm_num, sqrt_sq (by norm_num)]] at h
    exact h
  have hsq : (√(n : ℝ))^2 = n := sq_sqrt (by positivity)
  have h16 := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (n : ℝ))
  have hr := RoundedSearch.grover_rounds_upper (n := (n : ℝ)) (by linarith)
  have hclassR : (n : ℝ) ≤ 4*q := by exact_mod_cast hclass
  have hlt : 2*(↑⌊π/(4*arcsin (1/√(n : ℝ)))⌋₊ : ℝ)+1 < q := by
    nlinarith only [hs, hsq, h16, hr, hclassR]
  exact_mod_cast hlt

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle
