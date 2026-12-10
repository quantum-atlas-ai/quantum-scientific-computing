module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GridCircuit
public import QuantumScientificComputing.WetDryQuantumInverseScale.GridGreen
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurReplay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The search schedule is computed from a public integer square root. The
elimination records use integer arithmetic and are independent of the marked
row. The comparison uses the actual circuit, not a supplied cost parameter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GridEndToEnd

open Real RoundedSearch GridCircuit GridOracle SchurTrace CylinderTrace
open scoped BigOperators

/-- A public integer schedule with enough Grover rotations to certify the
    result. It avoids a comparison involving a transcendental floor. -/
def publicRounds (n : ℕ) : ℕ := 3 * n.sqrt / 4

private theorem sqrt_bounds (n : ℕ) :
    (n.sqrt : ℝ) ≤ √(n : ℝ) ∧ √(n : ℝ) < (n.sqrt : ℝ)+1 := by
  have h₀ : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have h₁ : (n : ℝ) < ((n.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have h₂ := sqrt_le_sqrt h₀
  have h₃ := sqrt_lt_sqrt (by positivity) h₁
  rw [sqrt_sq (by positivity)] at h₂ h₃
  exact ⟨h₂,h₃⟩

private theorem publicRounds_bounds (n : ℕ) :
    (4 : ℝ)*(publicRounds n : ℝ) ≤ 3*(n.sqrt : ℝ) ∧
      3*(n.sqrt : ℝ) < 4*(publicRounds n : ℝ)+4 := by
  have h₀ : 4*publicRounds n ≤ 3*n.sqrt := by unfold publicRounds; omega
  have h₁ : 3*n.sqrt < 4*publicRounds n+4 := by unfold publicRounds; omega
  exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩

private theorem sqrt_large {n : ℕ} (hn : 256 ≤ n) : (16 : ℝ) ≤ √(n : ℝ) := by
  have h : (16 : ℝ)^2 ≤ n := by
    have h' : (256 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num at *
    linarith
  simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)] using sqrt_le_sqrt h

theorem publicRounds_upper {n : ℕ} :
    (publicRounds n : ℝ) ≤ √(n : ℝ) := by
  linarith only [(publicRounds_bounds n).1, (sqrt_bounds n).1,
    Real.sqrt_nonneg (n : ℝ)]

/-- A fixed integer schedule succeeds on each row of the same original
    raw XOR address space. -/
theorem publicRounds_success {n : ℕ} [NeZero n] (hn : 256 ≤ n) (m : ZMod n) :
    2/3 ≤ (rowExecution (some m) (publicRounds n) m)^2 := by
  let s := √(n : ℝ)
  let ω := arcsin (1/s)
  let a : ℝ := 2*(publicRounds n : ℝ)+1
  have hs : 16 ≤ s := sqrt_large hn
  have hpos : 0 < s := by linarith
  have hn32 : 32 ≤ n := by omega
  have hb : 0 ≤ 1/s := by positivity
  have h1 : 1/s ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  have hsin : sin ω = 1/s := sin_arcsin (by linarith) h1
  have hω : 0 ≤ ω := by
    change 0 ≤ arcsin (1/s)
    rw [← arcsin_zero]
    exact arcsin_le_arcsin hb
  have hlow : 1/s ≤ ω := hsin ▸ sin_le hω
  have hhigh : ω ≤ (5/4)/s := by
    let x : ℝ := (5/4)/s
    have hx₀ : 0 ≤ x := by positivity
    have hx₁ : x ≤ 1/8 := by
      apply (div_le_iff₀ hpos).2
      linarith
    have hx₂ : x ≤ π/2 := by linarith [pi_gt_three]
    have hx3 : x*x*x ≤ x/64 := by
      have hx_sq : x*x ≤ (1/8)*(1/8) := mul_le_mul hx₁ hx₁ hx₀ (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hx_sq hx₀]
    have hx4 : 1/s = (4/5)*x := by
      unfold x
      ring
    change arcsin (1/s) ≤ x
    rw [← arcsin_sin (by linarith [pi_pos] : -(π/2) ≤ x) hx₂]
    apply arcsin_le_arcsin
    linarith only [hx₀, hx3, hx4, sin_ge_sub_cube hx₀]
  have ha : 0 ≤ a := by positivity
  have halow : s ≤ a := by
    dsimp only [a]
    linarith only [hs, (sqrt_bounds n).2, (publicRounds_bounds n).2]
  have hahigh : (5/4)*a ≤ 2*s := by
    dsimp only [a]
    linarith only [hs, (sqrt_bounds n).1, (publicRounds_bounds n).1]
  have hθ₀ : 1 ≤ a*ω := calc
    1 = s*(1/s) := by rw [mul_one_div, div_self hpos.ne']
    _ ≤ a*(1/s) := mul_le_mul_of_nonneg_right halow hb
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow ha
  have hθ₁ : a*ω ≤ 2 := calc
    _ ≤ a*((5/4)/s) := mul_le_mul_of_nonneg_left hhigh ha
    _ = ((5/4)*a)/s := by ring
    _ ≤ _ := (div_le_iff₀ hpos).2 hahigh
  have hsn : 5/6 ≤ sin (a*ω) := by
    have hb' : 5/6 ≤ sin 1 := by
      linarith only [sin_ge_sub_cube (show (0 : ℝ) ≤ 1 by norm_num)]
    have hu : (1 : ℝ) ∈ Set.Icc (-(π/2)) (π/2) := by
      exact ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
    by_cases hc : a*ω ≤ π/2
    · exact hb'.trans (strictMonoOn_sin.monotoneOn hu
        ⟨by linarith [pi_pos], hc⟩ hθ₀)
    · rw [← sin_pi_sub]
      exact hb'.trans (strictMonoOn_sin.monotoneOn hu
        ⟨by linarith [pi_gt_three], by linarith⟩ (by linarith [pi_gt_three]))
  have hs2 : (5/6 : ℝ)^2 ≤ sin (a*ω)^2 := pow_le_pow_left₀ (by norm_num) hsn 2
  rw [rowExecution_eq hn32, pairState, ite_eq_left rfl, grover_angle]
  change 2/3 ≤ sin (a*ω)^2
  linarith

private theorem sqrt_gate_margin (k : ℕ) (hk : 24 ≤ k) :
    (128 : ℝ)*(k+1) ≤ √((2 : ℝ)^k) := by
  let h (j : ℕ) := (128 : ℝ)*((24+j : ℕ)+1) ≤ √((2 : ℝ)^(24+j))
  have hstep : ∀ j, h j := by
    intro j
    induction j with
    | zero =>
      change (128 : ℝ)*((24 : ℕ)+1) ≤ √((2 : ℝ)^24)
      rw [show (2 : ℝ)^24 = (4096 : ℝ)^2 by norm_num, sqrt_sq (by norm_num)]
      norm_num
    | succ j ih =>
      dsimp [h] at ih ⊢
      rw [show (24+(j+1) : ℕ) = (24+j)+1 by omega,
        pow_succ (2 : ℝ), sqrt_mul (by positivity)]
      have hs : (5/4 : ℝ) ≤ √2 := by
        have hh := sqrt_le_sqrt (show (5/4 : ℝ)^2 ≤ 2 by norm_num)
        simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 5/4)] using hh
      have hmono := mul_le_mul hs ih (by positivity) (sqrt_nonneg _)
      push_cast at hmono ⊢
      rw [mul_comm (√((2 : ℝ)^(24+j))) (√2)]
      linarith
  simpa only [h, Nat.add_sub_of_le hk] using hstep (k-24)


/-- The fixed, executable search leaves at least half of the classical
    quarter-grid budget for public arithmetic. -/
theorem program_length_lt_eighth (k : ℕ) (hk : 24 ≤ k) :
    8*(program k (publicRounds (2^k))).length < 2^k := by
  rw [program_length]
  let s := √((2 : ℝ)^k)
  have h₀ : 128*((k : ℝ)+1) ≤ s := sqrt_gate_margin k hk
  have h₁ : s^2 = (2 : ℝ)^k := Real.sq_sqrt (by positivity)
  have hs : 1 ≤ s := by linarith
  have hround : (publicRounds (2^k) : ℝ) ≤ s := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,s] using (publicRounds_upper (n := 2^k))
  have hp := mul_le_mul_of_nonneg_right hround (by positivity : 0 ≤ 8*(k : ℝ)+6)
  have hl := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(k : ℝ)+1)
  have hmul := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ s by linarith)
  have ht : 0 < (48*(k : ℝ)+72)*s := by positivity
  have hcost : 8*(2*(k : ℝ)+(publicRounds (2^k) : ℝ)*(8*(k : ℝ)+6)+1) < (2 : ℝ)^k := by
    nlinarith only [hp,hl,hmul,h₁,ht]
  exact_mod_cast hcost

/-- The full elementary search and verification tape fits strictly below
    the randomized raw-query lower bound at every dyadic resolution in this
    range. The same tape is chosen before the empty or singleton instance. -/
theorem public_program_separation {n k : ℕ} [NeZero n] {S : Type} [Fintype S]
    (hn : 256 ≤ n) (dyadic : n = 2^k) (hk : 24 ≤ k) (q : ℕ)
    (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (hquery : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)) :
    let rounds := publicRounds n
    (∀ m : ZMod n, 2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
    (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
    (program k rounds).count .rawXor = 2*rounds+1 ∧
    (program k rounds).length = 2*k+rounds*(8*k+6)+1 ∧
    (program k rounds).length < q := by
  dsimp only
  refine ⟨?_, ?_, program_raw_count _ _, program_length _ _, ?_⟩
  · intro m
    have hs : (((-1 : ℝ)^(publicRounds n))^2) = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [compiledSearch_eq, Equiv.apply_symm_apply, mul_pow, hs, one_mul]
    exact publicRounds_success hn m
  · intro r
    simp [candidate_bit (by omega : 32 ≤ n)]
  · rw [program_length]
    have hq : (n : ℝ) ≤ 4*q := by
      exact_mod_cast grid_classical_lower trees weight q hquery nonneg total empty hit
    let s := √(n : ℝ)
    have hs : 16 ≤ s := sqrt_large hn
    have hsq : s^2 = (n : ℝ) := sq_sqrt (by positivity)
    have hm : 128*((k : ℝ)+1) ≤ s := by
      dsimp only [s]
      rw [dyadic, Nat.cast_pow, Nat.cast_ofNat]
      exact sqrt_gate_margin k hk
    have hRm := publicRounds_upper (n := n)
    have h₀ : 1 ≤ s := by linarith
    have h₁ : 0 ≤ 8*(k : ℝ)+6 := by positivity
    have h₂ : 0 ≤ 2*(k : ℝ)+1 := by positivity
    have hcost : 2*(k : ℝ)+(publicRounds n : ℝ)*(8*(k : ℝ)+6)+1 < q := by
      have ha := mul_le_mul_of_nonneg_right hRm h₁
      have hb := mul_le_mul_of_nonneg_left h₀ h₂
      have hc := mul_le_mul_of_nonneg_right hm (show 0 ≤ s by linarith)
      have hd : 0 < ((88*(k : ℝ)+100)*s) := by positivity
      nlinarith only [ha, hb, hc, hd, hsq, hq]
    exact_mod_cast hcost

noncomputable section

/-- Common objects in the odd strip weak problem. -/
structure StripSolve (n : ℕ) [NeZero n] (E : Type*)
    [AddCommGroup E] [Module ℝ E] where
  base : E →ₗ[ℝ] E
  inv : E →ₗ[ℝ] E
  observe : E →ₗ[ℝ] ℝ
  pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  potential : E → Vertex n → ℝ
  load : E
  odd : ∀ v, GridOracle.Odd (potential v)
  injective : Function.Injective pair
  inverse : Function.LeftInverse inv base

/-- Each mark poses a physical weak equation. The unmarked response to its
    contact direction is the weak solve of the original full-grid operator. -/
structure ContactSolve {n : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (strip : StripSolve n E) (m : ZMod n) where
  contact : E →ₗ[ℝ] ℝ
  direction : E
  solution : E
  contact_eq : ∀ v, contact v = contactGradient m (strip.potential v)
  direction_eq : ∀ v, strip.pair direction v = contact v
  weak : ∀ v, strip.pair (strip.base solution) v + 64 *
    (bilinear (some m) (strip.potential solution) (strip.potential v) -
      bilinear none (strip.potential solution) (strip.potential v)) = strip.pair strip.load v
  reciprocal : strip.observe (strip.inv direction) = contact (strip.inv strip.load)
  nonneg : 0 ≤ contact (strip.inv direction)
  overlap : 1/16 ≤ contact (strip.inv strip.load)
  green : GridGreen.WeakContact m
  green_u : green.u = strip.potential (strip.inv direction)

/-- The Green comparison coefficient and rank-one window now follow by
    applying the full-grid energy comparison to the physical residual. -/
theorem contact_window {n k : ℕ} [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hn : 256 ≤ n) (dyadic : n = 2^k) (strip : StripSolve n E)
    (m : ZMod n) (solve : ContactSolve strip m) :
    2*(1/(2^24*((k : ℝ)+2))) <
      strip.observe (strip.inv strip.load) - strip.observe solve.solution := by
  have h32 : 32 ≤ n := by omega
  have hk : 2 ≤ k := by
    by_contra! hk
    have hsmall : n ≤ 2^1 := by
      rw [dyadic]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hsmall
    omega
  have hm := GridGreen.weak_contact_green h32 (n/4) (by omega)
    (GridGreen.dyadic_width dyadic hk) m solve.green
  rw [solve.green_u, ← solve.contact_eq] at hm
  have hsolve := grid_weak_solve h32 m strip.base solve.contact strip.pair strip.potential
    strip.load solve.direction solve.solution strip.odd strip.injective solve.contact_eq
    solve.direction_eq solve.weak
  obtain ⟨hy,hj⟩ := CubicReadout.rank_one_equations strip.base strip.inv solve.contact strip.observe
    strip.load solve.direction solve.solution 64 strip.inverse solve.reciprocal hsolve
  have hH : (∑ r ∈ Finset.range n, 1/((r : ℝ)+1)) ≤ (k : ℝ)+1 := by
    rw [dyadic]
    exact dyadic_harmonic_upper k
  let a := solve.contact (strip.inv solve.direction)
  let f := solve.contact (strip.inv strip.load)
  have ha : 0 ≤ a := solve.nonneg
  have hf : 1/16 ≤ f := solve.overlap
  have hb : a ≤ 1538+32*((k : ℝ)+1) := by
    have hh : harmonic n ≤ (k : ℝ)+1 := hH
    linarith only [hm, hh]
  have hden : 0 < 16+64*a := by positivity
  have hgap := CubicReadout.rank_one_drop 64 a f _ _ _ (by norm_num) ha hy hj
  rw [hgap]
  apply (lt_div_iff₀ hden).2
  have hδ : 0 < (2 : ℝ)^24*((k : ℝ)+2) := by positivity
  rw [show 2 * (1/(2^24*((k : ℝ)+2))) * (16+64*a) =
    (2*(16+64*a))/(2^24*((k : ℝ)+2)) by ring]
  apply (div_lt_iff₀ hδ).2
  have hf2 : (1/256 : ℝ) ≤ f^2 := by
    simpa only [show (1/16 : ℝ)^2 = 1/256 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/16) hf 2
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hfK := mul_le_mul_of_nonneg_right hf2 hδ.le
  norm_num at hfK ⊢
  nlinarith only [hb, hfK, hk0]

/-- Conditions on all public blocks together. Decoding and the output
    subtraction use the integers carried by the same record. -/
structure ReplayBounds {I : Type*} [DecidableEq I] (r : ReadoutRecord I) (k : ℕ) where
  bound : ℝ
  bound_ge : 1 ≤ bound
  encoded : fromInteger r.bits r.encoded = fixedTrace r.bits r.pivot r.initial 0
  pivots : ∀ t < r.depth, r.pivot t ∈ live r.pivot r.domain t ∧
    r.pivot t ∈ live r.pivot r.interior t ∧
    1 ≤ exactTrace r.pivot r.initial t (r.pivot t) (r.pivot t)
  entries : ∀ t < r.depth, ∀ i j, i ∈ live r.pivot r.domain t →
    j ∈ live r.pivot r.domain t → |exactTrace r.pivot r.initial t i j| ≤ bound
  keep₀ : r.baseline.1 ∈ live r.pivot r.domain r.depth ∧
    r.baseline.2 ∈ live r.pivot r.domain r.depth
  keep₁ : r.gap.1 ∈ live r.pivot r.domain r.depth ∧
    r.gap.2 ∈ live r.pivot r.domain r.depth
  complete : live r.pivot r.interior r.depth = ∅
  precision : (growth bound)^r.depth/(2 : ℝ)^r.bits ≤ (1/(2^24*((k : ℝ)+2)))/4

/-- Entry-level identities for the original physical linear systems, before
    elimination. They can be checked without running a pivot loop. -/
structure ReadoutEquations {I : Type*} (r : ReadoutRecord I) (J₀ J₁ : ℝ) where
  baseSolution : I → ℝ
  gapSolution : I → ℝ
  solve₀ : ∀ i ∈ r.interior, affineRow r.initial r.interior baseSolution i r.baseline.2 = 0
  solve₁ : ∀ i ∈ r.interior, affineRow r.initial r.interior gapSolution i r.gap.2 = 0
  baseline : affineRow r.initial r.interior baseSolution r.baseline.1 r.baseline.2 = J₀
  gap : affineRow r.initial r.interior gapSolution r.gap.1 r.gap.2 = J₀-J₁

/-- One public readout tape and one public search circuit cover the empty grid
    and every singleton mark. The circuit and classical trees are charged
    for their emitted gates and traversed query depth, respectively. -/
theorem full_grid_readout {n k : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (dyadic : n = 2^k) (hk : 24 ≤ k) (strip : StripSolve n E)
    (solves : ∀ m, ContactSolve strip m) (record : ReadoutRecord I)
    (replay : ReplayBounds record k)
    (linearSystems : ∀ m, ReadoutEquations record (strip.observe (strip.inv strip.load))
      (strip.observe (solves m).solution))
    (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (hquery : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)) :
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let y₀ := (record.output.1 : ℝ)/(2 : ℝ)^record.bits
    let y₁ := (record.output.2 : ℝ)/(2 : ℝ)^record.bits
    let J₀ := strip.observe (strip.inv strip.load)
    let J₁ := fun m => strip.observe (solves m).solution
    let rounds := publicRounds n
    (∀ m, |y₀-J₀| ≤ δ ∧ |y₁-J₁ m| ≤ δ ∧
      ¬ y₀ < (J₀+J₁ m)/2 ∧ y₁ < (J₀+J₁ m)/2 ∧
      2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
    (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
    (program k rounds).count .rawXor = 2*rounds+1 ∧
    (program k rounds).length = 2*k+rounds*(8*k+6)+1 ∧
    (program k rounds).length < q := by
  dsimp only
  obtain ⟨success, emptyWord, queries, gates, separation⟩ :=
    public_program_separation hn dyadic hk q trees weight hquery nonneg total empty hit
  refine ⟨fun m => ?_, emptyWord, queries, gates, separation⟩
  let δ : ℝ := 1/(2^24*((k : ℝ)+2))
  have hδ : 0 ≤ δ := by positivity
  have hδ' : δ/4 ≤ 1/2 := by
    have hden : 0 < (2 : ℝ)^24*((k : ℝ)+2) := by positivity
    have ht : δ ≤ 1 := (div_le_iff₀ hden).2 (by
      norm_num
      linarith [show 0 ≤ (k : ℝ) by positivity])
    linarith
  let lin := linearSystems m
  obtain ⟨ha,hb⟩ :=
    record.output_error lin.baseSolution lin.gapSolution _ _ replay.bound δ
      replay.bound_ge replay.encoded replay.pivots replay.entries replay.keep₀ replay.keep₁
      replay.complete lin.solve₀ lin.solve₁ lin.baseline lin.gap replay.precision hδ hδ'
  have hgap := contact_window hn dyadic strip m (solves m)
  exact ⟨ha, hb, (midpoint_decision hgap).1 ha, (midpoint_decision hgap).2 hb, success m⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GridEndToEnd
