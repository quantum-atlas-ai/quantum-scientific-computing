module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderDual
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The centered load and the vertically constant correction come from the
actual odd lattice contact. The unweighted lattice form is the squared
incidence form at the same spacing as the mobility form.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GridGreen

open scoped BigOperators
open CylinderComparison CylinderTrace CylinderDual GridOracle

noncomputable section

/-- The unweighted scaled gradient from the original edge list. -/
def difference {n : ℕ} (u : Vertex n → ℝ) (e : Edge n) : ℝ :=
  (n : ℝ)*(u e.2-u (head e))

/-- The bilinear form of the full-grid operator `G* G`. -/
def stiffness {n : ℕ} [NeZero n] (u v : Vertex n → ℝ) : ℝ :=
  ∑ e : Edge n, difference u e*difference v e

/-- The Euclidean contact pairing on the original lattice vertices. -/
def pairing {n : ℕ} [NeZero n] (u v : Vertex n → ℝ) : ℝ :=
  ∑ x : Vertex n, u x*v x

theorem stiffness_nonneg {n : ℕ} [NeZero n] (u : Vertex n → ℝ) : 0 ≤ stiffness u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem stiffness_cauchy {n : ℕ} [NeZero n] (u v : Vertex n → ℝ) :
    (stiffness u v)^2 ≤ stiffness u u*stiffness v v := by
  simpa only [stiffness, pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Edge n)) (difference u) (difference v)

/-- A positive-strip parabola sampled on the actual modular columns. -/
def halfTrial {n : ℕ} (L : ℕ) (x : ZMod n) : ℝ :=
  if 1 ≤ x.val ∧ x.val ≤ L then parabola L (x.val-1) else 0

def trialColumn {n : ℕ} (L : ℕ) (x : ZMod n) : ℝ :=
  halfTrial L x-halfTrial L (-x)

/-- The two disjoint parabolas form an actual odd lattice potential. -/
def trial {n : ℕ} (L : ℕ) (p : Vertex n) : ℝ := trialColumn L p.1

theorem trial_odd {n : ℕ} (L : ℕ) : GridOracle.Odd (trial (n := n) L) := by
  intro p
  simp only [trial, trialColumn, neg_neg]
  ring

private theorem sum_halfTrial {n : ℕ} [NeZero n] (L : ℕ) (hn : L+1 ≤ n)
    (f : ZMod n → ℝ) :
    (∑ x, halfTrial L x*f x) =
      ∑ i ∈ Finset.range L, parabola L i*f (↑(i+1) : ZMod n) := by
  let H (i : ℕ) : ℝ :=
    if 1 ≤ i ∧ i ≤ L then parabola L (i-1)*f (i : ZMod n) else 0
  have he : (∑ x : ZMod n, halfTrial L x*f x) = ∑ i ∈ Finset.range n, H i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv.symm _ _ fun x => ?_
    change halfTrial L x * f x = H ((ZMod.finEquiv n).symm x).val
    have hv : ((ZMod.finEquiv n).symm x).val = x.val := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl
    rw [hv]
    dsimp only [H]
    rw [ZMod.natCast_zmod_val]
    unfold halfTrial
    split <;> simp_all
  rw [he, ← Finset.sum_subset (Finset.range_mono hn)
    (fun i _ hi => by
      have he' : ¬ i < L+1 := by simpa only [Finset.mem_range] using hi
      simp [H, show ¬ i ≤ L by omega])]
  rw [Finset.sum_range_succ']
  simp only [H, show ¬ 1 ≤ (0 : ℕ) by omega, false_and, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  simp only [show 1 ≤ i+1 by omega, show i+1 ≤ L by omega, and_self, ite_true,
    Nat.add_sub_cancel]

/-- The correction in the source is the pairing with the sampled full-grid
    parabolic potential. No separately supplied kernel projection is used. -/
theorem contact_residual_split {n : ℕ} [NeZero n] (L : ℕ) (hL : 0 < L) (hn : L+1 ≤ n)
    (m : ZMod n) (u : Vertex n → ℝ) (odd : GridOracle.Odd u) :
    contactGradient m u = residualLoad L m (rightProfile u) -
      pairing (trial L) u/(∑ i ∈ Finset.range L, parabola L i) := by
  have hneg :
      (∑ x : ZMod n, ∑ y : ZMod n, halfTrial L (-x)*u (x,y)) =
        -(∑ x : ZMod n, ∑ y : ZMod n, halfTrial L x*u (x,y)) := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod n))
      (fun x : ZMod n => ∑ y : ZMod n, halfTrial L (-x)*u (x,y))
    have ho (x y : ZMod n) : u (-x,y) = -u (x,y) := odd (x,y)
    simp only [Equiv.neg_apply, neg_neg, ho, mul_neg, Finset.sum_neg_distrib] at h
    exact h.symm
  have hp : pairing (trial L) u =
      2*((n : ℝ)*∑ i ∈ Finset.range L, parabola L i*rowMean (rightProfile u) i) := by
    rw [pairing, Fintype.sum_prod_type]
    simp only [trial, trialColumn, sub_mul, Finset.sum_sub_distrib]
    rw [hneg, sub_neg_eq_add]
    simp only [← Finset.mul_sum]
    rw [sum_halfTrial L hn]
    have he (i : ℕ) : (∑ y : ZMod n, u (↑(i+1),y)) =
        (n : ℝ)*rowMean (rightProfile u) i := by
      simp only [rowMean, rightProfile]
      rw [mul_comm (n : ℝ), div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n)]
    simp only [he, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hm : u (-1,m) = -u (1,m) := odd (1,m)
  have hs : 0 < ∑ i ∈ Finset.range L, parabola L i := by
    have h := Finset.single_le_sum (f := parabola L) (fun j _ => by unfold parabola; positivity)
      (Finset.mem_range.mpr hL : 0 ∈ Finset.range L)
    have h0 : 0 < parabola L 0 := by
      simp only [parabola, zero_add, Nat.cast_one, Nat.sub_zero, one_mul]
      exact_mod_cast hL
    exact h0.trans_le h
  rw [contactGradient, hm, residualLoad_apply, hp]
  have hprofile : rightProfile u 0 m = u (1,m) := by simp [rightProfile]
  rw [hprofile]
  simp only [sourceWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp
  ring

private theorem triangular_sum (L : ℕ) :
    (∑ i ∈ Finset.range L, ((i+1 : ℕ) : ℝ)) = (L : ℝ)*(L+1)/2 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The normalization of the sampled parabola is exact. -/
theorem parabola_total (L : ℕ) :
    (∑ i ∈ Finset.range L, parabola L i) = (L : ℝ)*(L+1)*(L+2)/6 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have he (i : ℕ) (hi : i ∈ Finset.range L) :
        parabola (L+1) i = parabola L i + ((i+1 : ℕ) : ℝ) := by
      have h := (Finset.mem_range.mp hi).le
      rw [parabola, parabola, Nat.cast_sub (by omega : i ≤ L+1), Nat.cast_sub h]
      push_cast
      ring
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, triangular_sum, ih]
    simp [parabola]
    ring

private def secondDifference {n : ℕ} (f : ZMod n → ℝ) (x : ZMod n) : ℝ :=
  2*f x-f (x+1)-f (x-1)

private theorem secondDifference_odd {n : ℕ} (L : ℕ) (x : ZMod n) :
    secondDifference (trialColumn L) (-x) = -secondDifference (trialColumn L) x := by
  have ho (y : ZMod n) : trialColumn L (-y) = -trialColumn L y := trial_odd L (y,0)
  unfold secondDifference
  rw [show -x+1 = -(x-1) by ring, show -x-1 = -(x+1) by ring, ho, ho, ho]
  ring

private theorem trialColumn_eval {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L) (hn : n = 4*L)
    (i : ℕ) (hi : i ≤ L+1) :
    trialColumn L (↑i : ZMod n) = (i : ℝ)*((L : ℝ)+1-i) := by
  have hv : (↑i : ZMod n).val = i := ZMod.val_natCast_of_lt (by omega)
  have hleft : halfTrial L (-(↑i : ZMod n)) = 0 := by
    by_cases h0 : i = 0
    · subst i
      simp [halfTrial]
    · have hne : (↑i : ZMod n) ≠ 0 := by
        intro h
        have hh := congrArg ZMod.val h
        rw [hv, ZMod.val_zero] at hh
        exact h0 hh
      let _ : NeZero (↑i : ZMod n) := ⟨hne⟩
      have hneg := ZMod.val_neg_of_ne_zero (↑i : ZMod n)
      rw [hv] at hneg
      rw [halfTrial, hneg]
      exact ite_eq_right (by omega)
  rw [trialColumn, hleft, sub_zero, halfTrial, hv]
  rcases eq_or_ne i 0 with rfl | h
  · norm_num
  · rcases eq_or_ne i (L+1) with rfl | h'
    · rw [ite_eq_right (by omega : ¬(1 ≤ L+1 ∧ L+1 ≤ L))]
      push_cast
      ring
    · have ha : 1 ≤ i := by omega
      have hb : i ≤ L := by omega
      rw [ite_eq_left ⟨ha,hb⟩, parabola,
        show (i-1)+1 = i by omega, Nat.cast_sub (by omega : i-1 ≤ L), Nat.cast_sub ha]
      ring

private theorem trialColumn_curvature {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L) (hn : n = 4*L)
    (x : ZMod n) (hx₀ : 1 ≤ x.val) (hx₁ : x.val ≤ L) :
    secondDifference (trialColumn L) x = 2 := by
  let i := x.val
  have hxi : (↑i : ZMod n) = x := ZMod.natCast_zmod_val x
  have hxadd : x+1 = (↑(i+1) : ZMod n) := by rw [Nat.cast_add, Nat.cast_one, hxi]
  have hxsub : x-1 = (↑(i-1) : ZMod n) := by
    rw [Nat.cast_sub hx₀, Nat.cast_one, hxi]
  have hx := trialColumn_eval L hL hn i (by omega)
  rw [hxi] at hx
  rw [secondDifference, hxadd, hxsub, hx, trialColumn_eval L hL hn _ (by omega),
    trialColumn_eval L hL hn _ (by omega), Nat.cast_sub hx₀]
  push_cast
  ring

private theorem sum_secondDifference {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    (∑ x, (f x-f (x+1))^2) = ∑ x, f x*secondDifference f x := by
  have hs : (∑ x : ZMod n, (f (x+1))^2) = ∑ x : ZMod n, (f x)^2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun x => (f x)^2)
  have hc : (∑ x : ZMod n, f x*f (x-1)) = ∑ x : ZMod n, f x*f (x+1) := by
    have hh := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun x => f x*f (x-1))
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at hh
    rw [← hh]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  calc
    _ = (∑ x : ZMod n, (f x)^2) + (∑ x : ZMod n, (f (x+1))^2) -
        2*(∑ x : ZMod n, f x*f (x+1)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [hs]
      unfold secondDifference
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hc]
      simp only [Finset.mul_sum]
      calc
        _ = ∑ x : ZMod n, ((f x)^2+(f x)^2-2*(f x*f (x+1))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by
          simp only [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring

/-- The trial's stiffness is exactly its two Dirichlet curvatures, summed
    against the original lattice weights. -/
theorem trial_stiffness {n : ℕ} [NeZero n] (L : ℕ) (hL : 4 ≤ L)
    (hn : n = 4*L) : stiffness (trial (n := n) L) (trial L) =
      4*(n : ℝ)^3*(∑ i ∈ Finset.range L, parabola L i) := by
  let f : ZMod n → ℝ := trialColumn L
  have hw : L+1 ≤ n := by omega
  have hfull : stiffness (trial (n := n) L) (trial L) =
      (n : ℝ)^3*(∑ x : ZMod n, (f x-f (x+1))^2) := by
    unfold stiffness
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, difference, head, Bool.false_eq_true, ite_false, ite_true,
      trial, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [f]; ring
  have hleft :
      (∑ x : ZMod n, halfTrial L (-x)*secondDifference f x) =
        -(∑ x : ZMod n, halfTrial L x*secondDifference f x) := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod n)) (fun x =>
      halfTrial L (-x)*secondDifference f x)
    simpa only [Equiv.neg_apply, neg_neg, f, secondDifference_odd,
      mul_neg, Finset.sum_neg_distrib] using h.symm
  have hright :
      (∑ x : ZMod n, halfTrial L x*secondDifference f x) =
        2*(∑ i ∈ Finset.range L, parabola L i) := by
    rw [sum_halfTrial L hw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hv : (↑(i+1) : ZMod n).val = i+1 := ZMod.val_natCast_of_lt (by omega)
    have ht := trialColumn_curvature L hL hn (↑(i+1) : ZMod n)
      (by omega) (by omega)
    change parabola L i*secondDifference (trialColumn (n := n) L) (↑(i+1)) = 2*parabola L i
    rw [ht, mul_comm]
  rw [hfull, sum_secondDifference]
  change (n : ℝ)^3*(∑ x : ZMod n, (halfTrial L x-halfTrial L (-x))*secondDifference f x) = _
  simp only [sub_mul, Finset.sum_sub_distrib, hleft, hright]
  ring

theorem mobility_nonneg {n : ℕ} [NeZero n] (u : Vertex n → ℝ) :
    0 ≤ bilinear none u u := by
  have he : bilinear none u u = ∑ e : Edge n, edgeEnergy u e := by
    simp only [bilinear, edgeEnergy, pow_two, mul_assoc]
  rw [he]
  exact Finset.sum_nonneg fun e _ => edgeEnergy_nonneg u e

/-- A physical Green solve in the odd subspace. Its two weak equations give
    `u = G* G y` and recover the shifted form without matrix square roots. -/
structure WeakContact {n : ℕ} [NeZero n] (m : ZMod n) where
  u : Vertex n → ℝ
  y : Vertex n → ℝ
  u_odd : GridOracle.Odd u
  y_odd : GridOracle.Odd y
  mass : ∀ v, GridOracle.Odd v → stiffness y v = pairing u v
  solve : ∀ v, GridOracle.Odd v → pairing y v + 64*bilinear none u v = contactGradient m v

/-- Bound the full-grid Green value by a horizontal curvature calculation
    for the constant mode and a reference-cylinder spectral estimate for
    the residual load. -/
theorem weak_contact_green {n : ℕ} [NeZero n] (h32 : 32 ≤ n)
    (L : ℕ) (hL : 4 ≤ L) (hn : n = 4*L) (m : ZMod n) (data : WeakContact m) :
    contactGradient m data.u ≤ 1538+32*harmonic n := by
  let W := ∑ i ∈ Finset.range L, parabola L i
  let R := residualLoad L m (rightProfile data.u)
  let C := -(pairing (trial L) data.u)/W
  let M := stiffness data.y data.y
  let K := bilinear none data.u data.u
  let a := contactGradient m data.u
  have hW : 0 < W := by
    dsimp only [W]
    rw [parabola_total]
    have hL' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    positivity
  have hM : 0 ≤ M := stiffness_nonneg _
  have hK : 0 ≤ K := mobility_nonneg _
  have hC : 2*C-M ≤ 1536 := by
    have htrial := data.mass (trial L) (trial_odd L)
    have hs := stiffness_cauchy data.y (trial L)
    rw [htrial, trial_stiffness L hL hn] at hs
    have hp : pairing data.u (trial L) = pairing (trial L) data.u := by
      simp only [pairing, mul_comm]
    rw [hp] at hs
    have hx : (pairing (trial L) data.u)^2 ≤ M*(1536*W^2) := by
      refine hs.trans (mul_le_mul_of_nonneg_left ?_ hM)
      change 4*(n : ℝ)^3*W ≤ 1536*W^2
      have hWL : (L : ℝ)^3/6 ≤ W := by
        dsimp only [W]
        rw [parabola_total]
        have hstep : (L : ℝ)*(L : ℝ)*(L : ℝ) ≤ (L : ℝ)*(L+1)*(L+2) := by
          gcongr <;> linarith
        simpa only [pow_succ, pow_zero, one_mul] using div_le_div_of_nonneg_right hstep (by norm_num : (0 : ℝ) ≤ 6)
      have hcast : (n : ℝ) = 4*(L : ℝ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right hWL (show 0 ≤ 1536*W by positivity)
      rw [hcast]
      nlinarith only [hmul]
    have hc : C^2 ≤ 1536*M := by
      unfold C
      rw [div_pow, neg_sq]
      apply (div_le_iff₀ (by positivity : 0 < W^2)).2
      linarith only [hx]
    have hsqrt := Real.sqrt_le_sqrt hc
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1536)] at hsqrt
    have hle := (le_abs_self C).trans hsqrt
    have hsquare := sq_nonneg (Real.sqrt 1536-Real.sqrt M)
    nlinarith only [hle, hsquare, Real.sq_sqrt hM, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1536)]
  have hR : 2*R - 64*K ≤ 32*harmonic n+2 := by
    have hwidth : n/4 = L := by omega
    have hc := right_reference_le_grid h32 data.u
    rw [hwidth] at hc
    have hd := reference_dual L hL hn m (rightProfile data.u)
    linarith only [hc, hd, hK]
  have hsum : a = R+C := by
    have ht := contact_residual_split L (by omega) (by omega) m data.u data.u_odd
    dsimp only [a,R,C,W]
    rw [ht]
    ring
  have hsolve := data.solve data.u data.u_odd
  have hmass := data.mass data.y data.y_odd
  have hp : pairing data.u data.y = pairing data.y data.u := by simp only [pairing, mul_comm]
  rw [hp] at hmass
  have hden : M+64*K = a := by
    change stiffness data.y data.y+64*bilinear none data.u data.u =
      contactGradient m data.u
    rw [hmass, hsolve]
  linarith only [hC,hR,hsum,hden]

/-- Dyadic grids put exactly one quarter of the columns into each cylinder. -/
theorem dyadic_width {n k : ℕ} (dyadic : n = 2^k) (hk : 2 ≤ k) :
    n = 4*(n/4) := by
  have he : k = 2+(k-2) := by omega
  have hd : 4 ∣ n := by
    rw [dyadic, he, pow_add]
    exact dvd_mul_right _ _
  rw [Nat.mul_comm, Nat.div_mul_cancel hd]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GridGreen
