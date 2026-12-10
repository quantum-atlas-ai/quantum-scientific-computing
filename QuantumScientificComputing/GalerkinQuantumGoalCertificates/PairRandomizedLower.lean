module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.PairQueryLower
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Randomized adaptive lower bound for calibrated pair loads


The two priors choose uniform subsets of nearby fixed cardinalities.
At a fresh address the exact conditional law is sampling without
replacement. Revisiting an address consumes a query but no new sample.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open BoolQueryTree

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Acceptance averaged over all completions with the given weight among
the unqueried addresses. The queried true addresses are already fixed. -/
@[expose] noncomputable def pairLayerAcceptance {I Y : Type*} [DecidableEq I]
    (event : Y → Bool) (tree : BoolQueryTree I Y) (marked free : Finset I) (r : ℕ) : ℝ :=
  (∑ S ∈ free.powersetCard r,
    if event (Run (fun i => decide (i ∈ marked ∪ S)) tree).1 then (1 : ℝ) else 0) /
      (free.card.choose r : ℝ)

private theorem layerAcceptance_bounds {I Y : Type*} [DecidableEq I]
    (event : Y → Bool) (tree : BoolQueryTree I Y) (marked free : Finset I) (r : ℕ) (hr : r ≤ free.card) :
    0 ≤ pairLayerAcceptance event tree marked free r ∧ pairLayerAcceptance event tree marked free r ≤ 1 := by
  have hpos : (0 : ℝ) < (free.card.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  unfold pairLayerAcceptance
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hpos.le, ?_⟩
  apply (div_le_one₀ hpos).mpr
  calc
    _ ≤ ∑ _ ∈ free.powersetCard r, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = _ := by simp [nsmul_eq_mul]

private theorem layerAcceptance_known {I Y : Type*} [DecidableEq I]
    (event : Y → Bool) (left right : BoolQueryTree I Y) (i : I)
    (marked free : Finset I) (r : ℕ) (hi : i ∉ free) :
    pairLayerAcceptance event (.ask i left right) marked free r =
      pairLayerAcceptance event (if i ∈ marked then right else left) marked free r := by
  unfold pairLayerAcceptance
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have h : i ∉ S := fun mem => hi ((Finset.mem_powersetCard.mp hS).1 mem)
  by_cases hmark : i ∈ marked <;> simp [h, hmark, Run]

/-- The two branches of a fresh lookup are the exact uniform completion
laws after deleting that address. -/
theorem pair_layer_fresh {I Y : Type*} [DecidableEq I]
    (event : Y → Bool) (left right : BoolQueryTree I Y) (i : I)
    (marked free : Finset I) (r : ℕ) (hi : i ∈ free) (hm : i ∉ marked)
    (hr : 0 < r) (hfit : r < free.card) :
    pairLayerAcceptance event (.ask i left right) marked free r =
      (1 - (r : ℝ)/free.card) * pairLayerAcceptance event left marked (free.erase i) r +
      ((r : ℝ)/free.card) * pairLayerAcceptance event right (insert i marked) (free.erase i) (r-1) := by
  let F := free.erase i
  have hf : F.card + 1 = free.card := Finset.card_erase_add_one hi
  have hpos : 0 < free.card := Finset.card_pos.mpr ⟨i,hi⟩
  have hiF : i ∉ F := Finset.notMem_erase _ _
  have hup (S : Finset I) (hs : S ∈ F.powersetCard (r-1)) : i ∉ S :=
    fun h => hiF ((Finset.mem_powersetCard.mp hs).1 h)
  have hleft (S : Finset I) (hs : S ∈ F.powersetCard r) : i ∉ S :=
    fun h => hiF ((Finset.mem_powersetCard.mp hs).1 h)
  have splitPool : free.powersetCard r =
      F.powersetCard r ∪ (F.powersetCard (r-1)).image (insert i) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [← Finset.insert_erase hi, Finset.powersetCard_succ_insert (Finset.notMem_erase _ _)]
    rfl
  have disj : Disjoint (F.powersetCard r) ((F.powersetCard (r-1)).image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro S hs himage
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp himage
    exact hleft _ hs (Finset.mem_insert_self _ _)
  have inj : ∀ S ∈ F.powersetCard (r-1), ∀ T ∈ F.powersetCard (r-1), insert i S = insert i T → S = T := by
    intro S hs T ht he
    simpa [Finset.erase_insert, hup S hs, hup T ht] using congrArg (fun A : Finset I => A.erase i) he
  have s₀ : (∑ S ∈ F.powersetCard r,
      if event (Run (fun j => decide (j ∈ marked ∪ S)) (.ask i left right)).1 then (1 : ℝ) else 0) =
        ∑ S ∈ F.powersetCard r,
          if event (Run (fun j => decide (j ∈ marked ∪ S)) left).1 then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    simp [Run, hm, hleft _ hS]
  have s₁ : (∑ S ∈ F.powersetCard (r-1),
      if event (Run (fun j => decide (j ∈ marked ∪ insert i S)) (.ask i left right)).1 then (1 : ℝ) else 0) =
        ∑ S ∈ F.powersetCard (r-1),
          if event (Run (fun j => decide (j ∈ insert i marked ∪ S)) right).1 then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro S _
    have union : marked ∪ insert i S = insert i marked ∪ S := by
      ext j
      simp
    simp only [union, Run, Finset.mem_union, Finset.mem_insert, true_or, decide_true, ite_true]
  have cpos : (0 : ℝ) < (free.card.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hfit.le)
  have cf : (0 : ℝ) < (F.card.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ct : (0 : ℝ) < (F.card.choose (r-1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have choose₀ : (F.card.choose r : ℝ) * free.card =
      (free.card.choose r : ℝ) * (free.card - r) := by
    have he := Nat.choose_mul_succ_eq F.card r
    rw [hf] at he
    simpa only [Nat.cast_mul, Nat.cast_sub hfit.le] using congrArg (fun n : ℕ => (n : ℝ)) he
  have choose₁ : (F.card.choose (r-1) : ℝ) * free.card = (free.card.choose r : ℝ) * r := by
    have he := Nat.add_one_mul_choose_eq F.card (r-1)
    rw [hf, Nat.sub_add_cancel hr] at he
    exact_mod_cast (Nat.mul_comm _ _).trans he
  have div₀ : (1 - (r : ℝ)/free.card) / (F.card.choose r : ℝ) =
      1/(free.card.choose r : ℝ) := by
    field_simp [cf.ne', cpos.ne', Nat.cast_ne_zero.mpr hpos.ne']
    nlinarith [choose₀]
  have div₁ : ((r : ℝ)/free.card) / (F.card.choose (r-1) : ℝ) =
      1/(free.card.choose r : ℝ) := by
    field_simp [ct.ne', cpos.ne', Nat.cast_ne_zero.mpr hpos.ne']
    nlinarith [choose₁]
  unfold pairLayerAcceptance
  rw [splitPool, Finset.sum_union disj, Finset.sum_image inj, s₀, s₁, add_div]
  have convert (x a p q : ℝ) (he : a/p = 1/q) : x/q = a*(x/p) := by
    calc
      x/q = x*(1/q) := by ring
      _ = x*(a/p) := by rw [he]
      _ = a*(x/p) := by ring
  rw [convert _ _ _ _ div₀, convert _ _ _ _ div₁]

/-- Hellinger affinity between binary outcome laws, expressed in terms of
their acceptance probabilities. -/
@[expose] noncomputable def pairAffinity (p q : ℝ) : ℝ :=
  Real.sqrt p * Real.sqrt q + Real.sqrt (1-p) * Real.sqrt (1-q)

private theorem affinity_nonneg (p q : ℝ) : 0 ≤ pairAffinity p q :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem affinity_square (p q : ℝ) (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    (Real.sqrt p - Real.sqrt q)^2 + (Real.sqrt (1-p) - Real.sqrt (1-q))^2 =
      2*(1 - pairAffinity p q) := by
  unfold pairAffinity
  nlinarith [Real.sq_sqrt hp.1, Real.sq_sqrt hq.1, Real.sq_sqrt (sub_nonneg.mpr hp.2),
    Real.sq_sqrt (sub_nonneg.mpr hq.2)]

private theorem affinity_step (p q : ℝ) (hp : p ∈ Set.Icc (1/8) (7/8)) (hq : q ∈ Set.Icc (1/8) (7/8)) :
    1 - 4*(p-q)^2 ≤ pairAffinity p q := by
  have sqbound (u v : ℝ) (hu : (1:ℝ)/8 ≤ u) (hv : (1:ℝ)/8 ≤ v) :
      (Real.sqrt u - Real.sqrt v)^2 ≤ 4*(u-v)^2 := by
    have h1 : (1:ℝ)/4 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : (1:ℝ)/4 ≤ Real.sqrt v := Real.le_sqrt_of_sq_le (by nlinarith)
    have hsq : (1:ℝ) ≤ 4*(Real.sqrt u+Real.sqrt v)^2 := by nlinarith
    have hid : (u-v)^2 = (Real.sqrt u-Real.sqrt v)^2*(Real.sqrt u+Real.sqrt v)^2 := by
      rw [← mul_pow]
      have he : u-v = (Real.sqrt u-Real.sqrt v)*(Real.sqrt u+Real.sqrt v) := by
        nlinarith only [Real.sq_sqrt (show 0 ≤ u by linarith),
          Real.sq_sqrt (show 0 ≤ v by linarith)]
      rw [← he]
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (Real.sqrt u-Real.sqrt v))]
  have h := affinity_square p q ⟨by linarith [hp.1], by linarith [hp.2]⟩
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have ax := sqbound p q hp.1 hq.1
  have ay := sqbound (1-p) (1-q) (by linarith [hp.2]) (by linarith [hq.2])
  nlinarith

private theorem affinity_difference (p q : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) :
    (p-q)^2 ≤ 8*(1 - pairAffinity p q) := by
  have h := affinity_square p q hp hq
  have up : Real.sqrt p + Real.sqrt q ≤ 2 := by
    have a := (Real.sqrt_le_iff).mpr ⟨show (0:ℝ) ≤ 1 by norm_num, by simpa using hp.2⟩
    have b := (Real.sqrt_le_iff).mpr ⟨show (0:ℝ) ≤ 1 by norm_num, by simpa using hq.2⟩
    linarith
  have hs : (Real.sqrt p + Real.sqrt q)^2 ≤ 4 := by
    have nonneg := add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)
    nlinarith [mul_nonneg nonneg (sub_nonneg.mpr up)]
  have hid : (p-q)^2 = (Real.sqrt p-Real.sqrt q)^2*(Real.sqrt p+Real.sqrt q)^2 := by
    rw [← mul_pow]
    have he : p-q = (Real.sqrt p-Real.sqrt q)*(Real.sqrt p+Real.sqrt q) := by
      nlinarith [Real.sq_sqrt hp.1, Real.sq_sqrt hq.1]
    rw [← he]
  rw [hid]
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (Real.sqrt p-Real.sqrt q)),
    sq_nonneg (Real.sqrt (1-p) - Real.sqrt (1-q))]

private theorem affinity_mix (a b p q u v : ℝ)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    Real.sqrt a * Real.sqrt b * pairAffinity p q +
      Real.sqrt (1-a) * Real.sqrt (1-b) * pairAffinity u v ≤
        pairAffinity (a*p+(1-a)*u) (b*q+(1-b)*v) := by
  have cs (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
      Real.sqrt x * Real.sqrt z + Real.sqrt y * Real.sqrt w ≤ Real.sqrt (x+y) * Real.sqrt (z+w) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (add_nonneg hx hy), Real.sq_sqrt (add_nonneg hz hw)]
    have h := sq_nonneg (Real.sqrt x * Real.sqrt w - Real.sqrt y * Real.sqrt z)
    have sq (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : (Real.sqrt r * Real.sqrt s)^2 = r*s := by
      rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hs]
    nlinarith [sq x z hx hz, sq y w hy hw, sq x w hx hw, sq y z hy hz]
  have a₁ := sub_nonneg.mpr ha.2
  have b₁ := sub_nonneg.mpr hb.2
  have h0 := cs (a*p) ((1-a)*u) (b*q) ((1-b)*v)
    (mul_nonneg ha.1 hp.1) (mul_nonneg a₁ hu.1) (mul_nonneg hb.1 hq.1) (mul_nonneg b₁ hv.1)
  have h1 := cs (a*(1-p)) ((1-a)*(1-u)) (b*(1-q)) ((1-b)*(1-v))
    (mul_nonneg ha.1 (sub_nonneg.mpr hp.2)) (mul_nonneg a₁ (sub_nonneg.mpr hu.2))
    (mul_nonneg hb.1 (sub_nonneg.mpr hq.2)) (mul_nonneg b₁ (sub_nonneg.mpr hv.2))
  rw [show a*(1-p)+(1-a)*(1-u) = 1-(a*p+(1-a)*u) by ring,
    show b*(1-q)+(1-b)*(1-v) = 1-(b*q+(1-b)*v) by ring] at h1
  simp only [Real.sqrt_mul ha.1, Real.sqrt_mul hb.1, Real.sqrt_mul a₁, Real.sqrt_mul b₁] at h0 h1
  unfold pairAffinity
  nlinarith

private theorem layerAcceptance_halt {I Y : Type*} [DecidableEq I]
    (event : Y → Bool) (y : Y) (marked free : Finset I) (r : ℕ) (hr : r ≤ free.card) :
    pairLayerAcceptance event (.halt y) marked free r = if event y then 1 else 0 := by
  unfold pairLayerAcceptance
  cases he : event y <;> simp [Run, he, nsmul_eq_mul, (Nat.choose_pos hr).ne']

/-- No adaptive tree of depth T can separate the two completion laws more
than the accumulated single-query Hellinger loss. The integer margins
keep the two conditional probabilities away from zero and one. -/
theorem pair_layer_affinity {I Y : Type*} [DecidableEq I]
    (event : Y → Bool) (n D : ℕ) (hn : 0 < n) (tree : BoolQueryTree I Y)
    (marked free : Finset I) (r T : ℕ) (budget : tree.MaxQueries ≤ T)
    (disj : Disjoint marked free) (card : free.card ≤ n)
    (extent : n + 2*T ≤ 2*free.card)
    (margin₀ : n + 8*T ≤ 8*r) (margin₁ : n + 8*T + 8*(r+D) ≤ 8*free.card) :
    1 - (T : ℝ) * (16 * ((D : ℝ)/n)^2) ≤ pairAffinity
      (pairLayerAcceptance event tree marked free r)
      (pairLayerAcceptance event tree marked free (r+D)) := by
  induction tree generalizing marked free r T with
  | halt y =>
    rw [layerAcceptance_halt event y marked free r (by omega),
      layerAcceptance_halt event y marked free (r+D) (by omega)]
    cases event y <;> simp [pairAffinity] <;> positivity
  | ask i left right ihL ihR =>
    change 1 + max left.MaxQueries right.MaxQueries ≤ T at budget
    let U := T - 1
    have ht : T = U+1 := by omega
    have bl : left.MaxQueries ≤ U := by omega
    have br : right.MaxQueries ≤ U := by omega
    let c : ℝ := 16*((D : ℝ)/n)^2
    have hc : 0 ≤ c := by positivity
    have hU : (T : ℝ) = (U : ℝ)+1 := by exact_mod_cast ht
    by_cases hi : i ∈ free
    · have hm : i ∉ marked := fun hm => (Finset.disjoint_left.mp disj) hm hi
      let F := free.erase i
      have hf : F.card + 1 = free.card := Finset.card_erase_add_one hi
      have d₀ : Disjoint marked F := disj.mono_right (Finset.erase_subset _ _)
      have d₁ : Disjoint (insert i marked) F := by
        rw [Finset.disjoint_left]
        intro j hj hF
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.notMem_erase _ _ hF
        · exact (Finset.disjoint_left.mp d₀) hj hF
      have hL := ihL marked F r U bl d₀ (by omega) (by omega) (by omega) (by omega)
      have hR := ihR (insert i marked) F (r-1) U br d₁
        (by omega) (by omega) (by omega) (by omega)
      change 1-(U : ℝ)*c ≤ _ at hL hR
      have e : r-1+D = r+D-1 := by omega
      rw [e] at hR
      let a := (r : ℝ)/free.card
      let b := ((r+D : ℕ) : ℝ)/free.card
      have fp : (0 : ℝ) < free.card := Nat.cast_pos.mpr (by omega)
      have aBox : a ∈ Set.Icc (1/8) (7/8) := by
        have lo : (free.card : ℝ) ≤ 8*r := by exact_mod_cast (show free.card ≤ 8*r by omega)
        have upper : (8 : ℝ)*r ≤ 7*free.card := by exact_mod_cast (show 8*r ≤ 7*free.card by omega)
        exact ⟨(le_div_iff₀ fp).mpr (by linarith), (div_le_iff₀ fp).mpr (by linarith)⟩
      have bBox : b ∈ Set.Icc (1/8) (7/8) := by
        have lo : (free.card : ℝ) ≤ 8*(r+D : ℕ) := by
          exact_mod_cast (show free.card ≤ 8*(r+D) by omega)
        have upper : (8 : ℝ)*(r+D : ℕ) ≤ 7*free.card := by
          exact_mod_cast (show 8*(r+D) ≤ 7*free.card by omega)
        exact ⟨(le_div_iff₀ fp).mpr (by linarith), (div_le_iff₀ fp).mpr (by linarith)⟩
      have gap : b-a = (D : ℝ)/free.card := by
        dsimp [a,b]
        push_cast
        ring
      have diff : b-a ≤ 2*((D : ℝ)/n) := by
        rw [gap]
        have ne : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hhalf : (n : ℝ) ≤ 2*free.card := by exact_mod_cast (show n ≤ 2*free.card by omega)
        field_simp [fp.ne', ne.ne']
        nlinarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) D)]
      have small : 4*(a-b)^2 ≤ c := by
        have low : 0 ≤ b-a := by rw [gap]; exact div_nonneg (Nat.cast_nonneg _) fp.le
        have sq := pow_le_pow_left₀ low diff 2
        dsimp [c]
        nlinarith
      have aff : 1-c ≤ pairAffinity a b := (sub_le_sub_left small _).trans (affinity_step a b aBox bBox)
      rw [pair_layer_fresh event left right i marked free r hi hm (by omega) (by omega),
        pair_layer_fresh event left right i marked free (r+D) hi hm (by omega) (by omega)]
      change 1 - (T : ℝ)*c ≤ pairAffinity
        ((1-a)*pairLayerAcceptance event left marked F r +
          a*pairLayerAcceptance event right (insert i marked) F (r-1))
        ((1-b)*pairLayerAcceptance event left marked F (r+D) +
          b*pairLayerAcceptance event right (insert i marked) F (r+D-1))
      rw [add_comm, add_comm ((1-b)*_)]
      have mix := affinity_mix a b
        (pairLayerAcceptance event right (insert i marked) F (r-1))
        (pairLayerAcceptance event right (insert i marked) F (r+D-1))
        (pairLayerAcceptance event left marked F r) (pairLayerAcceptance event left marked F (r+D))
        ⟨by linarith [aBox.1], by linarith [aBox.2]⟩ ⟨by linarith [bBox.1],by linarith [bBox.2]⟩
        (layerAcceptance_bounds event right (insert i marked) F (r-1) (by omega))
        (layerAcceptance_bounds event right (insert i marked) F (r+D-1) (by omega))
        (layerAcceptance_bounds event left marked F r (by omega))
        (layerAcceptance_bounds event left marked F (r+D) (by omega))
      by_cases useful : 0 ≤ 1-(U : ℝ)*c
      · have h0 : 0 ≤ Real.sqrt a * Real.sqrt b :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have h1 : 0 ≤ Real.sqrt (1-a) * Real.sqrt (1-b) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hh := add_le_add (mul_le_mul_of_nonneg_left hR h0) (mul_le_mul_of_nonneg_left hL h1)
        have low := mul_le_mul_of_nonneg_right aff useful
        have hcross := mul_nonneg (show 0 ≤ (U : ℝ)*c by positivity) hc
        have initial : 1-(T : ℝ)*c ≤ (1-c)*(1-(U : ℝ)*c) := by
          rw [hU]
          nlinarith only [hcross]
        rw [pairAffinity, add_mul] at low
        exact initial.trans (low.trans (hh.trans mix))
      · have zero := affinity_nonneg
          (a*pairLayerAcceptance event right (insert i marked) F (r-1) +
            (1-a)*pairLayerAcceptance event left marked F r)
          (b*pairLayerAcceptance event right (insert i marked) F (r+D-1) +
            (1-b)*pairLayerAcceptance event left marked F (r+D))
        nlinarith
    · rw [layerAcceptance_known event left right i marked free r hi,
        layerAcceptance_known event left right i marked free (r+D) hi]
      have step : (U : ℝ)*c ≤ (T : ℝ)*c := mul_le_mul_of_nonneg_right
        (show (U : ℝ) ≤ T by linarith) hc
      by_cases h : i ∈ marked
      · simp only [h, ite_true]
        exact (sub_le_sub_left step _).trans
          (ihR marked free r U br disj card (by omega) (by omega) (by omega))
      · simp only [h, ite_false]
        exact (sub_le_sub_left step _).trans
          (ihL marked free r U bl disj card (by omega) (by omega) (by omega))

/-- Every bounded-query decision tree has a uniform limit on its ability
to distinguish the two fixed-weight priors. -/
theorem pair_uniform_layer_difference {n : ℕ} {Y : Type*} (hn : 0 < n)
    (tree : BoolQueryTree (Fin n) Y) (event : Y → Bool) (r D T : ℕ)
    (budget : tree.MaxQueries ≤ T) (extent : 2*T ≤ n)
    (margin₀ : n + 8*T ≤ 8*r) (margin₁ : n + 8*T + 8*(r+D) ≤ 8*n) :
    |pairLayerAcceptance event tree ∅ Finset.univ (r+D) -
      pairLayerAcceptance event tree ∅ Finset.univ r| ≤ Real.sqrt (128*T*((D : ℝ)/n)^2) := by
  let A := pairLayerAcceptance event tree ∅ Finset.univ r
  let B := pairLayerAcceptance event tree ∅ Finset.univ (r+D)
  have bound : 1 - (T : ℝ)*(16*((D : ℝ)/n)^2) ≤ pairAffinity A B :=
    pair_layer_affinity event n D hn tree ∅ Finset.univ r T budget
      (by simp) (by simp) (by simpa using (show n + 2*T ≤ 2*n by omega))
      margin₀ (by simpa using margin₁)
  have hA : A ∈ Set.Icc 0 1 := layerAcceptance_bounds event tree ∅ Finset.univ r (by simp; omega)
  have hB : B ∈ Set.Icc 0 1 := layerAcceptance_bounds event tree ∅ Finset.univ (r+D) (by simp; omega)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have d := affinity_difference A B hA hB
  nlinarith

/-- A finite randomized program that distinguishes every input in the
two layers inherits the uniform-prior bound from its actual trees. -/
theorem pair_randomized_layer_difference {n : ℕ} {Y Ω : Type*} [Fintype Ω]
    (hn : 0 < n) (tree : Ω → BoolQueryTree (Fin n) Y) (event : Y → Bool)
    (weight : Ω → ℝ) (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (r D T : ℕ) (budget : ∀ s, (tree s).MaxQueries ≤ T) (extent : 2*T ≤ n)
    (margin₀ : n+8*T ≤ 8*r) (margin₁ : n+8*T+8*(r+D) ≤ 8*n)
    (low : ∀ S : Finset (Fin n), S.card = r →
      (∑ s, weight s * if event (Run (fun i => decide (i ∈ S)) (tree s)).1 then 1 else 0) ≤ 1/3)
    (high : ∀ S : Finset (Fin n), S.card = r+D →
      (2 : ℝ)/3 ≤ ∑ s, weight s * if event (Run (fun i => decide (i ∈ S)) (tree s)).1 then 1 else 0) :
    (1 : ℝ)/9 ≤ 128*T*((D : ℝ)/n)^2 := by
  let a (r' : ℕ) := ∑ s, weight s * pairLayerAcceptance event (tree s) ∅ Finset.univ r'
  let S : Finset (Fin n) := Finset.univ
  have reindex (r' : ℕ) : a r' =
      (∑ A ∈ S.powersetCard r', ∑ s,
        weight s * if event (Run (fun i => decide (i ∈ A)) (tree s)).1 then 1 else 0) /
      (n.choose r' : ℝ) := by
    simp only [a, pairLayerAcceptance, Finset.empty_union, Finset.card_univ, Fintype.card_fin, S]
    simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
  have card (r' : ℕ) : (∑ _ ∈ S.powersetCard r', (1 : ℝ)) = n.choose r' := by
    simp [S, nsmul_eq_mul]
  have hlo : a r ≤ 1/3 := by
    rw [reindex]
    have hp : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ _ ∈ S.powersetCard r, (1 : ℝ)/3 :=
        Finset.sum_le_sum fun A hA => low A (Finset.mem_powersetCard.mp hA).2
      _ = _ := by rw [← card r, Finset.mul_sum]; simp
  have hhi : (2 : ℝ)/3 ≤ a (r+D) := by
    rw [reindex]
    have hp : (0 : ℝ) < (n.choose (r+D) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    apply (le_div_iff₀ hp).mpr
    calc
      _ = ∑ _ ∈ S.powersetCard (r+D), (2 : ℝ)/3 := by
        rw [← card (r+D), Finset.mul_sum]; simp
      _ ≤ _ := Finset.sum_le_sum fun A hA => high A (Finset.mem_powersetCard.mp hA).2
  have hdiff : a (r+D) - a r ≤ Real.sqrt (128*T*((D : ℝ)/n)^2) := by
    unfold a
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ s, weight s * (pairLayerAcceptance event (tree s) ∅ Finset.univ (r+D) -
          pairLayerAcceptance event (tree s) ∅ Finset.univ r) := by simp only [mul_sub]
      _ ≤ ∑ s, weight s * Real.sqrt (128*T*((D : ℝ)/n)^2) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (pair_uniform_layer_difference hn (tree s) event r D T
            (budget s) extent margin₀ margin₁)) (hw s)
      _ = _ := by rw [← Finset.sum_mul, total, one_mul]
  have gap : (1 : ℝ)/3 ≤ Real.sqrt (128*T*((D : ℝ)/n)^2) := by linarith
  have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/3 by norm_num) gap 2
  rw [Real.sq_sqrt (by positivity)] at sq
  nlinarith

set_option maxHeartbeats 750000 in
/-- At square-root physical precision, every finite randomized adaptive
program has a linear worst-branch budget in the number of pair addresses. -/
theorem pair_randomized_linear_lower (k : ℕ) (hk : 8192 ≤ k)
    (h ε : ℝ) (hε : 0 < ε) (precision : ε ≤ (k : ℝ)*h^2)
    {Ω : Type*} [Fintype Ω] (tree : Ω → BoolQueryTree (Fin (k*k)) ℝ)
    (weight : Ω → ℝ) (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (T : ℕ) (budget : ∀ s, (tree s).MaxQueries ≤ T)
    (physical : (Fin (k*k) → Bool) → ℝ)
    (calibration : ∀ x, |physical x -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8)
    (correct : ∀ x, (2 : ℝ)/3 ≤
      ∑ s, if |(Run x (tree s)).1 - physical x| ≤ ε then weight s else 0) :
    k*k ≤ (1152*1024^2)*T := by
  let n := k*k
  let r := n/4
  let D := 1024*k
  have hD : 8*D ≤ n := by
    change 8*(1024*k) ≤ k*k
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right k hk
  have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
  by_cases small : 64*T ≤ n
  · let low : ℝ := (r : ℝ)*(h^2/128)
    let high : ℝ := ((r+D : ℕ) : ℝ)*(h^2/128)
    let threshold := (low+high)/2
    let event (z : ℝ) : Bool := decide (threshold < z)
    have spacing : 8*ε ≤ high-low := by
      dsimp [high, low, D]
      push_cast
      nlinarith
    have trueCount (S : Finset (Fin n)) :
        (Finset.univ.filter fun i => decide (i ∈ S) = true).card = S.card := by
      congr 1
      ext i
      simp
    have distinguish := pair_randomized_layer_difference hn tree event weight hw total r D T
      budget (by omega) (by omega) (by omega)
      (fun S hS => by
        let x : Fin n → Bool := fun i => decide (i ∈ S)
        have hc := calibration x
        rw [trueCount S, hS] at hc
        change |physical x - low| ≤ ε/8 at hc
        have good := correct x
        have split (s : Ω) :
            weight s * (if event (Run x (tree s)).1 then 1 else 0) +
              (if |(Run x (tree s)).1 - physical x| ≤ ε then weight s else 0) ≤ weight s := by
          by_cases ok : |(Run x (tree s)).1 - physical x| ≤ ε
          · have decoded : ¬threshold < (Run x (tree s)).1 := by
              dsimp [threshold]
              linarith [(abs_le.mp hc).2, (abs_le.mp ok).2]
            simp [event, decoded, ok]
          · simp [ok]
            split_ifs <;> linarith [hw s]
        have hs := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => split s
        rw [Finset.sum_add_distrib, total] at hs
        linarith)
      (fun S hS => by
        let x : Fin n → Bool := fun i => decide (i ∈ S)
        have hc := calibration x
        rw [trueCount S, hS] at hc
        change |physical x - high| ≤ ε/8 at hc
        have good := correct x
        apply good.trans
        apply Finset.sum_le_sum
        intro s _
        change (if |(Run x (tree s)).1 - physical x| ≤ ε then weight s else 0) ≤
          weight s * (if event (Run x (tree s)).1 then 1 else 0)
        by_cases ok : |(Run x (tree s)).1 - physical x| ≤ ε
        · have decoded : threshold < (Run x (tree s)).1 := by
            dsimp [threshold]
            linarith [(abs_le.mp hc).1, (abs_le.mp ok).1]
          simp [event, decoded, ok]
        · simp [ok]
          split_ifs <;> linarith [hw s])
    have div : (D : ℝ)/n = 1024/(k : ℝ) := by
      dsimp [D,n]
      push_cast
      have k0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [k0]
    rw [div] at distinguish
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [div_pow] at distinguish
    have finale : (k : ℝ)*(k : ℝ) ≤ (1152*1024^2)*(T : ℝ) := by
      have hc := mul_le_mul_of_nonneg_right distinguish (sq_nonneg (k : ℝ))
      field_simp [hk'.ne'] at hc
      nlinarith
    exact_mod_cast finale
  · have hscale : 64*T ≤ (1152*1024^2)*T := Nat.mul_le_mul_right T (by decide)
    exact (le_of_lt (Nat.lt_of_not_ge small)).trans hscale

/-- Enforce a query budget by stopping exactly when another lookup would
exceed it. An output reached within the budget is kept. -/
@[expose] def capPairTree {I Y : Type*} (fallback : Y) : ℕ → BoolQueryTree I Y → BoolQueryTree I Y
  | _, .halt y => .halt y
  | 0, .ask _ _ _ => .halt fallback
  | T+1, .ask i no yes => .ask i (capPairTree fallback T no) (capPairTree fallback T yes)

theorem capPairTree_depth {I Y : Type*} (fallback : Y) (T : ℕ) (tree : BoolQueryTree I Y) :
    (capPairTree fallback T tree).MaxQueries ≤ T := by
  induction tree generalizing T with
  | halt y => cases T <;> simp [capPairTree, MaxQueries]
  | ask i no yes ihN ihY =>
    cases T with
    | zero => simp [capPairTree, MaxQueries]
    | succ T =>
      simp only [capPairTree, MaxQueries]
      have noBound := ihN T
      have yesBound := ihY T
      omega

theorem capPairTree_preserves {I Y : Type*} (fallback : Y) (oracle : I → Bool)
    (T : ℕ) (tree : BoolQueryTree I Y) (fits : (Run oracle tree).2 ≤ T) :
    Run oracle (capPairTree fallback T tree) = Run oracle tree := by
  induction tree generalizing T with
  | halt y => cases T <;> rfl
  | ask i no yes ihN ihY =>
    cases T with
    | zero =>
      simp only [Run] at fits
      omega
    | succ T =>
      cases bit : oracle i
      · simp only [Run, bit, Bool.false_eq_true, ite_false] at fits
        simp [capPairTree, Run, bit, ihN T (by omega)]
      · simp only [Run, bit, ite_true] at fits
        simp [capPairTree, Run, bit, ihY T (by omega)]

/-- The same linear lower bound holds for the worst executed query
budget, even for source trees with inconsistent unreachable branches. -/
theorem pair_randomized_linear_executed_lower (k : ℕ) (hk : 8192 ≤ k)
    (h ε : ℝ) (hε : 0 < ε) (precision : ε ≤ (k : ℝ)*h^2)
    {Ω : Type*} [Fintype Ω] (tree : Ω → BoolQueryTree (Fin (k*k)) ℝ)
    (weight : Ω → ℝ) (hw : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (T : ℕ) (budget : ∀ s x, (Run x (tree s)).2 ≤ T)
    (physical : (Fin (k*k) → Bool) → ℝ)
    (calibration : ∀ x, |physical x -
      ((Finset.univ.filter fun i => x i = true).card : ℝ) * (h^2/128)| ≤ ε/8)
    (correct : ∀ x, (2 : ℝ)/3 ≤
      ∑ s, if |(Run x (tree s)).1 - physical x| ≤ ε then weight s else 0) :
    k*k ≤ (1152*1024^2)*T := by
  apply pair_randomized_linear_lower k hk h ε hε precision
    (fun s => capPairTree 0 T (tree s)) weight hw total T (fun s => capPairTree_depth 0 T (tree s))
    physical calibration
  intro x
  have preserved (s : Ω) : Run x (capPairTree 0 T (tree s)) = Run x (tree s) :=
    capPairTree_preserves 0 x T (tree s) (budget s x)
  simpa only [preserved] using correct x

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
