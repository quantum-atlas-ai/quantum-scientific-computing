module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalRecord
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The periodic strip operator has a unit lower bound with the zero-mode
gauge imposed. The estimate passes to every physical principal segment,
without requiring a lower bound as part of its numerical certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity

open scoped BigOperators
open GridOracle SegmentInitialization CylinderFourier PhysicalModalLoads
open SchurTrace
noncomputable section

def inner {n : ℕ} [NeZero n] (a b : ZMod n → ℝ) : ℝ := ∑ x, a x*b x

/-- This quadratic formula uses the outgoing horizontal and vertical
    weights of the physical empty-oracle lattice. -/
theorem wet_energy {n : ℕ} [NeZero n] (j : ZMod n) (u : ZMod n → ℝ) :
    inner u ((wet j).mulVec u) =
      (n : ℝ)^2*(∑ x, horizontalMobility x*(u x-u (x+1))^2 +
        verticalSymbol j*(∑ x, verticalMobility x*(u x)^2)) := by
  have hsum : (∑ x : ZMod n, u x*(horizontalMobility (x-1)*(u x-u (x-1)))) =
      ∑ x : ZMod n, u (x+1)*(horizontalMobility x*(u (x+1)-u x)) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod n))
      (fun x => u x*(horizontalMobility (x-1)*(u x-u (x-1))))
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using h.symm
  let ν := verticalSymbol j
  have hh :
      (∑ x : ZMod n, (u x*(horizontalMobility x*(u x-u (x+1)))+
          u (x+1)*(horizontalMobility x*(u (x+1)-u x)))) =
        ∑ x : ZMod n, horizontalMobility x*(u x-u (x+1))^2 :=
    Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = (n : ℝ)^2*(∑ x : ZMod n, (u x*(horizontalMobility x*(u x-u (x+1)))+
      u x*(horizontalMobility (x-1)*(u x-u (x-1)))+ν*(verticalMobility x*(u x)^2))) := by
      unfold inner
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [wet_apply]; unfold ν; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      rw [hsum,← Finset.sum_add_distrib,hh]

/-- The same summation by parts with unit mobilities. -/
theorem unweighted_energy {n : ℕ} [NeZero n] (j : ZMod n) (u : ZMod n → ℝ) :
    inner u ((unweighted j).mulVec u) =
      (n : ℝ)^2*((∑ x, (u x-u (x+1))^2) + verticalSymbol j*(∑ x, (u x)^2)) := by
  let s : ZMod n → ℝ := fun x => u x*(u x-u (x-1))
  have hsum : (∑ x, s x) = ∑ x : ZMod n, u (x+1)*(u (x+1)-u x) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) s
    simpa only [s,Equiv.coe_addRight,add_sub_cancel_right] using h.symm
  unfold inner
  simp only [unweighted_apply]
  calc
    _ = (n : ℝ)^2*(∑ x : ZMod n,
        (u x*(u x-u (x+1))+s x+verticalSymbol j*(u x)^2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [s]; ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      have h : (∑ x : ZMod n, (u x*(u x-u (x+1))+u (x+1)*(u (x+1)-u x))) =
          ∑ x : ZMod n, (u x-u (x+1))^2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum,← Finset.sum_add_distrib,h]

/-- Positivity of the physical weighted stiffness. -/
theorem wet_nonneg {n : ℕ} [NeZero n] (j : ZMod n) (u : ZMod n → ℝ) :
    0 ≤ inner u ((wet j).mulVec u) := by
  rw [wet_energy]
  have h (a : Bool) (x : ZMod n) : 0 ≤ GridOracle.decode (rawWord none (a,x,0)) := by
    unfold GridOracle.decode
    split <;> split <;> norm_num
  have h₀ : 0 ≤ ∑ x : ZMod n, horizontalMobility x*(u x-u (x+1))^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h false x) (sq_nonneg _)
  have h₁ : 0 ≤ ∑ x : ZMod n, verticalMobility x*(u x)^2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h true x) (sq_nonneg _)
  have hj : 0 ≤ verticalSymbol j := (sq_nonneg _ |> mul_nonneg (by norm_num : (0:ℝ) ≤ 16)).trans
    (vertical_symbol_lower j)
  positivity

/-- A sum along the first r cyclic bonds equals the endpoint difference. -/
theorem path_sum {n : ℕ} (u : ZMod n → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.range r, (u ((i : ZMod n)+1)-u (i : ZMod n)) = u (r : ZMod n)-u 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

/-- One anchored coordinate is bounded by the square-sum of physical bonds. -/
theorem anchored_point {n : ℕ} [NeZero n] (u : ZMod n → ℝ) (h0 : u 0 = 0) (x : ZMod n) :
    (u x)^2 ≤ (n : ℝ)*(∑ i : ZMod n, (u i-u (i+1))^2) := by
  let d := fun i : ℕ => u ((i : ZMod n)+1)-u (i : ZMod n)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range x.val) d (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  have he : ∑ i ∈ Finset.range x.val, d i = u x := by
    rw [show (∑ i ∈ Finset.range x.val, d i) = _ from path_sum u x.val,
      ZMod.natCast_zmod_val,h0,sub_zero]
  rw [he,mul_comm] at h
  have hu : ∑ i ∈ Finset.range x.val, (d i)^2 ≤ ∑ i : ZMod n, (u i-u (i+1))^2 := by
    let emb : Fin (x.val) ↪ ZMod n := ⟨fun i => (i.val : ZMod n),by
      intro a b hab
      have ha := ZMod.val_natCast_of_lt (a.isLt.trans (ZMod.val_lt x))
      have hb := ZMod.val_natCast_of_lt (b.isLt.trans (ZMod.val_lt x))
      apply Fin.ext
      simpa only [ha,hb] using congrArg ZMod.val hab⟩
    calc
      _ = ∑ i : Fin x.val, (d i.val)^2 := (Fin.sum_univ_eq_sum_range (fun i => (d i)^2) _).symm
      _ = ∑ i ∈ Finset.univ.map emb, (u i-u (i+1))^2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (u ((i.val : ZMod n)+1)-u (i.val : ZMod n))^2 =
          (u (i.val : ZMod n)-u ((i.val : ZMod n)+1))^2
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hv : (x.val : ℝ) ≤ n := by exact_mod_cast (ZMod.val_lt x).le
  have hp : (0 : ℝ) ≤ ∑ i : ZMod n, (u i-u (i+1))^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h.trans (mul_le_mul hv hu (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- The anchored zero-frequency Laplacian has unit coercivity at the
    scaling used by the concrete modal table. -/
theorem pinned_unweighted {n : ℕ} [NeZero n] (u : ZMod n → ℝ) (hu : u 0 = 0) :
    ∑ i, (u i)^2 ≤ inner u ((unweighted (0 : ZMod n)).mulVec u) := by
  rw [unweighted_energy,zero_symbol,zero_mul,add_zero]
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => anchored_point u hu i)
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  convert h using 1
  ring

/-- The nonzero modes have a positive shift even without a gauge. -/
theorem shifted_unweighted {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (u : ZMod n → ℝ) :
    ∑ i, (u i)^2 ≤ inner u ((unweighted j).mulVec u) := by
  rw [unweighted_energy]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hf : (1 : ℝ) ≤ folded j := by exact_mod_cast (folded_pos j hj)
  have hh := mul_le_mul_of_nonneg_left (vertical_symbol_lower j) (sq_nonneg (n : ℝ))
  have he : (n : ℝ)^2*(16*((folded j : ℝ)/(n : ℝ))^2) = 16*(folded j : ℝ)^2 := by
    field_simp
  rw [he] at hh
  have hv : 1 ≤ (n : ℝ)^2*verticalSymbol j := by
    nlinarith only [hh,hf,sq_nonneg ((folded j : ℝ)-1)]
  rw [mul_add,← mul_assoc]
  have hq : 0 ≤ ∑ i : ZMod n, (u i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_le_mul_of_nonneg_right hv hq
  have hp : 0 ≤ (n : ℝ)^2*(∑ x : ZMod n, (u x-u (x+1))^2) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [hm,hp]

/-- The cubic mobility correction only increases the modal quadratic. -/
theorem modal_lower {n : ℕ} [NeZero n] (j : ZMod n) (u : ZMod n → ℝ) :
    inner u ((unweighted j).mulVec u) ≤ inner u ((modalMatrix 64 j).mulVec u) := by
  have hfun : (modalMatrix 64 j).mulVec u = fun x =>
      (unweighted j).mulVec u x+64*(unweighted j).mulVec ((wet j).mulVec ((unweighted j).mulVec u)) x :=
    funext (modalMatrix_apply 64 j u)
  rw [hfun]
  have h :
      inner u (fun x => (unweighted j).mulVec u x+
        64*(unweighted j).mulVec ((wet j).mulVec ((unweighted j).mulVec u)) x) =
      inner u ((unweighted j).mulVec u)+64*
        inner u ((unweighted j).mulVec ((wet j).mulVec ((unweighted j).mulVec u))) := by
    unfold inner
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  have hm := unweighted_move j u ((wet j).mulVec ((unweighted j).mulVec u))
  change inner u ((unweighted j).mulVec ((wet j).mulVec ((unweighted j).mulVec u))) =
    inner ((unweighted j).mulVec u) ((wet j).mulVec ((unweighted j).mulVec u)) at hm
  rw [hm]
  linarith only [wet_nonneg j ((unweighted j).mulVec u)]

/-- Every nonzero-frequency mode and every pinned zero mode has a unit
    lower bound before any principal segment is eliminated. -/
theorem modal_unit {n : ℕ} [NeZero n] (j : ZMod n) (u : ZMod n → ℝ)
    (gauge : j=0 → u 0=0) : ∑ i, (u i)^2 ≤ inner u ((modalMatrix 64 j).mulVec u) := by
  apply le_trans _ (modal_lower j u)
  by_cases hj : j=0
  · subst j
    exact pinned_unweighted u (gauge rfl)
  · exact shifted_unweighted j hj u


/-- Edge weights in the same row are exactly the weights in the
    transposed neighbour row. -/
theorem wet_symmetric {n : ℕ} [NeZero n] (j x y : ZMod n) : wet j x y = wet j y x := by
  have h₁ : (y = x+1) ↔ (x = y-1) := by
    exact ⟨fun h => by rw [h,add_sub_cancel_right],fun h => by rw [h,sub_add_cancel]⟩
  have h₂ : (y = x-1) ↔ (x = y+1) := by
    exact ⟨fun h => by rw [h,sub_add_cancel],fun h => by rw [h,add_sub_cancel_right]⟩
  by_cases hxy : x=y
  · rw [hxy]
  obtain hxy' := Ne.symm hxy
  unfold wet
  rw [ite_eq_right hxy,ite_eq_right hxy']
  have ha : horizontalMobility (y-1) * (if x = y-1 then (1 : ℝ) else 0) =
        horizontalMobility x * (if y=x+1 then 1 else 0) := by
      by_cases h : y=x+1
      · rw [ite_eq_left h,ite_eq_left (h₁.1 h),← h₁.1 h]
      · rw [ite_eq_right h,ite_eq_right (fun he => h (h₁.2 he))]
        ring
  have hb : horizontalMobility y * (if x=y+1 then (1 : ℝ) else 0) =
        horizontalMobility (x-1) * (if y=x-1 then 1 else 0) := by
      by_cases h' : y=x-1
      · rw [ite_eq_left h',ite_eq_left (h₂.1 h'),h']
      · rw [ite_eq_right h',ite_eq_right (fun he => h' (h₂.2 he))]
        ring
  rw [ha,hb]
  ring

/-- The exact product B K B preserves the transpose symmetry. -/
theorem modal_symmetric {n : ℕ} [NeZero n] (j x y : ZMod n) :
    modalMatrix 64 j x y = modalMatrix 64 j y x := by
  have hB : (unweighted j).transpose = unweighted j := by
    ext x y
    exact unweighted_symmetric _ _ _
  have hK : (wet j).transpose = wet j := by
    ext x y
    exact wet_symmetric _ _ _
  have h : (modalMatrix 64 j).transpose = modalMatrix 64 j := by
    unfold modalMatrix
    rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,hB,hK,
      ← Matrix.mul_assoc]
  exact (congrFun (congrFun h x) y).symm

/-- The gauge row used by the generator has diagonal one. Its remaining
    entries and the off-diagonals of the gauge column are zero. -/
def matrix {n : ℕ} [NeZero n] (j : ZMod n) : Entries (ZMod n) :=
  fun x y => if j=0 ∧ (x=0 ∨ y=0) then if x=y then 1 else 0 else modalMatrix 64 j x y

theorem matrix_symmetric {n : ℕ} [NeZero n] (j x y : ZMod n) : matrix j x y = matrix j y x := by
  unfold matrix
  by_cases h : j=0 ∧ (x=0 ∨ y=0)
  · have h' : j=0 ∧ (y=0 ∨ x=0) := ⟨h.1,h.2.symm⟩
    rw [ite_eq_left h,ite_eq_left h']
    by_cases he : x=y
    · rw [he]
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
  · have h' : ¬(j=0 ∧ (y=0 ∨ x=0)) := fun h' => h ⟨h'.1,h'.2.symm⟩
    rw [ite_eq_right h,ite_eq_right h']
    exact modal_symmetric _ _ _

/-- Extending a vector by zero lifts a principal quadratic to the
    original matrix without changing either form. -/
theorem restrict_energy {I : Type*} [Fintype I] [DecidableEq I]
    (a : Entries I) (d : Finset I) (x : I → ℝ) :
    SchurBlocks.quadratic a Finset.univ (fun i => if i ∈ d then x i else 0) =
      SchurBlocks.quadratic a d x := by
  unfold SchurBlocks.quadratic
  have he (i : I) :
      (∑ j : I, a i j*(if i∈d then x i else 0)*(if j∈d then x j else 0)) =
      if i∈d then ∑ j ∈ d, a i j*x i*x j else 0 := by
    by_cases hi : i∈d
    · simp only [ite_eq_left hi,mul_ite,mul_zero]
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    · simp [hi]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The formal gauge replacement is the direct sum of the pinned
    physical quadratic and the square at the gauge coordinate. -/
theorem gauge_energy {n : ℕ} [NeZero n] (x : ZMod n → ℝ) :
    SchurBlocks.quadratic (matrix (0 : ZMod n)) Finset.univ x =
      (x 0)^2+inner (fun i => if i=0 then 0 else x i)
        ((modalMatrix 64 (0 : ZMod n)).mulVec (fun i => if i=0 then 0 else x i)) := by
  have h (i j : ZMod n) :
      matrix 0 i j*x i*x j =
        (if i=0 ∧ j=0 then (x 0)^2 else 0)+
          ((if i=0 then 0 else x i)*modalMatrix 64 (0 : ZMod n) i j*(if j=0 then 0 else x j)) := by
    by_cases hi : i=0 <;> by_cases hj : j=0
    · subst i
      subst j
      simp only [matrix,ite_true,true_and,or_self,one_mul,mul_zero,zero_mul,add_zero,pow_two]
    · subst i
      simp [matrix,hj,Ne.symm hj]
    · subst j
      simp [matrix,hi]
    · simp only [matrix,hi,hj,or_self,and_false,ite_false,zero_add]
      ring
  unfold SchurBlocks.quadratic inner Matrix.mulVec dotProduct
  simp_rw [h, Finset.sum_add_distrib, Finset.mul_sum]
  have hdelta (i : ZMod n) : (∑ j : ZMod n, if i=0 ∧ j=0 then (x 0)^2 else 0) =
      if i=0 then (x 0)^2 else 0 := by
    by_cases hi : i=0 <;> simp [hi]
  simp_rw [hdelta,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_assoc]

/-- Every physical principal part of the gauge-corrected operator keeps
    the unit pivot margin. -/
theorem principal_unit {n : ℕ} [NeZero n] (j : ZMod n) (d : Finset (ZMod n)) (x : ZMod n → ℝ) :
    (∑ i ∈ d, (x i)^2) ≤ SchurBlocks.quadratic (matrix j) d x := by
  let y : ZMod n → ℝ := fun i => if i ∈ d then x i else 0
  have hq : SchurBlocks.quadratic (matrix j) Finset.univ y =
    SchurBlocks.quadratic (matrix j) d x := restrict_energy _ _ _
  have hnorm : ∑ i : ZMod n, (y i)^2 = ∑ i ∈ d, (x i)^2 := by
    dsimp only [y]
    simp only [apply_ite (fun z : ℝ => z^2),zero_pow (by decide : 2 ≠ 0),Finset.sum_ite,
      Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const_zero,add_zero]
  rw [← hnorm,← hq]
  by_cases hj : j=0
  · subst j
    let z : ZMod n → ℝ := fun i => if i=0 then 0 else y i
    have hz : z 0 = 0 := by simp [z]
    have hm := modal_unit (0 : ZMod n) z (fun _ => hz)
    rw [gauge_energy]
    have hsum : (∑ i : ZMod n, (y i)^2) = (y 0)^2+∑ i : ZMod n, (z i)^2 := by
      conv_lhs => arg 2; intro i; rw [show (y i)^2 =
        (if i=0 then (y 0)^2 else 0)+(z i)^2 by by_cases h : i=0 <;> simp_all [z]]
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [hsum]
    exact add_le_add_right hm _
  · have hf : matrix j = modalMatrix 64 j := by funext i l; simp [matrix,hj]
    rw [hf]
    have hm := modal_unit j y (fun he => False.elim (hj he))
    have hh : SchurBlocks.quadratic (modalMatrix 64 j) Finset.univ y =
      inner y ((modalMatrix 64 j).mulVec y) := by
      unfold SchurBlocks.quadratic inner Matrix.mulVec dotProduct
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    rwa [hh]

/-- The exact physical pivot margin follows for every order of live
    columns of a principal segment. -/
theorem principal_pivots {n : ℕ} [NeZero n] (j : ZMod n) (d : Finset (ZMod n))
    (p : ℕ → ZMod n) (depth : ℕ)
    (live_p : ∀ t < depth, p t ∈ live p d t) :
    ∀ t < depth, 1 ≤ exactTrace p (matrix j) t (p t) (p t) :=
  SchurBlocks.trace_coercive _ _ _ _ live_p (fun i j' _ _ => matrix_symmetric j i j')
    (principal_unit j d)


/-- The load and test indices stay outside the physical pivot block.
    A trace on the full augmented system therefore has the same physical
    submatrix as the trace on the original operator. -/
theorem augmented_physical_trace {I R : Type*} (a : Entries I) (load obs : R → I → ℝ)
    (offset : Entries R) (p : ℕ → I) (depth : ℕ) :
    ∀ i j, exactTrace (fun t => (Sum.inl (p t) : I ⊕ R))
        (augmented a load obs offset) depth (.inl i) (.inl j) = exactTrace p a depth i j := by
  induction depth with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    intro i j
    simp only [exactTrace,step,ih]

/-- Adjoining the physical mode's actual load and observation columns
    preserves the unit margin for every live physical pivot. -/
theorem augmented_principal_pivots {n : ℕ} [NeZero n] {R : Type} (j : ZMod n)
    (d : Finset (ZMod n)) (p : ℕ → ZMod n) (depth : ℕ)
    (load obs : R → ZMod n → ℝ) (offset : Entries R)
    (live_p : ∀ t < depth, p t ∈ live p d t) :
    ∀ t < depth, 1 ≤ exactTrace (fun u => Sum.inl (p u))
      (augmented (matrix j) load obs offset) t (.inl (p t)) (.inl (p t)) := by
  intro t ht
  rw [augmented_physical_trace]
  exact principal_pivots j d p depth live_p t ht

end

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity
