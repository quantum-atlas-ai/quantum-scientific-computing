module

public import QuantumScientificComputing.WetDryQuantumInverseScale.CyclicStencilCut
public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentTraceAlignment
import Mathlib.Tactic.Linarith

/-!

A precise decomposition of the global augmented modal operator into
two incident subintervals with their physical seam. The periodic
off-diagonal entries are adjoined at the root.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalIntervalRecord

open SchurTrace
open SegmentInitialization (augmented)
open ModalCoercivity (matrix)
open CyclicStencilCut (zero_across)

noncomputable section

/-- Open-strip coefficients forget only long ordinary-index edges.
    The sparse cyclic stencil identifies these as wrapping edges. -/
def openMatrix {n : ℕ} [NeZero n] (j : ZMod n) (x y : ZMod n) : ℝ :=
  if x.val+3 < y.val ∨ y.val+3 < x.val then 0 else matrix j x y

/-- The interval guard retains physical sites in its half-open range
    and also retains every observation and load index. -/
def interval {n : ℕ} {R : Type*} (first last : ℕ) : ZMod n ⊕ R → Prop
  | .inl x => first ≤ x.val ∧ x.val < last
  | .inr _ => True

instance {n : ℕ} {R : Type*} (first last : ℕ) (x : ZMod n ⊕ R) :
    Decidable (interval first last x) := by
  cases x <;> unfold interval <;> infer_instance

/-- An exact interval record padded by zeros onto the global labels. -/
def block {n : ℕ} [NeZero n] {R : Type*} (j : ZMod n)
    (load obs : R → ZMod n → ℝ) (first last : ℕ) : Entries (ZMod n ⊕ R) :=
  fun x y => if interval first last x ∧ interval first last y then
    augmented (openMatrix j) load obs 0 x y else 0

/-- Only the opposing physical port strips contribute to the open seam. -/
def seam {n : ℕ} [NeZero n] {R : Type*} (j : ZMod n) (first cut last : ℕ) :
    Entries (ZMod n ⊕ R)
  | .inl x,.inl y =>
    if (first ≤ x.val ∧ x.val < cut ∧ cut ≤ y.val ∧ y.val < last) ∨
       (first ≤ y.val ∧ y.val < cut ∧ cut ≤ x.val ∧ x.val < last) then
      openMatrix j x y
    else 0
  | _,_ => 0

/-- Splitting the interval duplicates only auxiliary labels. Their
    initial block is zero, and the child load and test rows add exactly. -/
theorem split_interval {n : ℕ} [NeZero n] {R : Type*} (j : ZMod n)
    (load obs : R → ZMod n → ℝ) (first cut last : ℕ) (h₀ : first ≤ cut) (h₁ : cut ≤ last) :
    block j load obs first last = block j load obs first cut+block j load obs cut last+seam j first cut last := by
  funext p q
  have splitSite (x : ZMod n) :
      (first ≤ x.val ∧ x.val < last) ↔
        (first ≤ x.val ∧ x.val < cut) ∨ (cut ≤ x.val ∧ x.val < last) := by omega
  have disjoint (x : ZMod n) :
      ¬((first ≤ x.val ∧ x.val < cut) ∧ (cut ≤ x.val ∧ x.val < last)) := by omega
  cases p with
  | inr i =>
    cases q with
    | inr l => simp [block,interval,augmented,seam]
    | inl y =>
      simp only [block,interval,true_and,augmented,seam,Pi.add_apply,add_zero,splitSite]
      by_cases hy : first ≤ y.val ∧ y.val < cut
      · have hy' : ¬ (cut ≤ y.val ∧ y.val < last) := fun h => disjoint y ⟨hy,h⟩
        simp [hy,hy']
      · simp [hy]
  | inl x =>
    cases q with
    | inr i =>
      simp only [block,interval,and_true,augmented,seam,Pi.add_apply,add_zero,splitSite]
      by_cases hx : first ≤ x.val ∧ x.val < cut
      · have hx' : ¬ (cut ≤ x.val ∧ x.val < last) := fun h => disjoint x ⟨hx,h⟩
        simp [hx,hx']
      · simp [hx]
    | inl y =>
      simp only [block,interval,augmented,seam,Pi.add_apply,splitSite]
      have ha :
          (first ≤ x.val ∧ x.val < cut ∧ cut ≤ y.val ∧ y.val < last) ↔
            (first ≤ x.val ∧ x.val < cut) ∧ (cut ≤ y.val ∧ y.val < last) := by tauto
      have hb :
          (first ≤ y.val ∧ y.val < cut ∧ cut ≤ x.val ∧ x.val < last) ↔
            (first ≤ y.val ∧ y.val < cut) ∧ (cut ≤ x.val ∧ x.val < last) := by tauto
      simp only [ha,hb]
      by_cases hx : first ≤ x.val ∧ x.val < cut <;> by_cases hy : first ≤ y.val ∧ y.val < cut
      · have hx' : ¬ (cut ≤ x.val ∧ x.val < last) := fun h => disjoint x ⟨hx,h⟩
        have hy' : ¬ (cut ≤ y.val ∧ y.val < last) := fun h => disjoint y ⟨hy,h⟩
        simp [hx,hy,hx',hy']
      · have hx' : ¬ (cut ≤ x.val ∧ x.val < last) := fun h => disjoint x ⟨hx,h⟩
        simp [hx,hy,hx']
      · have hy' : ¬ (cut ≤ y.val ∧ y.val < last) := fun h => disjoint y ⟨hy,h⟩
        simp [hx,hy,hy']
      · simp only [hx,hy,false_or,false_and,or_false,ite_false,zero_add,add_zero]
        rfl

/-- The open seam is supported on the last three left coordinates and
    the first three right coordinates, in exactly the two orientations
    emitted by the runtime. -/
theorem seam_of_ports {n : ℕ} [NeZero n] {R : Type*}
    (j : ZMod n) (first cut last : ℕ) (x y : ZMod n) :
    (seam (R := R) j first cut last) (.inl x) (.inl y) =
      if (first ≤ x.val ∧ x.val < cut ∧ cut ≤ x.val+3 ∧ cut ≤ y.val ∧ y.val < last ∧ y.val < cut+3) ∨
         (first ≤ y.val ∧ y.val < cut ∧ cut ≤ y.val+3 ∧ cut ≤ x.val ∧ x.val < last ∧ x.val < cut+3)
      then openMatrix j x y else 0 := by
  simp only [seam]
  split
  · rename_i he
    split
    · rfl
    · rename_i hn
      have hz : x.val+3 < y.val ∨ y.val+3 < x.val := by omega
      simp only [openMatrix,ite_eq_left hz]
  · rename_i he
    have hno : ¬ ((first ≤ x.val ∧ x.val < cut ∧ cut ≤ x.val+3 ∧ cut ≤ y.val ∧ y.val < last ∧ y.val < cut+3) ∨
      (first ≤ y.val ∧ y.val < cut ∧ cut ≤ y.val+3 ∧ cut ≤ x.val ∧ x.val < last ∧ x.val < cut+3)) := by omega
    rw [ite_eq_right hno]

/-- The ordinary distance agrees with the cyclic one except at the
    first and last three physical indices. -/
theorem openMatrix_eq_of_not_wrap {n : ℕ} [NeZero n] (j : ZMod n) (x y : ZMod n)
    (h : ¬ ((x.val < 3 ∧ n ≤ y.val+3) ∨ (y.val < 3 ∧ n ≤ x.val+3))) :
    openMatrix j x y = matrix j x y := by
  have hx : x.val < n := ZMod.val_lt x
  have hy : y.val < n := ZMod.val_lt y
  unfold openMatrix
  split
  · rename_i hf
    rcases hf with hf | hf
    · have hb : y.val+3 < n+x.val := by omega
      have he := (zero_across j x.val y.val hy hf hb).1
      simpa only [ZMod.natCast_zmod_val] using he.symm
    · have hb : x.val+3 < n+y.val := by omega
      have he := (zero_across j y.val x.val hx hf hb).2
      simpa only [ZMod.natCast_zmod_val] using he.symm
  · rfl

end

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalIntervalRecord
