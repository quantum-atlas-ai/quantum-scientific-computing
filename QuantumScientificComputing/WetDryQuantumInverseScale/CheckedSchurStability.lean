module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentGenerator
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Totality and stability of the checked integer elimination at the
actual table dimensions. The contract bounds the exact active entries;
the runtime test acts on the integer pivot, including exhausted slots.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CheckedSchurStability

open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)
open SchurTrace SegmentGenerator

/-- A signed word fits exactly when its decoded magnitude fits. -/
theorem magnitude (x : SizedSignedRuntime.Word) :
    (evaluate x).natAbs = SizedBitRuntime.value x.magnitude := by
  unfold evaluate
  cases x.negative <;> simp

/-- A fitting integer update cannot fail at the destination resize. -/
theorem update_exists {w : ℕ} (a b c p : Slot w) (hp : 0 < evaluate p.code)
    (hfit : (((evaluate a.code*evaluate p.code-evaluate b.code*evaluate c.code)/
      evaluate p.code)).natAbs < 2^w) :
    ∃ out, (BoundedSchurWord.update a b c p).value = some out := by
  let run := MeteredBitRuntime.Signed.schur a.code b.code c.code p.code
  have h := MeteredBitRuntime.Signed.schur_correct a.code b.code c.code p.code hp
  have hm : SizedBitRuntime.value run.value.magnitude < 2^w := by
    rw [← magnitude]
    change (evaluate (MeteredBitRuntime.Signed.schur a.code b.code c.code p.code).value).natAbs < _
    rwa [h]
  exact BoundedSchurWord.pack_exists w run.value hm

/-- Bounded per-cell writers succeed throughout the finite table. -/
theorem fill_exists {w d : ℕ} (op : Fin d → Fin d → MeteredBitRuntime.Run (Option (Slot w)))
    (todo : List (Fin d × Fin d)) (a : Table w d)
    (h : ∀ i j, (i,j) ∈ todo → ∃ x, (op i j).value = some x) :
    ∃ out, (fill op todo a).value = some out := by
  induction todo generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons loc rest ih =>
    obtain ⟨i,j⟩ := loc
    obtain ⟨cell,hc⟩ := h i j List.mem_cons_self
    obtain ⟨out,hout⟩ := ih (put a i j cell) (fun i j hm => h i j (List.mem_cons_of_mem _ hm))
    refine ⟨out,?_⟩
    simpa only [fill,hc] using hout

/-- The executable sign and nonzero test accepts every positive integer pivot. -/
theorem positive_accepts {w : ℕ} (p : Fin 15) (a : Table w 15) (hp : 0 < payload a p p) :
    positivePivot p a = true := by
  let x := (look a p p).code
  change 0 < evaluate x at hp
  have hsign : x.negative = false := by
    cases hn : x.negative
    · rfl
    · simp only [evaluate,hn,ite_true] at hp
      omega
  have hval : 0 < SizedBitRuntime.value x.magnitude := by
    simp only [evaluate,hsign,Bool.false_eq_true,ite_false] at hp
    exact_mod_cast hp
  change (!x.negative && SizedSignedRuntime.nonzero x.magnitude.bits) = true
  rw [hsign,Bool.not_false,Bool.true_and]
  exact (SizedSignedRuntime.nonzero_correct _).2 hval

/-- Positivity and fit of the numerical update imply actual successful
    execution of the checked pivot and all its table writes. -/
theorem checkedPivot_exists {w : ℕ} (p : Fin 15) (a : Table w 15)
    (hp : 0 < payload a p p)
    (hfit : ∀ i j, (integerStep p (payload a) i j).natAbs < 2^w) :
    ∃ out, (checkedPivot p a).value = some out ∧ payload out = integerStep p (payload a) := by
  let write := fun i j => BoundedSchurWord.update (look a i j) (look a i p)
    (look a p j) (look a p p)
  obtain ⟨out,h⟩ := fill_exists write (cells 15) (blank w 15)
    (fun i j _ => update_exists _ _ _ _ hp (hfit i j))
  have h₀ : (pivot p a).value = some out := h
  refine ⟨out,?_,pivot_correct _ _ _ h₀ hp⟩
  unfold checkedPivot
  rw [ite_eq_left (positive_accepts p a hp)]
  exact h₀

noncomputable section

/-- Compare the decoded integer payload uniformly over the current record. -/
def closeTo {w : ℕ} (bits : ℕ) (a : Table w 15) (r : Entries (Fin 15)) (ε : ℝ) : Prop :=
  ∀ i j, |fromInteger bits (payload a) i j-r i j| ≤ ε

/-- Bound the mantissa from the decoded interval using the spare integer digits. -/
theorem fits_of_decoded {w bits : ℕ} (x : ℤ) (M ε r : ℝ)
    (hr : |r| ≤ M) (he : |(x : ℝ)/(2 : ℝ)^bits-r| ≤ ε)
    (hcapacity : (M+ε)*(2 : ℝ)^bits < (2 : ℝ)^w) : x.natAbs < 2^w := by
  have hs : 0 < (2 : ℝ)^bits := by positivity
  have h := (abs_add_le ((x : ℝ)/(2 : ℝ)^bits-r) r).trans (add_le_add he hr)
  rw [sub_add_cancel,abs_div,abs_of_pos hs] at h
  have hb := ((div_le_iff₀ hs).1 h)
  have ht : |(x : ℝ)| < (2 : ℝ)^w := by
    linarith only [hb,hcapacity]
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at ht
  exact_mod_cast ht

/-- One actual fixed-point pivot succeeds and has a certified forward
    error. The bound includes the overflow test of every emitted cell. -/
theorem checkedPivot_stable {w : ℕ} (bits : ℕ) (p : Fin 15) (a : Table w 15)
    (r : Entries (Fin 15)) (M N ε : ℝ) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hs : ε ≤ 1/2)
    (hdiag : 1 ≤ r p p) (hbound : ∀ i j, |r i j| ≤ M)
    (hnext : ∀ i j, |step p r i j| ≤ N) (h : closeTo bits a r ε)
    (hcap : (N+((growth M-1)*ε+1/(2 : ℝ)^bits))*(2 : ℝ)^bits < (2 : ℝ)^w) :
    ∃ out, (checkedPivot p a).value = some out ∧
      closeTo bits out (step p r) ((growth M-1)*ε+1/(2 : ℝ)^bits) := by
  have hp : 0 < payload a p p := by
    have hc : 0 < fromInteger bits (payload a) p p := by
      linarith only [(abs_le.mp (h p p)).1,hdiag,hs]
    change 0 < (payload a p p : ℝ)/(2 : ℝ)^bits at hc
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).1 hc
  have hr := integerStep_sound bits p (payload a) hp
  have err (i j : Fin 15) :
      |fromInteger bits (integerStep p (payload a)) i j-step p r i j| ≤
        (growth M-1)*ε+1/(2 : ℝ)^bits := by
    rw [hr]
    have he := fixedStep_error bits p i j r (fromInteger bits (payload a)) M ε hM hε hs
      hdiag (hbound i p) (hbound p j) (h i j) (h i p) (h p j) (h p p)
    simpa only [show growth M-1 = 1+3*(M+1)+2*(M+1)^2 by unfold growth; ring] using he
  have hf (i j : Fin 15) : (integerStep p (payload a) i j).natAbs < 2^w :=
    fits_of_decoded (w := w) (integerStep p (payload a) i j) N _ _ (hnext i j) (err i j) hcap
  obtain ⟨out,ho,hd⟩ := checkedPivot_exists p a hp hf
  refine ⟨out,ho,fun i j => ?_⟩
  rw [hd]
  exact err i j


def Margin (bits : ℕ) (M ε : ℝ) (h : ℕ) : ℝ :=
  (growth M)^h*(ε+1/(2 : ℝ)^bits)

/-- The exact trace used to control the actual short-list recursion. -/
def exactRun (r : Entries (Fin 15)) (ps : List (Fin 15)) : Entries (Fin 15) :=
  SchurBlocks.eliminate ps r

/-- Bounds on exact stages, including the final reduced table. -/
def BoundedTrace (M : ℝ) : Entries (Fin 15) → List (Fin 15) → Prop
  | r, [] => ∀ i j, |r i j| ≤ M
  | r, p::ps => (∀ i j, |r i j| ≤ M) ∧ 1 ≤ r p p ∧ BoundedTrace M (step p r) ps

/-- Inducting over the actual checked pivot list proves termination of
    every pivot and the decoded error of the emitted reduced table. -/
theorem eliminate_stable {w : ℕ} (bits : ℕ) (a : Table w 15) (r : Entries (Fin 15))
    (ps : List (Fin 15)) (M ε : ℝ) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (ht : BoundedTrace M r ps) (h : closeTo bits a r ε)
    (small : Margin bits M ε ps.length ≤ 1/2)
    (capacity : (M+1)*(2 : ℝ)^bits < (2 : ℝ)^w) :
    ∃ out, (eliminate ps a).value = some out ∧
      closeTo bits out (exactRun r ps) (Margin bits M ε ps.length) := by
  let b := 1/(2 : ℝ)^bits
  let g := growth M
  have hb : 0 < b := by dsimp only [b]; positivity
  have hg : 1 ≤ g := by unfold g growth; nlinarith only [hM,sq_nonneg (M+1)]
  have hold (u : Entries (Fin 15)) (ls : List (Fin 15)) :
      BoundedTrace M u ls → ∀ i j, |u i j| ≤ M := by
    cases ls
    · exact id
    · exact fun ht => ht.1
  have hs :
      ∀ (ls : List (Fin 15)) (a : Table w 15) (r : Entries (Fin 15)) (η : ℝ),
        b ≤ η → BoundedTrace M r ls → closeTo bits a r η →
        g^ls.length*η ≤ 1/2 →
        ∃ out, (eliminate ls a).value = some out ∧ closeTo bits out (exactRun r ls) (g^ls.length*η) := by
    intro ls
    induction ls with
    | nil =>
      intro a r η _ _ hr _
      exact ⟨a,rfl,by simpa only [exactRun,SchurBlocks.eliminate,List.foldl_nil,List.length_nil,pow_zero,one_mul] using hr⟩
    | cons p ps ih =>
      intro a r η hη htrace hr hsmall
      obtain ⟨hcur,hdiag,hrest⟩ := htrace
      have hm : η ≤ g^(p::ps).length*η := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hg)
      have hhalf : η ≤ 1/2 := hm.trans hsmall
      have hstep : (g-1)*η+b ≤ g*η := by linarith only [hη]
      have hprod : g^ps.length*(g*η) = g^(p::ps).length*η := by
        rw [List.length_cons,pow_succ,mul_assoc]
      have hge : g*η ≤ g^(p::ps).length*η := by
        rw [← hprod]
        exact le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (one_le_pow₀ hg)
      have hcap : (M+((growth M-1)*η+1/(2 : ℝ)^bits))*(2 : ℝ)^bits < (2 : ℝ)^w := by
        refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_lt capacity
        change M+((g-1)*η+b) ≤ M+1
        linarith only [hstep,hge,hsmall]
      obtain ⟨a',ha',he⟩ := checkedPivot_stable bits p a r M M η hM (by linarith) hhalf
        hdiag hcur (hold _ _ hrest) hr hcap
      have he' : closeTo bits a' (step p r) (g*η) := fun i j => (he i j).trans hstep
      have hη' : b ≤ g*η := hη.trans (le_mul_of_one_le_left (by linarith) hg)
      obtain ⟨out,ho,hclose⟩ := ih a' (step p r) (g*η) hη' hrest he' (hprod ▸ hsmall)
      refine ⟨out,?_,?_⟩
      · simp only [eliminate,ha']
        exact ho
      · rw [hprod] at hclose
        exact hclose
  exact hs ps a r (ε+b) (by linarith) ht (fun i j => (h i j).trans (by linarith)) small

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CheckedSchurStability
