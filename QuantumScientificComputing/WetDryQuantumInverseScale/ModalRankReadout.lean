module

public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalBitReadout
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!

The final integer division computes the marked value without taking a
square root of the mixed column. All signed multiplications and additions
in the final rank-one update are charged on the same run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalRankReadout

open SegmentGenerator PublicSegmentSchedule FrequencyBlocks
open ModalBitReadout (Output additionBound)
open MeteredBitRuntime (Run)
open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)

def chain {A B : Type} (x : Run (Option A)) (f : A → Run (Option B)) : Run (Option B) :=
  match x.value with
  | none => ⟨none,x.work+1⟩
  | some v => let y := f v; ⟨y.value,x.work+y.work+1⟩

theorem chain_bounded {A B : Type} (x : Run (Option A)) (f : A → Run (Option B))
    (b : ℕ) (h : ∀ v, (f v).work ≤ b) : (chain x f).work ≤ x.work+b+1 := by
  unfold chain
  split
  · dsimp only []
    omega
  · rename_i v hv
    have hv' := h v
    dsimp only []
    omega

def signedPositive (x : SizedSignedRuntime.Word) : Bool :=
  !x.negative && SizedSignedRuntime.nonzero x.magnitude.bits

theorem signedPositive_correct (x : SizedSignedRuntime.Word) :
    signedPositive x = true → 0 < evaluate x := by
  intro h
  obtain ⟨hs,hn⟩ := Bool.and_eq_true_iff.mp h
  have hb : x.negative = false := by
    cases he : x.negative
    · rfl
    · simp [he] at hs
  unfold evaluate
  rw [ite_eq_right (by simp [hb])]
  exact_mod_cast (SizedSignedRuntime.nonzero_correct _).1 hn

def divideSlots {w : ℕ} (a b : Slot w) : Run (Option (Slot w)) :=
  let check := b.code.magnitude.width+4
  if signedPositive b.code then
    let divided := MeteredBitRuntime.Signed.divide a.code b.code
    let out := BoundedSchurWord.pack w divided.value
    ⟨out.value,divided.work+out.work+check⟩
  else ⟨none,check⟩

theorem divideSlots_bounded {w : ℕ} (a b : Slot w) :
    (divideSlots a b).work ≤ additionBound w := by
  have ⟨h₀,h₁⟩ := MeteredBitRuntime.Signed.divide_bounded a.code b.code w a.bounded b.bounded
  have hb := b.bounded
  dsimp only [divideSlots,additionBound]
  split
  · dsimp only []
    rw [BoundedSchurWord.pack_cost]
    nlinarith
  · dsimp only []
    nlinarith

theorem divideSlots_correct {w : ℕ} (a b z : Slot w)
    (h : (divideSlots a b).value = some z) :
    0 < evaluate b.code ∧ evaluate z.code = evaluate a.code/evaluate b.code := by
  dsimp only [divideSlots] at h
  split at h
  · rename_i hb
    have hp := signedPositive_correct b.code hb
    refine ⟨hp,?_⟩
    rw [BoundedSchurWord.pack_correct _ _ _ h, MeteredBitRuntime.Signed.divide_result,
      SizedSignedRuntime.divide_correct _ _ hp]
  · contradiction

def subtract {w : ℕ} (a b : Slot w) : Run (Option (Slot w)) :=
  let neg : Slot w := ⟨SizedSignedRuntime.negate b.code,b.bounded⟩
  let out := addSlots a neg
  ⟨out.value,out.work+1⟩

theorem subtract_bounded {w : ℕ} (a b : Slot w) :
    (subtract a b).work ≤ additionBound w := by
  have h := addSlots_bounded a (⟨SizedSignedRuntime.negate b.code,b.bounded⟩ : Slot w)
  dsimp only [subtract,additionBound]
  nlinarith

theorem subtract_correct {w : ℕ} (a b out : Slot w) (h : (subtract a b).value = some out) :
    evaluate out.code = evaluate a.code-evaluate b.code := by
  rw [addSlots_correct a ⟨SizedSignedRuntime.negate b.code,b.bounded⟩ out h,
    SizedSignedRuntime.negate_correct,sub_eq_add_neg]

/-- The input s encodes n times the fixed-point scale. If the mixed
    integer encodes f times sqrt(beta), the decrement is computed as
    floor(4*s*mixed^2/(beta*(s+4*contactSum))). -/
def finish {w : ℕ} (s β : Slot w) (a : Output w) : Run (Option (Slot w × Slot w)) :=
  chain (ModalBitReadout.multiplySlots a.mixed a.mixed) fun square =>
  chain (addSlots square square) fun twice =>
  chain (addSlots twice twice) fun scaled =>
  chain (ModalBitReadout.multiplySlots s scaled) fun num =>
  chain (addSlots a.contactSum a.contactSum) fun twiceSum =>
  chain (addSlots twiceSum twiceSum) fun scaledSum =>
  chain (addSlots s scaledSum) fun denomShift =>
  chain (ModalBitReadout.multiplySlots β denomShift) fun denom =>
  chain (divideSlots num denom) fun gap =>
  chain (subtract a.drive gap) fun marked =>
  ⟨some (a.drive,marked),1⟩

set_option maxRecDepth 4096 in
theorem finish_bounded {w : ℕ} (s β : Slot w) (a : Output w) :
    (finish s β a).work ≤ 1+10*(additionBound w+1) := by
  have hadd (x y : Slot w) : (addSlots x y).work ≤ additionBound w := by
    have hp := addSlots_bounded x y
    unfold additionBound
    nlinarith
  have hmul (x y : Slot w) : (ModalBitReadout.multiplySlots x y).work ≤ additionBound w :=
    (ModalBitReadout.multiplySlots_bounded x y).trans (by unfold additionBound; omega)
  have hc {A B : Type} (x : Run (Option A)) (f : A → Run (Option B))
      (hx : x.work ≤ additionBound w) (n : ℕ)
      (h : ∀ v, (f v).work ≤ 1+n*(additionBound w+1)) :
      (chain x f).work ≤ 1+(n+1)*(additionBound w+1) :=
    (chain_bounded x f _ h).trans (by rw [Nat.add_mul,one_mul]; omega)
  unfold finish
  refine hc _ _ (hmul _ _) 9 fun _ => ?_
  refine hc _ _ (hadd _ _) 8 fun _ => ?_
  refine hc _ _ (hadd _ _) 7 fun _ => ?_
  refine hc _ _ (hmul _ _) 6 fun _ => ?_
  refine hc _ _ (hadd _ _) 5 fun _ => ?_
  refine hc _ _ (hadd _ _) 4 fun _ => ?_
  refine hc _ _ (hadd _ _) 3 fun _ => ?_
  refine hc _ _ (hmul _ _) 2 fun _ => ?_
  refine hc _ _ (divideSlots_bounded _ _) 1 fun _ => ?_
  refine hc _ _ (subtract_bounded _ _) 0 fun _ => ?_
  simp

theorem chain_some {A B : Type} (x : Run (Option A)) (f : A → Run (Option B)) (out : B)
    (h : (chain x f).value = some out) : ∃ v, x.value = some v ∧ (f v).value = some out := by
  dsimp only [chain] at h
  split at h
  · contradiction
  · exact ⟨_,‹x.value = some _›,h⟩

theorem finish_correct {w : ℕ} (s β : Slot w) (a : Output w) (out : Slot w × Slot w)
    (h : (finish s β a).value = some out) :
    0 < evaluate β.code*(evaluate s.code+4*evaluate a.contactSum.code) ∧
    evaluate out.1.code = evaluate a.drive.code ∧
    evaluate out.2.code = evaluate a.drive.code-
      (4*evaluate s.code*evaluate a.mixed.code^2)/
        (evaluate β.code*(evaluate s.code+4*evaluate a.contactSum.code)) := by
  unfold finish at h
  obtain ⟨square,hsquare,h⟩ := chain_some _ _ _ h
  obtain ⟨twice,htwice,h⟩ := chain_some _ _ _ h
  obtain ⟨scaled,hscaled,h⟩ := chain_some _ _ _ h
  obtain ⟨num,hnum,h⟩ := chain_some _ _ _ h
  obtain ⟨twiceSum,htwiceSum,h⟩ := chain_some _ _ _ h
  obtain ⟨scaledSum,hscaledSum,h⟩ := chain_some _ _ _ h
  obtain ⟨shift,hshift,h⟩ := chain_some _ _ _ h
  obtain ⟨denom,hden,h⟩ := chain_some _ _ _ h
  obtain ⟨gap,hgap,h⟩ := chain_some _ _ _ h
  obtain ⟨marked,hmarked,h⟩ := chain_some _ _ _ h
  have hout : (a.drive,marked) = out := Option.some.inj h
  have hN : evaluate num.code = 4*evaluate s.code*evaluate a.mixed.code^2 := by
    rw [ModalBitReadout.multiplySlots_correct _ _ _ hnum,
      addSlots_correct _ _ _ hscaled,addSlots_correct _ _ _ htwice,
      ModalBitReadout.multiplySlots_correct _ _ _ hsquare]
    ring
  have hD : evaluate denom.code = evaluate β.code*(evaluate s.code+4*evaluate a.contactSum.code) := by
    rw [ModalBitReadout.multiplySlots_correct _ _ _ hden,
      addSlots_correct _ _ _ hshift,addSlots_correct _ _ _ hscaledSum,
      addSlots_correct _ _ _ htwiceSum]
    ring
  rw [← hout]
  obtain ⟨hp,hq⟩ := divideSlots_correct _ _ _ hgap
  rw [hD] at hp
  refine ⟨hp,rfl,?_⟩
  rw [subtract_correct _ _ _ hmarked,hq,hN,hD]

def read (k : ℕ) (input : List (Layout (width k))) (s β : Slot (width k)) :
    Run (Option (Slot (width k) × Slot (width k))) :=
  chain (ModalBitReadout.run k input) (finish s β)

def totalBound (k : ℕ) : ℕ :=
  ModalBitReadout.totalBound k+2+10*(additionBound (width k)+1)

theorem read_bounded (k : ℕ) (input : List (Layout (width k))) (s β : Slot (width k)) :
    (read k input s β).work ≤ totalBound k := by
  unfold read totalBound
  have h := chain_bounded (ModalBitReadout.run k input) (finish s β) _ (finish_bounded s β)
  have hr := ModalBitReadout.run_bounded k input
  omega


private theorem additionBound_le_mode (k : ℕ) :
    additionBound (width k)+2 ≤ modeBound k (width k)+8 := by
  have h : additionBound (width k) ≤ BoundedSchurWord.cellBound (width k) := by
    unfold additionBound BoundedSchurWord.cellBound
    omega
  have hm : BoundedSchurWord.cellBound (width k) ≤ mergeBound (width k) := by
    unfold mergeBound
    omega
  unfold modeBound
  omega

private theorem total_le_batch (k : ℕ) : totalBound k ≤ 8*batchBound k := by
  have h := additionBound_le_mode k
  let p := 2+k*(2*scale k)
  let b := modeBound k (width k)+8
  have h₀ : additionBound (width k)+2 ≤ b := h
  have h₁ := Nat.mul_le_mul_left p h₀
  have h₂ : 2*b ≤ p*b := Nat.mul_le_mul_right b (by dsimp only [p]; omega)
  have h₃ : 8 ≤ b := by dsimp only [b]; omega
  change p*b+1+p*(additionBound (width k)+2)+2+10*(additionBound (width k)+1) ≤
    8*(p*b)
  omega

/-- The threshold is common to every prepared layout and both possible
    query outcomes. The bound includes a paid final rank-one update. -/
theorem eventually_total_work :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ (input : List (Layout (width k)))
      (s β : Slot (width k)),
      4*((read k input s β).work+(GridCircuit.program k (GridEndToEnd.publicRounds (2^k))).length) <
        2^k := by
  obtain ⟨threshold,h⟩ := eventually_batch_scaled 64
  use max threshold 24
  intro k hk input s β
  have hbatch := h k (le_trans (le_max_left _ _) hk)
  have hw := (read_bounded k input s β).trans (total_le_batch k)
  have hg := GridEndToEnd.program_length_lt_eighth k (le_trans (le_max_right _ _) hk)
  omega

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalRankReadout
