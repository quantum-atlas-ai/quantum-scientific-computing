module

public import Qatlib.Concepts.SearchStopping.KnownCount.Section3RotationSubgoal
public import QuantumScientificComputing.ContactReactionConicCertificates.Round3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counted coherent searches over actual contact row violations

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.ContactReactionConicCertificates

private theorem grover_sine_step (θ : ℝ) (j : ℕ) :
    Real.sin (4*((j:ℝ)+1)*θ) - Real.sin (4*(j:ℝ)*θ) =
      2*Real.sin (2*θ) *
        (1-2*(Real.sin ((2*(j:ℝ)+1)*θ))^2) := by
  let a := (2*(j:ℝ)+1)*θ
  rw [show 4*((j:ℝ)+1)*θ = 2*a + 2*θ by dsimp [a]; ring,
    show 4*(j:ℝ)*θ = 2*a - 2*θ by dsimp [a]; ring,
    Real.sin_add, Real.sin_sub,
    show Real.cos (2*a) = 1 - 2*(Real.sin a)^2 by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq a]]
  change _ = 2*Real.sin (2*θ)*(1-2*(Real.sin a)^2)
  ring

/-- Averaging the actual Grover rotations over the uniform integer
iteration schedule has success at least one third. -/
theorem average_grover_sine (θ : ℝ) (m : ℕ) (hm : 0 < m)
    (hscale : 3/2 ≤ (m:ℝ)*Real.sin (2*θ)) :
    1/3 ≤ (∑ j ∈ Finset.range m, (Real.sin ((2*(j:ℝ)+1)*θ))^2)/(m:ℝ) := by
  have hsum (k : ℕ) :
      4*Real.sin (2*θ)*(∑ j ∈ Finset.range k, (Real.sin ((2*(j:ℝ)+1)*θ))^2) =
        2*Real.sin (2*θ)*(k:ℝ)-Real.sin (4*(k:ℝ)*θ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih]
      linarith only [grover_sine_step θ k]
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sin (2*θ) := by
    by_contra! h
    have hp := mul_nonpos_of_nonneg_of_nonpos hmR.le h
    linarith
  apply (le_div_iff₀ hmR).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < 4*Real.sin (2*θ) by positivity)).mp
  calc
    _ = (4/3)*((m:ℝ)*Real.sin (2*θ)) := by ring
    _ ≤ 2*Real.sin (2*θ)*(m:ℝ)-Real.sin (4*(m:ℝ)*θ) := by
      have h := Real.sin_le_one (4*(m:ℝ)*θ)
      rw [show 2*Real.sin (2*θ)*(m:ℝ) = 2*((m:ℝ)*Real.sin (2*θ)) by ring]
      linarith only [h, hscale]
    _ = _ := by rw [← hsum m]

/-- The single-trial rejection probability is the exact Born probability
averaged over independently chosen iteration counts below m. The final
word check accepts the measured index as a violation precisely in A. -/
noncomputable def rowTrialReject {n : ℕ} (A : Finset (Fin n)) (m : ℕ) : ℝ :=
  (∑ j ∈ Finset.range m, MeasureProb (GroverState A j) A)/(m:ℝ)

/-- The same schedule works for every nonempty violation set, including
a single violation and the case when every row is invalid. -/
theorem rowTrialReject_bound (m : ℕ) (hm : 2 ≤ m) (A : Finset (Fin (m^2)))
    (hA : A.Nonempty) : 1/3 ≤ rowTrialReject A m := by
  classical
  have hmR : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmP : 0 < (m:ℝ) := by linarith
  have hn : 0 < Fintype.card (Fin (m^2)) := by simp only [Fintype.card_fin]; positivity
  have hN : 0 < (m:ℝ)^2 := by positivity
  have hk : 0 < A.card := Finset.card_pos.mpr hA
  have hkN : A.card ≤ m^2 := by simpa using A.card_le_univ
  rcases hkN.eq_or_lt with he | hlt
  · have hAall : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using he)
    subst A
    unfold rowTrialReject
    simp only [measureProb_univ (normalized_groverState hn _ _), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    rw [div_self hmP.ne']
    norm_num
  · let f : ℝ := (A.card:ℝ)/(m:ℝ)^2
    let θ := Real.arcsin (Real.sqrt f)
    have hkR : 1 ≤ (A.card:ℝ) := by exact_mod_cast hk
    have hkMax : (A.card:ℝ)+1 ≤ (m:ℝ)^2 := by exact_mod_cast hlt
    have hfP : 0 < f := by dsimp [f]; positivity
    have hfL : f < 1 := (div_lt_one hN).mpr (by linarith)
    have hsfP : 0 < Real.sqrt f := Real.sqrt_pos.mpr hfP
    have hsf2 := Real.sq_sqrt hfP.le
    have hsfL : Real.sqrt f < 1 := by nlinarith [sq_nonneg (Real.sqrt f-1)]
    have hsin : Real.sin θ = Real.sqrt f := Real.sin_arcsin (by linarith) hsfL.le
    have hcosP : 0 < Real.cos θ := by
      apply Real.cos_pos_of_mem_Ioo
      exact ⟨by linarith [Real.arcsin_nonneg.mpr hsfP.le, Real.pi_pos],
        Real.arcsin_lt_pi_div_two.mpr hsfL⟩
    have hc2 : (Real.cos θ)^2 = 1-f := by
      nlinarith only [Real.sin_sq_add_cos_sq θ, hsin ▸ hsf2]
    have hsin2 : Real.sin (2*θ) = 2*Real.sqrt f*Real.cos θ := by rw [Real.sin_two_mul, hsin]
    have htpos : 0 ≤ (m:ℝ)*Real.sin (2*θ) := by rw [hsin2]; positivity
    have hsquare : ((m:ℝ)*Real.sin (2*θ))^2 = 4*(m:ℝ)^2*(f*(1-f)) := by
      rw [hsin2]
      simp only [mul_pow, hsf2, hc2]
      ring
    have hbin : (A.card:ℝ)*((m:ℝ)^2 - (A.card:ℝ)) ≥ (m:ℝ)^2-1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hkR)
        (show 0 ≤ (m:ℝ)^2-(A.card:ℝ)-1 by linarith)]
    have hid : 4*(m:ℝ)^2*(f*(1-f)) =
        4*((A.card:ℝ)*((m:ℝ)^2-(A.card:ℝ)))/(m:ℝ)^2 := by
      dsimp [f]
      field_simp [hmP.ne']
    have hab : (3/2:ℝ)^2 ≤ ((m:ℝ)*Real.sin (2*θ))^2 := by
      rw [hsquare, hid]
      exact (le_div_iff₀ hN).mpr (by nlinarith [sq_nonneg ((m:ℝ)-2)])
    have hscale : 3/2 ≤ (m:ℝ)*Real.sin (2*θ) := by nlinarith [sq_nonneg ((m:ℝ)*Real.sin (2*θ)-3/2)]
    have hsinSq : (Real.sin θ)^2 = (A.card:ℝ)/(Fintype.card (Fin (m^2)):ℝ) := by
      rw [hsin, hsf2, Fintype.card_fin, Nat.cast_pow]
    unfold rowTrialReject
    simp only [measureProb_groverState hn A θ hsinSq (hsin.symm ▸ hsfP.ne') hcosP.ne']
    exact average_grover_sine θ m (by omega) hscale

/-- The probability of a rejection in three independent trials. The
postmeasurement check excludes false rejection on an empty mark set. -/
noncomputable def rowSearchReject {n : ℕ} (A : Finset (Fin n)) (m : ℕ) : ℝ :=
  1 - (1 - rowTrialReject A m)^3

/-- No false rejection when all rows pass; at least two-thirds rejection
when any row fails, regardless of the number of failing rows. -/
theorem rowSearchReject_guarantee (m : ℕ) (hm : 2 ≤ m) (A : Finset (Fin (m^2))) :
    (A = ∅ → rowSearchReject A m = 0) ∧
      (A.Nonempty → 2/3 ≤ rowSearchReject A m) := by
  constructor
  · rintro rfl
    simp [rowSearchReject, rowTrialReject, MeasureProb]
  · intro h
    have hP := rowTrialReject_bound m hm A h
    have hcube (x : ℝ) (hx : x ≤ 2/3) : x^3 ≤ (2/3:ℝ)^3 := by
      by_cases h0 : 0 ≤ x
      · exact pow_le_pow_left₀ h0 hx 3
      · have hh : x^3 ≤ 0 := by
          rw [pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (le_of_not_ge h0)
        exact hh.trans (by norm_num)
    unfold rowSearchReject
    nlinarith only [hcube (1-rowTrialReject A m) (by linarith)]

/-- A weighted interval of row-major cells. The endpoints are bounded
by the grid size; an interval spanning rows is at most three rectangles. -/
structure PressureStrip (n : ℕ) where
  start : Fin (n+1)
  stop : Fin (n+1)
  weight : ℚ

/-- Membership is two integer comparisons, independent of the strip length. -/
def onStrip {n : ℕ} (strip : PressureStrip n) (i : Fin n) : Bool :=
  decide (strip.start.val ≤ i.val ∧ i.val < strip.stop.val)

/-- The pressure represented by the strip at the queried coordinate. -/
def stripPressure {n : ℕ} (strip : PressureStrip n) (i : Fin n) : ℚ :=
  if onStrip strip i then strip.weight else 0

/-- The represented pressure permits overlapping strips and sums weights. -/
def stripsPressure {n : ℕ} (strips : List (PressureStrip n)) (i : Fin n) : ℚ :=
  match strips with
  | [] => 0
  | strip :: rest => stripPressure strip i + stripsPressure rest i

/-- The compressed total force is computed by one length-weight product
per strip, irrespective of the number of covered cells. -/
def stripsMass {n : ℕ} (strips : List (PressureStrip n)) : ℚ :=
  match strips with
  | [] => 0
  | strip :: rest => ((strip.stop.val-strip.start.val : ℕ):ℚ)*strip.weight + stripsMass rest

/-- A finite coordinate interval contains exactly the public length. -/
theorem strip_cell_count {n : ℕ} (strip : PressureStrip n) :
    (Finset.univ.filter fun i : Fin n ↦ onStrip strip i = true).card =
      strip.stop.val-strip.start.val := by
  classical
  let F := Finset.univ.filter fun i : Fin n ↦ onStrip strip i = true
  have h : F.map Fin.valEmbedding = Finset.Ico strip.start.val strip.stop.val := by
    ext k
    simp only [F, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, onStrip,
      decide_eq_true_eq, Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hk
      have hn : k < n := by have h₀ := strip.stop.isLt; omega
      exact ⟨⟨k, hn⟩, hk, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ico]

/-- The short mass computation equals the full integrated force. -/
theorem stripsMass_eq {n : ℕ} (strips : List (PressureStrip n)) :
    (stripsMass strips : ℝ) = ∑ i, (stripsPressure strips i : ℝ) := by
  induction strips with
  | nil => simp [stripsMass, stripsPressure]
  | cons head tail ih =>
    simp only [stripsMass, stripsPressure, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, ih,
      Finset.sum_add_distrib]
    congr 1
    have h (i : Fin n) : (stripPressure head i : ℝ) =
        if onStrip head i then (head.weight : ℝ) else 0 := by
      unfold stripPressure
      split <;> simp
    simp only [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, strip_cell_count]

/-- The two rational public entries enclose the total interaction of a
unit-per-cell strip with the queried physical row. -/
def StripLookup (n : ℕ) := Fin n → PressureStrip n → ℚ × ℚ

/-- Actual public stiffness contribution from a unit weight on a strip. -/
def unitStripAction {n : ℕ} (S : Fin n → Fin n → ℝ) (i : Fin n) (strip : PressureStrip n) : ℝ :=
  ∑ j, if onStrip strip j then S i j else 0

/-- Column aggregation is a physical enclosure contract at the lookup
boundary, independent of the private gap words. -/
def EnclosesStrips {n : ℕ} (S : Fin n → Fin n → ℝ) (entry : StripLookup n) : Prop :=
  ∀ i s, ((entry i s).1:ℝ) ≤ unitStripAction S i s ∧ unitStripAction S i s ≤ ((entry i s).2:ℝ)

/-- One interaction lookup and two accumulation products per strip. The
third accumulator is the pressure of the queried row itself. -/
def sumStripRow {n : ℕ} (entry : StripLookup n) (i : Fin n) :
    List (PressureStrip n) → ℚ × ℚ × ℚ
  | [] => (0, 0, 0)
  | strip :: rest =>
    let bounds := entry i strip
    let tail := sumStripRow entry i rest
    (strip.weight*bounds.1 + tail.1, strip.weight*bounds.2 + tail.2.1,
      stripPressure strip i + tail.2.2)

/-- The counted public row traversal brackets the action of the very same
pressure vector that the verifier tests. -/
theorem sumStripRow_encloses {n : ℕ} (S : Fin n → Fin n → ℝ) (entry : StripLookup n)
    (hE : EnclosesStrips S entry) (i : Fin n) (strips : List (PressureStrip n))
    (hp : ∀ s ∈ strips, 0 ≤ s.weight) :
    let row := sumStripRow entry i strips
    let exactRow := ∑ j, S i j * (stripsPressure strips j : ℝ)
    (row.1:ℝ) ≤ exactRow ∧ exactRow ≤ (row.2.1:ℝ) ∧ row.2.2 = stripsPressure strips i := by
  induction strips with
  | nil => simp [sumStripRow, stripsPressure]
  | cons strip rest ih =>
    have hs : 0 ≤ (strip.weight:ℝ) := by exact_mod_cast hp strip List.mem_cons_self
    obtain ⟨hlo, hhi, hpr⟩ := ih (fun s hs ↦ hp s (List.mem_cons_of_mem _ hs))
    have htile : (∑ j, S i j * (stripPressure strip j:ℝ)) = (strip.weight:ℝ)*unitStripAction S i strip := by
      rw [unitStripAction, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold stripPressure
      split <;> simp [mul_comm]
    simp only [sumStripRow, stripsPressure, Rat.cast_add, Rat.cast_mul, mul_add,
      Finset.sum_add_distrib, htile, hpr]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left (hE i strip).1 hs) hlo,
      add_le_add (mul_le_mul_of_nonneg_left (hE i strip).2 hs) hhi, trivial⟩

/-- Nonnegative strips produce a feasible primal pressure. -/
theorem stripsPressure_nonneg {n : ℕ} (strips : List (PressureStrip n))
    (hp : ∀ s ∈ strips, 0 ≤ s.weight) (i : Fin n) :
    0 ≤ stripsPressure strips i := by
  induction strips with
  | nil => simp [stripsPressure]
  | cons strip rest ih =>
    simp only [stripsPressure]
    refine add_nonneg ?_ (ih fun s hs ↦ hp s (List.mem_cons_of_mem _ hs))
    unfold stripPressure
    split
    · exact hp strip List.mem_cons_self
    · exact le_rfl

/-- Decode the signed finite gap word on the public denominator grid. -/
def wordGap {b : ℕ} (D : ℕ) (word : BitVec b) : ℚ := (word.toInt:ℚ)/(D:ℚ)

/-- The component visited by the coherent phase and the final word check. -/
def stripRowBad {n b : ℕ} (entry : StripLookup n) (strips : List (PressureStrip n))
    (D : ℕ) (δ u : ℚ) (i : Fin n) (word : BitVec b) : Bool :=
  let row := sumStripRow entry i strips
  let gap := wordGap D word
  ! (decide (-δ ≤ gap+row.1) &&
    (decide (row.2.2 ≤ 0) || decide (gap+row.2.1 ≤ u)))

/-- The mark set appears only in the proof of quantum semantics.
Runtime queries call the row predicate on the address in the register. -/
noncomputable def stripBadSet {n b : ℕ} (entry : StripLookup n) (strips : List (PressureStrip n))
    (D : ℕ) (δ u : ℚ) (words : Fin n → BitVec b) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ stripRowBad entry strips D δ u i (words i) = true

/-- Passing a checked address certifies the scalar lower slack and the
upper slack whenever its pressure is positive. -/
theorem stripRow_sound {n b : ℕ} (S : Fin n → Fin n → ℝ) (entry : StripLookup n)
    (strips : List (PressureStrip n)) (hp : ∀ s ∈ strips, 0 ≤ s.weight)
    (hE : EnclosesStrips S entry) (D : ℕ) (δ u : ℚ) (words : Fin n → BitVec b) (i : Fin n)
    (hgood : stripRowBad entry strips D δ u i (words i) = false) :
    let p := fun j ↦ (stripsPressure strips j : ℝ)
    let g := fun j ↦ (wordGap D (words j) : ℝ);
    (-(δ:ℝ)) ≤ matrixSlack S g p i ∧ (0 < p i → matrixSlack S g p i ≤ (u:ℝ)) := by
  obtain ⟨hl, hu, hf⟩ := sumStripRow_encloses S entry hE i strips hp
  simp only [stripRowBad, Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    hf] at hgood
  let row := sumStripRow entry i strips
  let gap := wordGap D (words i)
  have hL : -(δ:ℝ) ≤ (gap:ℝ)+(row.1:ℝ) := by exact_mod_cast hgood.1
  constructor
  · exact hL.trans (add_le_add_right hl _)
  · intro hs
    have hs' : 0 < stripsPressure strips i := by
      change 0 < (stripsPressure strips i : ℝ) at hs
      exact_mod_cast hs
    have hU : (gap:ℝ)+(row.2.1:ℝ) ≤ (u:ℝ) := by
      exact_mod_cast hgood.2.resolve_left (not_le.mpr hs')
    exact (add_le_add_right hu _).trans hU


/-- Elementary instructions of a coherent row attempt. A lookup supplies
both outward public endpoints and is charged as its own public operation. -/
inductive RowInstruction where
  | gapRead
  | stripLookup
  | accumulate
  | compareRow
  | signPhase
  | diffuse
  | uniform
  | measureAddress
  deriving DecidableEq

/-- Row computation visits just the supplied short list. The plain
register program loads one private gap word, then compares its slack. -/
def rowProgram (k : ℕ) : List RowInstruction :=
  .gapRead :: (List.replicate k [RowInstruction.stripLookup, .accumulate]).flatten ++ [.compareRow]

/-- Lower one Grover phase to compute, phase, and uncompute, followed by
the public uniform reflection. The inverse visits the identical entries. -/
def rowIteration (k : ℕ) : List RowInstruction :=
  rowProgram k ++ [.signPhase] ++ (rowProgram k).reverse ++ [.diffuse]

/-- A chosen bounded iteration count is followed by measurement and a
fresh row computation. No scan is used to decide whether to reject. -/
def rowTrialProgram (k j : ℕ) : List RowInstruction :=
  .uniform :: (List.replicate j (rowIteration k)).flatten ++ [.measureAddress] ++ rowProgram k

/-- Count an opcode in the actual instruction program. -/
def countRowOpcode (op : RowInstruction) (ops : List RowInstruction) : ℕ :=
  (ops.filter fun i ↦ decide (i = op)).length

private theorem countRowOpcode_append (op : RowInstruction) (xs ys : List RowInstruction) :
    countRowOpcode op (xs++ys) = countRowOpcode op xs + countRowOpcode op ys := by
  simp [countRowOpcode]

private theorem countRowOpcode_repeat (op : RowInstruction) (block : List RowInstruction) (n : ℕ) :
    countRowOpcode op (List.replicate n block).flatten = n * countRowOpcode op block := by
  induction n with
  | zero => simp [countRowOpcode]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, countRowOpcode_append, ih, Nat.succ_mul]
    omega

private theorem countRowOpcode_reverse (op : RowInstruction) (xs : List RowInstruction) :
    countRowOpcode op xs.reverse = countRowOpcode op xs := by
  simp [countRowOpcode, List.filter_reverse]

/-- Each iteration pays two raw gap queries, and the final check pays one.
Every measured or coherent visit charges a public lookup per strip. -/
theorem rowTrialProgram_cost (k j : ℕ) :
    countRowOpcode .gapRead (rowTrialProgram k j) = 2*j+1 ∧
      countRowOpcode .stripLookup (rowTrialProgram k j) = (2*j+1)*k := by
  have hg : countRowOpcode .gapRead (rowProgram k) = 1 := by
    rw [show rowProgram k = [.gapRead] ++
      (List.replicate k [.stripLookup, .accumulate]).flatten ++ [.compareRow] by
        simp [rowProgram]]
    simp only [countRowOpcode_append, countRowOpcode_repeat]
    simp [countRowOpcode]
  have ht : countRowOpcode .stripLookup (rowProgram k) = k := by
    rw [show rowProgram k = [.gapRead] ++
      (List.replicate k [.stripLookup, .accumulate]).flatten ++ [.compareRow] by
        simp [rowProgram]]
    simp only [countRowOpcode_append, countRowOpcode_repeat]
    simp [countRowOpcode]
  rw [show rowTrialProgram k j = [.uniform] ++
      (List.replicate j (rowIteration k)).flatten ++ [.measureAddress] ++ rowProgram k by
    simp [rowTrialProgram]]
  simp only [countRowOpcode_append, countRowOpcode_repeat, rowIteration, countRowOpcode_reverse, hg, ht]
  simp [countRowOpcode]
  constructor <;> ring

/-- The emitted program counts the whole public row arithmetic and
reflection schedule as well as the private reads. -/
theorem rowTrialProgram_length (k j : ℕ) :
    (rowTrialProgram k j).length = 2*k+4+j*(4*k+6) := by
  have hrow : (rowProgram k).length = 2*k+2 := by
    simp [rowProgram, Nat.mul_comm]
  have hit : (rowIteration k).length = 4*k+6 := by
    simp [rowIteration, hrow]
    omega
  simp [rowTrialProgram, hrow, hit]
  ring

open Qatlib.Foundations.QueryWordCore.Circuit

/-- Lower the phase and diffusion operations in a source Grover program.
This translation is used only on the Grover circuit below. -/
def lowerRowGrover {I : Type*} (k : ℕ) : Circuit I → List RowInstruction
  | [] => []
  | .query :: rest => rowProgram k ++ [.signPhase] ++ (rowProgram k).reverse ++ lowerRowGrover k rest
  | .gate _ :: rest => .diffuse :: lowerRowGrover k rest

/-- The executable row schedule lowers exactly the same Grover circuit
whose output is used in the rejection probability. -/
theorem rowTrialProgram_compiles (n k j : ℕ) :
    rowTrialProgram k j =
      [.uniform] ++ lowerRowGrover k (GroverCircuit (Fin n) j) ++ [.measureAddress] ++ rowProgram k := by
  have h (q : ℕ) : (List.replicate q (rowIteration k)).flatten =
      lowerRowGrover k (GroverCircuit (Fin n) q) := by
    induction q with
    | zero => rfl
    | succ q ih =>
      change _ = lowerRowGrover k (GroverStep (Fin n) ++ GroverCircuit (Fin n) q)
      rw [GroverStep, List.replicate_succ, List.flatten_cons, ih]
      simp [lowerRowGrover, rowIteration, List.append_assoc]
  rw [rowTrialProgram, h]
  rfl

/-- The exact XOR/decision/uncompute action on each basis address. The
Boolean accumulator is uncomputed together with the loaded word. -/
theorem row_phase_basis {n b : ℕ} (entry : StripLookup n) (strips : List (PressureStrip n))
    (D : ℕ) (δ u : ℚ) (words : Fin n → BitVec b) (i : Fin n) :
    let scratch := (0 : BitVec b) ^^^ words i
    let flag := stripRowBad entry strips D δ u i scratch
    (scratch ^^^ words i = 0) ∧ (xor flag flag = false) ∧
      (if flag then (-1:ℂ) else 1) = (if i ∈ stripBadSet entry strips D δ u words then -1 else 1) := by
  simp [stripBadSet]

/-- Three realized iteration counts execute three explicit bounded
schedules. Their worst-case reads are at most three times the longest trial. -/
theorem rowBatch_reads (m : ℕ) (hm : 0 < m) (k : ℕ) (counts : Fin 3 → Fin m) :
    (∑ i, countRowOpcode .gapRead (rowTrialProgram k (counts i).val)) ≤ 3*(2*m-1) := by
  calc
    _ ≤ ∑ _i : Fin 3, (2*m-1) := Finset.sum_le_sum fun i _ ↦ by
      rw [(rowTrialProgram_cost k (counts i).val).1]
      have h := (counts i).isLt
      omega
    _ = _ := by simp

/-- The arithmetic precheck is independent of the unknown active set.
It checks the submitted radius and desired width by exact rational comparisons. -/
def stripBudgetOK {n : ℕ} (strips : List (PressureStrip n))
    (cap δ u rad width : ℚ) : Bool :=
  let r := stripsMass strips
  strips.all (fun s ↦ decide (0 ≤ s.weight)) &&
    decide (0 ≤ cap ∧ 0 ≤ δ ∧ 0 ≤ u ∧ 0 ≤ rad ∧ 2*rad ≤ width ∧
      cap*(u*r) + cap*δ*r + (cap*δ/2)^2 ≤ rad^2)

/-- Return rational force and objective endpoints. This formula uses the
short mass and a public entrywise stiffness bound; it reads no other gaps. -/
def stripReport {n : ℕ} (strips : List (PressureStrip n))
    (cap δ u rad entryMax : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let r := stripsMass strips
  let center := r + cap*δ/2
  let top := center + rad
  ((center-rad, top), (-δ*r - entryMax*r^2/2 - u*r - δ*top, u*r))

/-- A checked strip witness yields a numerical interval for the total
reaction and a numerical enclosure of the optimal objective. -/
theorem stripReport_sound {n b : ℕ} (S : Fin n → Fin n → ℝ) (entry : StripLookup n)
    (strips : List (PressureStrip n)) (D : ℕ) (words : Fin n → BitVec b) (opt : Fin n → ℝ)
    (cap δ u rad width entryMax : ℚ)
    (hE : EnclosesStrips S entry) (hsym : ∀ i j, S i j = S j i)
    (hPSD : ∀ z, 0 ≤ matrixPairing S z z)
    (hC : ∀ z, (∑ i, z i)^2 ≤ (cap:ℝ)*matrixPairing S z z)
    (hB : ∀ i j, S i j ≤ (entryMax:ℝ))
    (ho : ∀ i, 0 ≤ opt i)
    (hg : ∀ i, 0 ≤ matrixSlack S (fun j ↦ (wordGap D (words j):ℝ)) opt i)
    (hc : ∀ i, opt i * matrixSlack S (fun j ↦ (wordGap D (words j):ℝ)) opt i = 0)
    (hbudget : stripBudgetOK strips cap δ u rad width = true)
    (hpass : stripBadSet entry strips D δ u words = ∅) :
    let o := stripReport strips cap δ u rad entryMax
    (o.1.1:ℝ) ≤ (∑ i, opt i) ∧ (∑ i, opt i) ≤ (o.1.2:ℝ) ∧
      o.1.2 - o.1.1 ≤ width ∧
      (o.2.1:ℝ) ≤ matrixObjective S (fun j ↦ (wordGap D (words j):ℝ)) opt ∧
      matrixObjective S (fun j ↦ (wordGap D (words j):ℝ)) opt ≤ (o.2.2:ℝ) := by
  classical
  simp only [stripBudgetOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbudget
  obtain ⟨hpW, hcap, hδ, hu, hrad, hwidth, hdisc⟩ := hbudget
  let p := fun j ↦ (stripsPressure strips j : ℝ)
  let g := fun j ↦ (wordGap D (words j):ℝ)
  let r := (stripsMass strips : ℝ)
  let R := ∑ i, opt i
  have hp (i : Fin n) : 0 ≤ p i := by
    dsimp [p]
    exact_mod_cast stripsPressure_nonneg strips hpW i
  have hr : r = ∑ i, p i := stripsMass_eq strips
  have hr0 : 0 ≤ r := by rw [hr]; exact Finset.sum_nonneg fun i _ ↦ hp i
  have hδR : 0 ≤ (δ:ℝ) := by exact_mod_cast hδ
  have huR : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have hCapR : 0 ≤ (cap:ℝ) := by exact_mod_cast hcap
  have hrows (i : Fin n) : -(δ:ℝ) ≤ matrixSlack S g p i ∧
      (0 < p i → matrixSlack S g p i ≤ (u:ℝ)) := by
    have hi : stripRowBad entry strips D δ u i (words i) = false := by
      cases h : stripRowBad entry strips D δ u i (words i) with
      | false => rfl
      | true =>
        have hm : i ∈ stripBadSet entry strips D δ u words :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp [hpass] at hm
    exact stripRow_sound S entry strips hpW hE D δ u words i hi
  let w := matrixSlack S g p
  have hs := contactObjective_from_support_slack p w δ u 0 hp
    (fun i ↦ (hrows i).1) (fun i ↦ (hrows i).2)
  have hl : -(δ:ℝ)*r ≤ ∑ i, p i*w i := by simpa [hr] using hs.1
  have hh : (∑ i, p i*w i) ≤ (u:ℝ)*r := by simpa [hr] using hs.2
  let z := fun i ↦ p i-opt i
  have hdiff (i : Fin n) : w i - matrixSlack S g opt i = ∑ j, S i j * z j := by
    simp [w, matrixSlack, z, mul_sub, Finset.sum_sub_distrib]
  have henergy := contactEnergy_le p opt w (matrixSlack S g opt) δ ((u:ℝ)*r)
    hp ho (fun i ↦ (hrows i).1) hg hc hh
  simp only [hdiff] at henergy
  have he : matrixPairing S z z ≤ (u:ℝ)*r+(δ:ℝ)*R := henergy
  have hf : (R-r)^2 ≤ (cap:ℝ)*((u:ℝ)*r+(δ:ℝ)*R) := by
    have hz : (∑ i, z i) = r-R := by simp [z, Finset.sum_sub_distrib, hr, R]
    have he' := (hC z).trans (mul_le_mul_of_nonneg_left he hCapR)
    rw [hz] at he'
    linarith only [he', show (r-R)^2 = (R-r)^2 by ring]
  have hforce := (reaction_interval R r cap δ ((u:ℝ)*r) hCapR hδR
    (mul_nonneg huR hr0) hr0).mp hf
  have hroot : Real.sqrt ((cap:ℝ)*((u:ℝ)*r) + (cap:ℝ)*(δ:ℝ)*r + ((cap:ℝ)*(δ:ℝ)/2)^2) ≤ (rad:ℝ) := by
    have hn : 0 ≤ (rad:ℝ) := by exact_mod_cast hrad
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hn, by dsimp [r]; exact_mod_cast hdisc⟩
  have hlohi := abs_le.mp (hforce.trans hroot)
  let top := r+(cap:ℝ)*(δ:ℝ)/2+(rad:ℝ)
  have hRtop : R ≤ top := by dsimp [top]; linarith only [hlohi.2]
  have hPR : matrixObjective S g p =
      (∑ i, p i*w i) - matrixPairing S p p / 2 := by
    have hEq : (∑ i, p i*w i) = (∑ i, p i*g i) + matrixPairing S p p := by
      simp [w, matrixSlack, mul_add, Finset.sum_add_distrib, matrixPairing]
    rw [hEq]
    unfold matrixObjective
    ring
  have hEmax : matrixPairing S p p ≤ (entryMax:ℝ)*r^2 := by
    unfold matrixPairing
    calc
      _ ≤ ∑ i, p i * ∑ j, (entryMax:ℝ)*p j :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB i j) (hp j)) (hp i)
      _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, ← hr]; ring
  have hqLo : matrixObjective S g p - (u:ℝ)*r - (δ:ℝ)*R ≤ matrixObjective S g opt := by
    have hsum : -(δ:ℝ)*R ≤ ∑ i, opt i*w i := by
      change -(δ:ℝ)*(∑ i, opt i) ≤ _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm (opt i)]
      exact mul_le_mul_of_nonneg_right (hrows i).1 (ho i)
    have hExpand := matrixObjective_expansion S hsym g p opt
    change matrixObjective S g opt = matrixObjective S g p + (∑ i, (opt i-p i)*w i) + _ at hExpand
    simp only [sub_mul, Finset.sum_sub_distrib] at hExpand
    nlinarith [hPSD (fun i ↦ opt i-p i)]
  have hqHi : matrixObjective S g opt ≤ matrixObjective S g p := by
    have hExpand := matrixObjective_expansion S hsym g opt p
    have hN : 0 ≤ ∑ i, (p i-opt i)*matrixSlack S g opt i := by
      apply Finset.sum_nonneg
      intro i _
      rw [sub_mul, hc i, sub_zero]
      exact mul_nonneg (hp i) (hg i)
    linarith [hPSD (fun i ↦ p i-opt i)]
  simp only [stripReport, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_neg,
    Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨by linarith only [hlohi.1], hRtop, ?_, ?_, ?_⟩
  · linarith only [hwidth]
  · change -(δ:ℝ)*r - (entryMax:ℝ)*r^2/2 - (u:ℝ)*r - (δ:ℝ)*top ≤ matrixObjective S g opt
    have he' := mul_le_mul_of_nonneg_left hRtop hδR
    linarith only [hPR, hl, hEmax, hqLo, he']
  · linarith only [hPR, hh, hPSD p, hqHi]

/-- Finish the very same three measured trials. The final words here are
the paid postmeasurement reads of the three trial schedules. -/
def measuredStripReport {n b : ℕ} (entry : StripLookup n) (strips : List (PressureStrip n))
    (D : ℕ) (words : Fin n → BitVec b) (measured : Fin 3 → Fin n)
    (cap δ u rad width entryMax : ℚ) : Option ((ℚ × ℚ) × (ℚ × ℚ)) :=
  if stripBudgetOK strips cap δ u rad width &&
    (List.finRange 3).all (fun j ↦ !(stripRowBad entry strips D δ u (measured j) (words (measured j))))
  then some (stripReport strips cap δ u rad entryMax) else none

/-- On the same measured indices, the returned report is exactly the
event that no measured and re-read address belongs to the Born mark set. -/
theorem measuredStripReport_accepts {n b : ℕ} (entry : StripLookup n) (strips : List (PressureStrip n))
    (D : ℕ) (words : Fin n → BitVec b) (measured : Fin 3 → Fin n)
    (cap δ u rad width entryMax : ℚ) (h : stripBudgetOK strips cap δ u rad width = true) :
    measuredStripReport entry strips D words measured cap δ u rad width entryMax =
        some (stripReport strips cap δ u rad entryMax) ↔
      ∀ j, measured j ∉ stripBadSet entry strips D δ u words := by
  unfold measuredStripReport
  rw [h, Bool.true_and]
  split_ifs with ho
  · simp only [true_iff]
    intro j
    have hj := (List.all_eq_true.mp ho) j (by simp)
    simpa [stripBadSet] using hj
  · simp only [false_iff]
    intro hh
    apply ho
    apply List.all_eq_true.mpr
    intro j _
    simpa [stripBadSet] using hh j

end QuantumScientificComputing.ContactReactionConicCertificates
