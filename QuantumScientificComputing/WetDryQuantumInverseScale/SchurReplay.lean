module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!

Replay the full affine row equations on a physical solution. The remaining
record evaluates the same physical functional after every segment pivot.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace

open scoped BigOperators

noncomputable section

/-- Evaluate an augmented row, including its load column. The `active` set
    includes only variables still to be eliminated. Load and measurement
    coordinates can stay in the full live record. -/
def affineRow {I : Type*} (record : Entries I) (active : Finset I)
    (solution : I → ℝ) (i j : I) : ℝ :=
  record i j + ∑ a ∈ active, record i a * solution a

/-- A recorded pivot preserves the functional on the full solution. This
    identity covers both the remaining equations and the retained Gram rows. -/
theorem affineRow_step {I : Type*} [DecidableEq I] (record : Entries I)
    (active : Finset I) (solution : I → ℝ) (p i j : I)
    (hp : p ∈ active) (pivot : record p p ≠ 0)
    (equation : affineRow record active solution p j = 0) :
    affineRow (step p record) (active.erase p) solution i j =
      affineRow record active solution i j := by
  have splitSum (r : I) :
      (∑ a ∈ active.erase p, record r a * solution a) + record r p * solution p =
        ∑ a ∈ active, record r a * solution a :=
    Finset.sum_erase_add _ _ hp
  unfold affineRow at *
  rw [← splitSum i]
  rw [← splitSum p] at equation
  have eqPivot : record p j + ∑ a ∈ active.erase p, record p a * solution a =
      -(record p p * solution p) := by linarith
  simp only [step, RoundedSearch.schurEntry]
  simp only [sub_mul, Finset.sum_sub_distrib]
  have pull (a : I) :
      record i p * record p a / record p p * solution a =
        (record i p / record p p) * (record p a * solution a) := by ring
  simp only [pull, ← Finset.mul_sum]
  calc
    _ = record i j + (∑ a ∈ active.erase p, record i a * solution a) -
        record i p / record p p *
          (record p j + ∑ a ∈ active.erase p, record p a * solution a) := by ring
    _ = _ := by rw [eqPivot]; field_simp; ring

/-- All rows, including the augmented load matrix, have an exact replay
    invariant. Only the initial equations and validity of the executed pivots
    are required. -/
theorem affineRow_trace {I : Type*} [DecidableEq I] (pivot : ℕ → I)
    (initial : Entries I) (interior : Finset I) (solution : I → ℝ) (j depth : ℕ)
    (load : I) (hj : j ≤ depth)
    (hp : ∀ t < depth, pivot t ∈ live pivot interior t ∧
      exactTrace pivot initial t (pivot t) (pivot t) ≠ 0)
    (hsolve : ∀ i ∈ interior, affineRow initial interior solution i load = 0) :
    ∀ i, affineRow (exactTrace pivot initial j) (live pivot interior j) solution i load =
      affineRow initial interior solution i load := by
  have subset (t : ℕ) : live pivot interior t ⊆ interior := by
    induction t with
    | zero => exact Finset.Subset.rfl
    | succ t ih => exact (Finset.erase_subset _ _).trans ih
  induction j with
  | zero => intro i; rfl
  | succ t ih =>
    intro i
    have ht : t < depth := by omega
    obtain ⟨hmem,hne⟩ := hp t ht
    have hi := ih (by omega)
    rw [exactTrace, live, affineRow_step _ _ _ _ _ _ hmem hne, hi]
    rw [hi]
    exact hsolve _ (subset t hmem)

/-- When the last interior variable has been removed, each surviving cell is
    the value of its original functional on the physical solution. -/
theorem exact_record_output {I : Type*} [DecidableEq I] (pivot : ℕ → I)
    (initial : Entries I) (interior : Finset I) (solution : I → ℝ) (depth : ℕ)
    (i j : I)
    (hp : ∀ t < depth, pivot t ∈ live pivot interior t ∧
      exactTrace pivot initial t (pivot t) (pivot t) ≠ 0)
    (hsolve : ∀ i ∈ interior, affineRow initial interior solution i j = 0)
    (complete : live pivot interior depth = ∅) :
    exactTrace pivot initial depth i j = affineRow initial interior solution i j := by
  have h := affineRow_trace pivot initial interior solution depth depth j le_rfl hp hsolve i
  simpa only [complete, affineRow, Finset.sum_empty, add_zero] using h

/-- The executable integer numerator of a dyadic record cell. -/
def integerStep {I : Type*} (p : I) (record : I → I → ℤ) (i j : I) : ℤ :=
  (record i j * record p p - record i p * record p j) / record p p

/-- Executing the same pivots over signed integer payloads. -/
def integerTrace {I : Type*} (pivot : ℕ → I) (initial : I → I → ℤ) :
    ℕ → I → I → ℤ
  | 0 => initial
  | t+1 => integerStep (pivot t) (integerTrace pivot initial t)

/-- A finite integer representation of the recorded dyadic result. -/
def fromInteger {I : Type*} (bits : ℕ) (record : I → I → ℤ) : Entries I :=
  fun i j => (record i j : ℝ) / (2 : ℝ)^bits

/-- Two signed multiplications, one subtraction and Euclidean division
    implement exactly the floor in a fixed-point Schur update. -/
theorem integerStep_sound {I : Type*} (bits : ℕ) (p : I) (record : I → I → ℤ)
    (positive : 0 < record p p) :
    fromInteger bits (integerStep p record) = fixedStep bits p (fromInteger bits record) := by
  funext i j
  have hs : (2 : ℝ)^bits ≠ 0 := by positivity
  have hp : (record p p : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  simp only [fromInteger, integerStep, fixedStep, RoundedSearch.truncate, step,
    RoundedSearch.schurEntry]
  congr 1
  have hz :
      ((record i j : ℝ) / (2 : ℝ)^bits -
        ((record i p : ℝ) / (2 : ℝ)^bits) * ((record p j : ℝ) / (2 : ℝ)^bits) /
          ((record p p : ℝ) / (2 : ℝ)^bits)) * (2 : ℝ)^bits =
        ((record i j : ℝ) * (record p p : ℝ) - (record i p : ℝ) * (record p j : ℝ)) /
          (record p p : ℝ) := by field_simp
  rw [hz, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub,
    Int.floor_div_cast_of_nonneg positive.le, Int.floor_intCast]

/-- The real error theorem therefore applies to the evaluated integer tape,
    including an exact signed floor on negative intermediate numerator values. -/
theorem integerTrace_sound {I : Type*} (bits depth : ℕ) (pivot : ℕ → I)
    (initial : Entries I) (encoded : I → I → ℤ)
    (hinput : fromInteger bits encoded = fixedTrace bits pivot initial 0)
    (positive : ∀ t < depth, 0 < fixedTrace bits pivot initial t (pivot t) (pivot t)) :
    fromInteger bits (integerTrace pivot encoded depth) = fixedTrace bits pivot initial depth := by
  induction depth with
  | zero => exact hinput
  | succ t ih =>
    have hs := ih (fun s hs => positive s (by omega))
    have hp := positive t (by omega)
    rw [← hs] at hp
    change 0 < (integerTrace pivot encoded t (pivot t) (pivot t) : ℝ) / (2 : ℝ)^bits at hp
    have hint : 0 < integerTrace pivot encoded t (pivot t) (pivot t) := by
      exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).1 hp
    rw [integerTrace, integerStep_sound _ _ _ hint, hs, fixedTrace]

/-- A valid exact trace and a half-unit error already guarantee positivity
    of every pivot on the actual fixed-point replay. -/
theorem fixedTrace_pivot_pos {I : Type*} [DecidableEq I]
    (bits depth : ℕ) (pivot : ℕ → I) (domain : Finset I) (initial : Entries I) (M : ℝ)
    (hM : 1 ≤ M)
    (hpivots : ∀ t < depth, pivot t ∈ live pivot domain t ∧
      1 ≤ exactTrace pivot initial t (pivot t) (pivot t))
    (hbound : ∀ t < depth, ∀ i j, i ∈ live pivot domain t → j ∈ live pivot domain t →
      |exactTrace pivot initial t i j| ≤ M)
    (hbits : (growth M)^depth/(2 : ℝ)^bits ≤ 1/2) :
    ∀ t < depth, 0 < fixedTrace bits pivot initial t (pivot t) (pivot t) := by
  have hG : 1 ≤ growth M := by
    unfold growth
    nlinarith only [hM, sq_nonneg (M+1)]
  intro t ht
  obtain ⟨hp, hdiag⟩ := hpivots t ht
  have h := fixedTrace_error bits depth pivot domain initial M hM hpivots hbound hbits
    t ht.le (pivot t) (pivot t) hp hp
  have hmono : (growth M)^t/(2 : ℝ)^bits ≤ (growth M)^depth/(2 : ℝ)^bits :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hG ht.le) (by positivity)
  have h1 := (abs_le.mp (h.trans (hmono.trans hbits))).1
  linarith

/-- Public integer inputs and the ordered cells from which both readouts are
    obtained. The record and its pivot order have no hidden row parameter. -/
structure ReadoutRecord (I : Type*) where
  bits : ℕ
  depth : ℕ
  pivot : ℕ → I
  domain : Finset I
  interior : Finset I
  initial : Entries I
  encoded : I → I → ℤ
  baseline : I × I
  gap : I × I

/-- Baseline and marked readout obtained by one integer subtraction after
    executing the same finite record. -/
def ReadoutRecord.output {I : Type*} (record : ReadoutRecord I) : ℤ × ℤ :=
  let tape := integerTrace record.pivot record.encoded record.depth
  let base := tape record.baseline.1 record.baseline.2
  (base, base - tape record.gap.1 record.gap.2)

/-- Both actual integer outputs agree with the initial linear readouts at the
    requested precision. The second includes the signed gap subtraction. -/
theorem ReadoutRecord.output_error {I : Type*} [DecidableEq I]
    (r : ReadoutRecord I) (x₀ x₁ : I → ℝ) (J₀ J₁ M δ : ℝ) (hM : 1 ≤ M)
    (input : fromInteger r.bits r.encoded = fixedTrace r.bits r.pivot r.initial 0)
    (pivots : ∀ t < r.depth, r.pivot t ∈ live r.pivot r.domain t ∧
      r.pivot t ∈ live r.pivot r.interior t ∧
      1 ≤ exactTrace r.pivot r.initial t (r.pivot t) (r.pivot t))
    (bound : ∀ t < r.depth, ∀ i j, i ∈ live r.pivot r.domain t →
      j ∈ live r.pivot r.domain t → |exactTrace r.pivot r.initial t i j| ≤ M)
    (keep₀ : r.baseline.1 ∈ live r.pivot r.domain r.depth ∧
      r.baseline.2 ∈ live r.pivot r.domain r.depth)
    (keep₁ : r.gap.1 ∈ live r.pivot r.domain r.depth ∧
      r.gap.2 ∈ live r.pivot r.domain r.depth)
    (complete : live r.pivot r.interior r.depth = ∅)
    (solve₀ : ∀ i ∈ r.interior, affineRow r.initial r.interior x₀ i r.baseline.2 = 0)
    (solve₁ : ∀ i ∈ r.interior, affineRow r.initial r.interior x₁ i r.gap.2 = 0)
    (base : affineRow r.initial r.interior x₀ r.baseline.1 r.baseline.2 = J₀)
    (gap : affineRow r.initial r.interior x₁ r.gap.1 r.gap.2 = J₀-J₁)
    (precision : (growth M)^r.depth/(2 : ℝ)^r.bits ≤ δ/4)
    (hδ : 0 ≤ δ) (hδ' : δ/4 ≤ 1/2) :
    let y₀ := (r.output.1 : ℝ)/(2 : ℝ)^r.bits
    let y₁ := (r.output.2 : ℝ)/(2 : ℝ)^r.bits
    |y₀-J₀| ≤ δ ∧ |y₁-J₁| ≤ δ := by
  have hp t (ht : t < r.depth) :=
        And.intro (pivots t ht).1 (pivots t ht).2.2
  have hq t (ht : t < r.depth) :=
    And.intro (pivots t ht).2.1 (lt_of_lt_of_le zero_lt_one (pivots t ht).2.2).ne'
  have hprec := precision.trans hδ'
  have hnum := integerTrace_sound r.bits r.depth r.pivot r.initial r.encoded input
    (fixedTrace_pivot_pos r.bits r.depth r.pivot r.domain r.initial M hM hp bound hprec)
  have htrace := fixedTrace_error r.bits r.depth r.pivot r.domain r.initial M
    hM hp bound hprec r.depth le_rfl
  have eq₀ := exact_record_output r.pivot r.initial r.interior x₀ r.depth
    r.baseline.1 r.baseline.2 hq solve₀ complete
  have eq₁ := exact_record_output r.pivot r.initial r.interior x₁ r.depth
    r.gap.1 r.gap.2 hq solve₁ complete
  rw [base] at eq₀
  rw [gap] at eq₁
  have he₀ := (htrace _ _ keep₀.1 keep₀.2).trans precision
  have he₁ := (htrace _ _ keep₁.1 keep₁.2).trans precision
  rw [eq₀, ← hnum] at he₀
  rw [eq₁, ← hnum] at he₁
  simp only [ReadoutRecord.output, Int.cast_sub, sub_div]
  exact ⟨he₀.trans (by linarith), by
    have ht := abs_sub_le (fromInteger r.bits (integerTrace r.pivot r.encoded r.depth)
      r.baseline.1 r.baseline.2-J₀) 0 (fromInteger r.bits
      (integerTrace r.pivot r.encoded r.depth) r.gap.1 r.gap.2-(J₀-J₁))
    have hcalc : (fromInteger r.bits
          (integerTrace r.pivot r.encoded r.depth) r.baseline.1 r.baseline.2-J₀) -
        (fromInteger r.bits
          (integerTrace r.pivot r.encoded r.depth) r.gap.1 r.gap.2-(J₀-J₁)) =
        (r.output.2 : ℝ)/(2 : ℝ)^r.bits-J₁ := by
      simp only [ReadoutRecord.output, Int.cast_sub, sub_div, fromInteger]
      ring
    rw [hcalc, sub_zero, zero_sub, abs_neg] at ht
    simpa only [ReadoutRecord.output, Int.cast_sub, sub_div] using
      ht.trans (show _ ≤ δ by linarith only [he₀, he₁, hδ])⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace
