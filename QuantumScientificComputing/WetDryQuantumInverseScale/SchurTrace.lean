module

public import QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The scalar elimination circuit for a segment merge; exact pivots and remaining
entries are tracked on their actual surviving index sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace

open RoundedSearch

noncomputable section

/-- A merge record includes the retained sites, right-hand-side columns and Gram entries. -/
abbrev Entries (I : Type*) := I → I → ℝ

/-- A principal pivot updates all entries of the remaining record by the same Schur step. -/
def step {I : Type*} (p : I) (record : Entries I) : Entries I :=
  fun i j => schurEntry (record i j) (record i p) (record p j) (record p p)

/-- The executable arithmetic model rounds every update onto the requested dyadic grid. -/
def fixedStep {I : Type*} (bits : ℕ) (p : I) (record : Entries I) : Entries I :=
  fun i j => truncate bits (step p record i j)

/-- The exact forward trace for the chosen elimination order. -/
def exactTrace {I : Type*} (pivot : ℕ → I) (initial : Entries I) : ℕ → Entries I
  | 0 => initial
  | t+1 => step (pivot t) (exactTrace pivot initial t)

/-- The finite-bit trace uses the same elimination order and initial certified coefficients. -/
def fixedTrace {I : Type*} (bits : ℕ) (pivot : ℕ → I) (initial : Entries I) : ℕ → Entries I
  | 0 => fun i j => truncate bits (initial i j)
  | t+1 => fixedStep bits (pivot t) (fixedTrace bits pivot initial t)

/-- No removed row can re-enter the set of live coordinates. -/
def live {I : Type*} [DecidableEq I] (pivot : ℕ → I) (initial : Finset I) : ℕ → Finset I
  | 0 => initial
  | t+1 => (live pivot initial t).erase (pivot t)

/-- Completing the square recovers the exact pivot of a symmetric quadratic record. -/
theorem complete_pivot_square (x b a t v : ℝ) (hx : 0 < x) :
    x*t^2 + 2*b*t*v + a*v^2 =
      x*(t + b*v/x)^2 + schurEntry a b b x * v^2 := by
  unfold schurEntry
  field_simp
  ring

/-- The exact pivot controls the approximate pivot and the updated entries, so
    there is no separate promise about the computed pivot. -/
theorem fixedStep_error {I : Type*} (bits : ℕ) (p i j : I)
    (exact approximate : Entries I) (M ε : ℝ)
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/2)
    (hpositive : 1 ≤ exact p p) (hb : |exact i p| ≤ M) (hc : |exact p j| ≤ M)
    (hij : |approximate i j-exact i j| ≤ ε)
    (hip : |approximate i p-exact i p| ≤ ε)
    (hpj : |approximate p j-exact p j| ≤ ε)
    (hpp : |approximate p p-exact p p| ≤ ε) :
    |fixedStep bits p approximate i j - step p exact i j| ≤
      (1 + 3*(M+1) + 2*(M+1)^2)*ε + 1/(2 : ℝ)^bits := by
  have hm : 1 ≤ M + 1 := by linarith
  have hp : 1/2 ≤ approximate p p := by linarith [(abs_le.mp hpp).1]
  have hh : |approximate p j| ≤ M+1 := by
    rw [show approximate p j = (approximate p j - exact p j) + exact p j by ring]
    linarith [abs_add_le (approximate p j-exact p j) (exact p j)]
  have h := schurEntry_error (exact i j) (exact i p) (exact p j) (exact p p)
    (approximate i j) (approximate i p) (approximate p j) (approximate p p)
    (M+1) ε hm hε hpositive hp (by linarith) hh hij hip hpj hpp
  change |step p approximate i j-step p exact i j| ≤ _ at h
  unfold fixedStep
  rw [show truncate bits (step p approximate i j)-step p exact i j =
    (truncate bits (step p approximate i j)-step p approximate i j)+
      (step p approximate i j-step p exact i j) by ring]
  have hround := truncate_error bits (step p approximate i j)
  linarith [abs_add_le (truncate bits (step p approximate i j)-step p approximate i j)
    (step p approximate i j-step p exact i j)]

/-- Amplification factor for one arithmetic stage of a bounded merge record. -/
def growth (M : ℝ) : ℝ := 2 + 3*(M+1) + 2*(M+1)^2

/-- A whole actual frame-elimination trace has the advertised forward error
    at every live entry, including coupling columns that are never pivoted. -/
theorem fixedTrace_error {I : Type*} [DecidableEq I]
    (bits depth : ℕ) (pivot : ℕ → I) (domain : Finset I) (initial : Entries I) (M : ℝ)
    (hM : 1 ≤ M)
    (hpivots : ∀ t < depth, pivot t ∈ live pivot domain t ∧
      1 ≤ exactTrace pivot initial t (pivot t) (pivot t))
    (hbound : ∀ t < depth, ∀ i j, i ∈ live pivot domain t → j ∈ live pivot domain t →
      |exactTrace pivot initial t i j| ≤ M)
    (hbits : (growth M)^depth / (2 : ℝ)^bits ≤ 1/2) :
    ∀ t ≤ depth, ∀ i j, i ∈ live pivot domain t → j ∈ live pivot domain t →
      |fixedTrace bits pivot initial t i j - exactTrace pivot initial t i j| ≤
        (growth M)^t / (2 : ℝ)^bits := by
  let g := growth M
  have hg : 1 ≤ g := by
    unfold g growth
    nlinarith only [hM, sq_nonneg (M+1)]
  have hpos : 0 < (2 : ℝ)^bits := by positivity
  intro t
  induction t with
  | zero =>
    intro _ i j _ _
    simpa only [fixedTrace, exactTrace, pow_zero] using truncate_error bits (initial i j)
  | succ t ih =>
    intro ht i j hi hj
    change i ∈ (live pivot domain t).erase (pivot t) at hi
    change j ∈ (live pivot domain t).erase (pivot t) at hj
    have hi' := (Finset.mem_erase.mp hi).2
    have hj' := (Finset.mem_erase.mp hj).2
    have ht' : t < depth := by omega
    obtain ⟨hp, hdiag⟩ := hpivots t ht'
    let ε := g^t / (2 : ℝ)^bits
    have he₀ : 0 ≤ ε := by dsimp [ε]; exact div_nonneg (pow_nonneg (by linarith) _) hpos.le
    have he₁ : ε ≤ 1/2 :=
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hg (by omega)) hpos.le).trans hbits
    have hh := fixedStep_error bits (pivot t) i j (exactTrace pivot initial t)
      (fixedTrace bits pivot initial t) M ε hM he₀ he₁ hdiag
      (hbound t ht' i (pivot t) hi' hp) (hbound t ht' (pivot t) j hp hj')
      (ih ht'.le i j hi' hj') (ih ht'.le i (pivot t) hi' hp) (ih ht'.le (pivot t) j hp hj')
      (ih ht'.le (pivot t) (pivot t) hp hp)
    change |fixedStep bits (pivot t) (fixedTrace bits pivot initial t) i j -
      step (pivot t) (exactTrace pivot initial t) i j| ≤ _
    refine hh.trans ?_
    rw [show 1 + 3*(M+1) + 2*(M+1)^2 = g-1 by unfold g growth; ring]
    have h1 : (1 : ℝ) ≤ g^t := one_le_pow₀ hg
    have h2 : 1/(2 : ℝ)^bits ≤ ε := div_le_div_of_nonneg_right h1 hpos.le
    calc
      _ ≤ (g-1)*ε + ε := add_le_add le_rfl h2
      _ = _ := by dsimp [ε]; rw [pow_succ]; ring

end

/-- The four arithmetic operations of a cell update are explicit in the ledger. -/
inductive Op
  | multiply
  | divide
  | subtract
  | truncate
  deriving DecidableEq

/-- The instruction sequence for all cells in one retained block. -/
def blockInstructions (rows columns : ℕ) : List Op :=
  (List.replicate (rows * columns) [.multiply,.divide,.subtract,.truncate]).flatten

/-- Including the truncation, a block really performs four operations per retained cell. -/
theorem blockInstructions_length (rows columns : ℕ) :
    (blockInstructions rows columns).length = 4*rows*columns := by
  have h (k : ℕ) : ((List.replicate k
      [Op.multiply,.divide,.subtract,.truncate]).flatten).length = 4*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      simp
      omega
  unfold blockInstructions
  rw [h, Nat.mul_assoc]

end QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace
