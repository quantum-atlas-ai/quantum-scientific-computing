module

public import QuantumScientificComputing.WetDryQuantumInverseScale.BitReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

The physical weak equations, the emitted integer readout, and the raw grid
search are consumed together. The cost comparison uses only their tapes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ExecutedReadout

open scoped BigOperators
open GridEndToEnd GridOracle GridCircuit SchurTrace BitReadout

noncomputable section

/-- Public word order and input encoding for the elimination tape. The
    width bound applies to the actual words presented to its arithmetic. -/
structure WordInputs {I : Type*} [DecidableEq I] (r : ReadoutRecord I) where
  order : List I
  initial : I → I → SignedBitArithmetic.Word
  encoded : ∀ i j, SignedBitArithmetic.evaluate (initial i j) = r.encoded i j
  orderNodup : order.Nodup
  covers : ∀ i ∈ r.domain, i ∈ order
  width : ℕ
  inputWidth : ∀ t < r.depth, ∀ i j, (i = r.pivot t ∨ i ∈ live r.pivot r.domain (t+1)) →
    (j = r.pivot t ∨ j ∈ live r.pivot r.domain (t+1)) →
    ((execute order r.pivot r.domain initial t).value i j).magnitude.length ≤ width
  baselineWidth :
    ((execute order r.pivot r.domain initial r.depth).value r.baseline.1 r.baseline.2).magnitude.length ≤ width
  gapWidth :
    ((execute order r.pivot r.domain initial r.depth).value r.gap.1 r.gap.2).magnitude.length ≤ width

/-- The paid readout budget is computed from that same ordered execution. -/
def arithmeticBudget {I : Type*} [DecidableEq I] (r : ReadoutRecord I) (w : ℕ) : ℕ :=
  (∑ t ∈ Finset.range r.depth, (live r.pivot r.domain (t+1)).card^2)*
    SignedBitArithmetic.schurBudget w+(2+14*w)

private theorem valid_integer_pivots {I : Type*} [DecidableEq I]
    (r : ReadoutRecord I) (k : ℕ) (replay : ReplayBounds r k) :
    ∀ t < r.depth, r.pivot t ∈ live r.pivot r.domain t ∧
      0 < integerTrace r.pivot r.encoded t (r.pivot t) (r.pivot t) := by
  have hp t (ht : t < r.depth) :=
    And.intro (replay.pivots t ht).1 (replay.pivots t ht).2.2
  have hδ' : (1/(2^24*((k : ℝ)+2)))/4 ≤ 1/2 := by
    have hden : 0 < (2 : ℝ)^24*((k : ℝ)+2) := by positivity
    have h : (1 : ℝ)/(2^24*((k : ℝ)+2)) ≤ 1 := (div_le_iff₀ hden).2 (by
      norm_num
      linarith [show 0 ≤ (k : ℝ) by positivity])
    linarith
  have hpos := fixedTrace_pivot_pos r.bits r.depth r.pivot r.domain r.initial
    replay.bound replay.bound_ge hp replay.entries (replay.precision.trans hδ')
  intro t ht
  have h := integerTrace_sound r.bits t r.pivot r.initial r.encoded replay.encoded
    (fun u hu => hpos u (hu.trans ht))
  have hi := hpos t ht
  rw [← h] at hi
  change (0 : ℝ) < (integerTrace r.pivot r.encoded t (r.pivot t) (r.pivot t) : ℝ)/(2 : ℝ)^r.bits at hi
  exact ⟨(hp t ht).1, by exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp hi⟩

/-- One public Boolean arithmetic tape and one fixed quantum search circuit
    serve the empty input and every singleton mark. The stated upper bound
    includes all arithmetic updates to the ordered record and its readout. -/
theorem full_paid_readout {n k : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (dyadic : n = 2^k) (hk : 24 ≤ k) (strip : StripSolve n E)
    (solves : ∀ m, ContactSolve strip m) (record : ReadoutRecord I)
    (replay : ReplayBounds record k) (words : WordInputs record)
    (linearSystems : ∀ m, ReadoutEquations record (strip.observe (strip.inv strip.load))
      (strip.observe (solves m).solution))
    (q : ℕ) (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (hquery : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)) :
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let run := read words.order record words.initial
    let y₀ := (SignedBitArithmetic.evaluate run.value.1 : ℝ)/(2 : ℝ)^record.bits
    let y₁ := (SignedBitArithmetic.evaluate run.value.2 : ℝ)/(2 : ℝ)^record.bits
    let J₀ := strip.observe (strip.inv strip.load)
    let J₁ := fun m => strip.observe (solves m).solution
    let rounds := publicRounds n
    let gates := (program k rounds).length
    let budget := arithmeticBudget record words.width + 2*k+rounds*(8*k+6)+1
    (∀ m, |y₀-J₀| ≤ δ ∧ |y₁-J₁ m| ≤ δ ∧
      ¬ y₀ < (J₀+J₁ m)/2 ∧ y₁ < (J₀+J₁ m)/2 ∧
      2/3 ≤ (compiledSearch dyadic (some m) rounds ((rowAddress dyadic).symm m))^2) ∧
    (∀ r : Row k, rawWord none (candidate (rowAddress dyadic r)) 0 = false) ∧
    (program k rounds).count .rawXor = 2*rounds+1 ∧ gates < q ∧
    run.tape.length+gates ≤ budget ∧
    (4*budget < n → run.tape.length+gates < q) := by
  dsimp only
  obtain ⟨outputs, none, raw, gates, gateSep⟩ := full_grid_readout
    hn dyadic hk strip solves record replay linearSystems q trees weight hquery nonneg total empty hit
  have he := read_correct words.order record words.initial words.encoded words.covers
    (valid_integer_pivots record k replay) replay.keep₀ replay.keep₁
  have h₀ : SignedBitArithmetic.evaluate (read words.order record words.initial).value.1 =
      record.output.1 := congrArg Prod.fst he
  have h₁ : SignedBitArithmetic.evaluate (read words.order record words.initial).value.2 =
      record.output.2 := congrArg Prod.snd he
  have cost := read_cost words.order record words.initial words.width words.orderNodup words.covers
    words.inputWidth words.baselineWidth words.gapWidth
  have htotalCost : (read words.order record words.initial).tape.length +
      (program k (publicRounds n)).length ≤
      arithmeticBudget record words.width + 2*k+publicRounds n*(8*k+6)+1 := by
    rw [gates]
    unfold arithmeticBudget
    omega
  refine ⟨?_, none, raw, gateSep, htotalCost, fun small => ?_⟩
  · simpa only [h₀,h₁] using outputs
  · have qlower := grid_classical_lower trees weight q hquery nonneg total empty hit
    omega

end

end QuantumScientificComputing.WetDryQuantumInverseScale.ExecutedReadout
