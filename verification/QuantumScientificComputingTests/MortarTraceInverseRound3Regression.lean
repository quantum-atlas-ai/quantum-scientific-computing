module

public import QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation.MortarTraceInverseRound3
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Strict consumers for the Round 3 certificates. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation

-- In one cleared mass coordinate, the coarse side sees the entire macro face.
-- The fine restrictions carry masses 4 and 6, and cover the same face once.
example : (2 : Int) * ([10, 4, 6] : List Int).sum ≤ ([25, 9, 14] : List Int).sum ∧
    ([25, 9, 14] : List Int).sum ≤ 3 * ([10, 4, 6] : List Int).sum :=
  trace_assembly [(10, 25), (4, 9), (6, 14)] 2 3 (by simp)

-- A fixed normalized coordinate on a high-coefficient edge yields a smaller
-- inverse interval than the corresponding coordinate on a low-coefficient edge.
example : (1 : Int) < 3 :=
  inverse_intervals_separated 2 6 6 3 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)

run_cmd do
  for target in #[
      ``trace_assembly,
      ``inverse_intervals_separated] do
    let axioms ← Lean.collectAxioms target
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
    Lean.logInfo m!"{target} depends on {axioms}"
