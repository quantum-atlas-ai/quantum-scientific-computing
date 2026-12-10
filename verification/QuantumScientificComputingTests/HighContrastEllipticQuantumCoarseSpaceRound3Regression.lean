module

import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.Round3
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
open scoped BigOperators

-- Freeze the graph predicate independently of the exported component predicate.
example {E V : Type*} (edges : Finset E) (head tail : E → V) (x : V → ℝ) :
    (∑ e ∈ edges, (x (head e) - x (tail e)) ^ 2) = 0 ↔
      ∀ e ∈ edges, x (head e) = x (tail e) :=
  strongEnergy_zero_iff edges head tail x

example {E V : Type*} (edges : Finset E) (head tail : E → V) (x : V → ℝ) :
    (∑ e ∈ edges, (x (head e) - x (tail e)) ^ 2) = 0 ↔
      ∀ a b, Relation.EqvGen (fun u v ↦ ∃ e ∈ edges, head e = u ∧ tail e = v) a b →
        x a = x b :=
  strongEnergy_zero_iff_components edges head tail x

example (δ β kernelMass restMass restStrong : ℝ)
    (hδ : δ ≤ 1) (hβ : β ≤ 1) (hk : 0 ≤ kernelMass)
    (hlo : β * restMass ≤ restStrong) (hhi : restStrong ≤ restMass) :
    (δ + (1 - δ) * β) * (kernelMass + restMass) ≤
      kernelMass + δ * restMass + (1 - δ) * restStrong ∧
    kernelMass + δ * restMass + (1 - δ) * restStrong ≤ kernelMass + restMass :=
  scaledEnergy_bounds δ β kernelMass restMass restStrong hδ hβ hk hlo hhi

example (coarse tail bound ε : ℝ) (hc : 0 < coarse) (ht : 0 ≤ tail)
    (htb : tail ≤ bound) (hb : bound ≤ ε * coarse) :
    (coarse + tail - coarse) / (coarse + tail) ≤ ε ∧
    (coarse + tail) / coarse - 1 ≤ ε :=
  contractedReadout_bounds coarse tail bound ε hc ht htb hb

-- The reciprocal readout can saturate the relative tolerance.
example : ((4 + 1 : ℝ) - 4) / (4 + 1) ≤ 1 / 4 ∧ (4 + 1 : ℝ) / 4 - 1 ≤ 1 / 4 :=
  contractedReadout_bounds 4 1 1 (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

run_cmd
  for decl in [``strongEnergy, ``StrongConnected,
      ``strongEnergy_zero_iff, ``strongEnergy_zero_iff_components, ``scaledEnergy_bounds, ``contractedReadout_bounds] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms strongEnergy_zero_iff
#print axioms strongEnergy_zero_iff_components
#print axioms scaledEnergy_bounds
#print axioms contractedReadout_bounds
