module

public import QuantumScientificComputing.PostShockEntropyFrontQuantumComplexity.Round3
public import Lean.Util.CollectAxioms
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.PostShockEntropyFrontQuantumComplexity

example (x h s Λ t T : ℝ) (hh : 0 < h) (htT : t ≤ T) (hs : 0 ≤ Λ + s)
    (hslack : (Λ + s) * T ≤ h / 2) :
    x + s * t < x + h - Λ * t :=
  reflected_in_agreement_cone x h s Λ t T hh htT hs hslack

example (β z : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 1 ≤ z) (hz2 : z ≤ 2) :
    0 < z * (z + β) * (β * z + 1) ∧ z * (z + β) * (β * z + 1) ≤ 18 :=
  entropy_denominator_bounds β z hβ hβ1 hz hz2

example (β z : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hz : 1 ≤ z) (hz2 : z ≤ 2) :
    β * (z - 1) ^ 2 / 18 ≤ β * (z - 1) ^ 2 / (z * (z + β) * (β * z + 1)) :=
  entropy_density_lower β z hβ hβ1 hz hz2

-- The pressure-ratio window includes the right endpoint for gamma = 7/5.
example : (1 / 6 : ℝ) * (2 - 1) ^ 2 / 18 ≤
    (1 / 6 : ℝ) * (2 - 1) ^ 2 / (2 * (2 + 1 / 6) * ((1 / 6) * 2 + 1)) :=
  entropy_density_lower (1 / 6) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

run_cmd
  for decl in [``reflected_in_agreement_cone, ``entropy_denominator_bounds,
      ``entropy_density_lower] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms reflected_in_agreement_cone
#print axioms entropy_denominator_bounds
#print axioms entropy_density_lower
