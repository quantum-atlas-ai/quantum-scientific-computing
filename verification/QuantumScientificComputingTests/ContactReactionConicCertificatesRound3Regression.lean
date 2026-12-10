module

import QuantumScientificComputing.ContactReactionConicCertificates.Round3
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.ContactReactionConicCertificates
open scoped BigOperators

example {ι : Type*} [Fintype ι] (p opt w wOpt : ι → ℝ) (δ a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ho : ∀ i, 0 ≤ opt i) (hw : ∀ i, -δ ≤ w i)
    (hwOpt : ∀ i, 0 ≤ wOpt i) (hcomp : ∀ i, opt i * wOpt i = 0)
    (ha : ∑ i, p i * w i ≤ a) :
    (∑ i, (p i - opt i) * (w i - wOpt i)) ≤ a + δ * (∑ i, opt i) :=
  contactEnergy_le p opt w wOpt δ a hp ho hw hwOpt hcomp ha

example (r r₀ cap δ a : ℝ) (hcap : 0 ≤ cap) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) :
    (r - r₀) ^ 2 ≤ cap * (a + δ * r) ↔
      |r - (r₀ + cap * δ / 2)| ≤ Real.sqrt (cap * a + cap * δ * r₀ + (cap * δ / 2) ^ 2) :=
  reaction_interval r r₀ cap δ a hcap hδ ha hr₀

example {ι : Type*} [Fintype ι] (p w : ι → ℝ) (δ u stiffness : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw₀ : ∀ i, -δ ≤ w i) (hw₁ : ∀ i, 0 < p i → w i ≤ u) :
    -δ * (∑ i, p i) - stiffness / 2 ≤ (∑ i, p i * w i) - stiffness / 2 ∧
    (∑ i, p i * w i) - stiffness / 2 ≤ u * (∑ i, p i) - stiffness / 2 :=
  contactObjective_from_support_slack p w δ u stiffness hp hw₀ hw₁

-- A unit one-sided deficit and capacity exclude a claimed reaction of two.
example : ¬ |(2 : ℝ) - (0 + 1 * 1 / 2)| ≤ Real.sqrt (1 * 0 + 1 * 1 * 0 + (1 * 1 / 2) ^ 2) := by
  intro h
  have henergy := (reaction_interval 2 0 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr h
  norm_num at henergy

run_cmd
  for decl in [``contactEnergy_le, ``reaction_interval,
      ``contactObjective_from_support_slack] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms contactEnergy_le
#print axioms reaction_interval
#print axioms contactObjective_from_support_slack

private def certificateMatrix (i j : Fin 2) : ℚ := if i = j then 2 else 1
private def certificateForce (i : Fin 2) : ℚ := if i = 0 then 1 else 0
private def baselineGap (i : Fin 2) : ℚ := if i = 0 then -2 else -1
private def changedGap (i : Fin 2) : ℚ := if i = 0 then -2 else -2

example : verifyContact certificateMatrix certificateMatrix certificateForce baselineGap 0 0 = true :=
  by
    norm_num [verifyContact, verificationTrace, List.finRange_succ, rowAccepted, rowDot,
      certificateMatrix, certificateForce, baselineGap, changedGap]

-- The changed gap is outside the submitted support and was never part of the
-- pressure certificate. The same verifier must still reject that word.
example : verifyContact certificateMatrix certificateMatrix certificateForce changedGap 0 0 = false :=
  by
    norm_num [verifyContact, verificationTrace, List.finRange_succ, rowAccepted, rowDot,
      certificateMatrix, certificateForce, baselineGap, changedGap]

example : ((verificationTrace certificateMatrix certificateMatrix certificateForce changedGap 0 0).map Prod.fst) = [0, 1] ∧
    (verificationTrace certificateMatrix certificateMatrix certificateForce changedGap 0 0).length = 2 :=
  by decide

example {n : ℕ} (S : Fin n → Fin n → ℝ) (lo hi : Fin n → Fin n → ℚ)
    (p g : Fin n → ℚ) (opt : Fin n → ℝ) (δ u : ℚ) (μ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hopt : ∀ i, 0 ≤ opt i) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hμ : 0 < μ)
    (hlo : ∀ i j, (lo i j : ℝ) ≤ S i j) (hhi : ∀ i j, S i j ≤ (hi i j : ℝ))
    (hs : ∀ z : Fin n → ℝ, μ * (∑ i, (z i)^2) ≤ ∑ i, z i * (∑ j, S i j * z j))
    (hg : ∀ i, 0 ≤ (g i : ℝ) + ∑ j, S i j * opt j)
    (hc : ∀ i, opt i * ((g i : ℝ) + ∑ j, S i j * opt j) = 0)
    (hv : verifyContact lo hi p g δ u = true) :
    |(∑ i, opt i) - ((∑ i, (p i : ℝ)) + ((n : ℝ) / μ) * (δ : ℝ) / 2)| ≤
      Real.sqrt (((n : ℝ) / μ) * ((u : ℝ) * (∑ i, (p i : ℝ))) +
        ((n : ℝ) / μ) * (δ : ℝ) * (∑ i, (p i : ℝ)) + (((n : ℝ) / μ) * (δ : ℝ) / 2)^2) :=
  verified_force_interval S lo hi p g opt δ u μ hp hopt hδ hu hμ hlo hhi hs hg hc hv

run_cmd
  for decl in [``rowDot_eq_sum, ``verificationTrace_addresses, ``verifyContact_rejects_row,
      ``verifyContact_true_slacks, ``forceSq_le_matrixEnergy,
      ``verified_force_interval, ``matrixPairing_comm, ``matrixObjective_expansion,
      ``verified_objective_bounds] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms rowDot_eq_sum
#print axioms verificationTrace_addresses
#print axioms verifyContact_rejects_row
#print axioms verifyContact_true_slacks
#print axioms forceSq_le_matrixEnergy
#print axioms verified_force_interval
#print axioms matrixPairing_comm
#print axioms matrixObjective_expansion
#print axioms verified_objective_bounds
