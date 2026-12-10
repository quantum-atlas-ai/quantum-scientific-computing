module

public import QuantumScientificComputing.GoalAfemQuantumSourceDiscovery.AfemFloor
public meta import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Downstream checks of the RT0 mass-floor bound -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.GoalAfemQuantumSourceDiscovery
open scoped BigOperators

example {ι : Type*} (leaves : Finset ι)
    (primalMass dualMass primalError dualError : ι → ℝ) (primalRadius dualRadius : ℝ)
    (hLocalPrimal : ∀ i ∈ leaves, (primalMass i)^2 ≤ 18 * primalError i)
    (hLocalDual : ∀ i ∈ leaves, (dualMass i)^2 ≤ 18 * dualError i)
    (hPrimal : ∑ i ∈ leaves, primalError i ≤ primalRadius^2)
    (hDual : ∑ i ∈ leaves, dualError i ≤ dualRadius^2)
    (hPrimalRadius : 0 ≤ primalRadius) (hDualRadius : 0 ≤ dualRadius)
    (hPrimalMass : 0 ≤ ∑ i ∈ leaves, primalMass i)
    (hDualMass : 0 ≤ ∑ i ∈ leaves, dualMass i) :
    (∑ i ∈ leaves, primalMass i) * (∑ i ∈ leaves, dualMass i) ≤
      18 * (leaves.card : ℝ) * (primalRadius * dualRadius) :=
  mass_floor_for_product leaves primalMass dualMass primalError dualError primalRadius dualRadius
    hLocalPrimal hLocalDual hPrimal hDual hPrimalRadius hDualRadius hPrimalMass hDualMass

-- The normalized dual mass and the stopping test give the stated leaf lower bound.
example {ι : Type*} (leaves : Finset ι)
    (primalMass dualMass primalError dualError : ι → ℝ)
    (primalRadius dualRadius k q₀ c₀ : ℝ)
    (hLocalPrimal : ∀ i ∈ leaves, (primalMass i)^2 ≤ 18 * primalError i)
    (hLocalDual : ∀ i ∈ leaves, (dualMass i)^2 ≤ 18 * dualError i)
    (hPrimal : ∑ i ∈ leaves, primalError i ≤ primalRadius^2)
    (hDual : ∑ i ∈ leaves, dualError i ≤ dualRadius^2)
    (hPrimalRadius : 0 ≤ primalRadius) (hDualRadius : 0 ≤ dualRadius)
    (hk : 0 ≤ k) (hq₀ : 0 < q₀) (hc₀ : 0 < c₀)
    (hSource : k * q₀ / 32 ≤ ∑ i ∈ leaves, primalMass i)
    (hNormalize : ∑ i ∈ leaves, dualMass i = 1)
    (hStop : primalRadius * dualRadius ≤ c₀ * q₀) :
    k / (576 * c₀) ≤ (leaves.card : ℝ) := by
  have hPrimalMass : 0 ≤ ∑ i ∈ leaves, primalMass i := (by positivity : 0 ≤ k * q₀ / 32).trans hSource
  have hDualMass : 0 ≤ ∑ i ∈ leaves, dualMass i := by simp [hNormalize]
  have hFloor := mass_floor_for_product leaves primalMass dualMass primalError dualError
    primalRadius dualRadius hLocalPrimal hLocalDual hPrimal hDual hPrimalRadius hDualRadius
    hPrimalMass hDualMass
  rw [hNormalize, mul_one] at hFloor
  have hBound := hSource.trans (hFloor.trans (mul_le_mul_of_nonneg_left hStop (by positivity)))
  apply (div_le_iff₀ (by positivity : 0 < 576 * c₀)).2
  apply (mul_le_mul_iff_left₀ hq₀).1
  nlinarith only [hBound]

#print axioms mass_floor_for_product

example {ι : Type*} (s : Finset ι) (mass avgZ enclosure : ι → ℝ)
    (e eArithmetic center eps : ℝ)
    (hMass : ∀ i ∈ s, 0 ≤ mass i)
    (hAvg : ∀ i ∈ s, |avgZ i - enclosure i| ≤ e)
    (hCenter : |(∑ i ∈ s, mass i * enclosure i) - center| ≤ eArithmetic)
    (hBudget : e * ∑ i ∈ s, mass i + eArithmetic ≤ eps) :
    |(∑ i ∈ s, mass i * avgZ i) - center| ≤ eps :=
  afem_local_dual s mass avgZ enclosure e eArithmetic center eps hMass hAvg hCenter hBudget

-- The stopping condition includes final arithmetic on the zero-source instance.
example (center arithmeticError eps : ℝ) (hCenter : |center| ≤ arithmeticError)
    (hBudget : arithmeticError ≤ eps) : |(0 : ℝ) - center| ≤ eps := by
  have h := afem_local_dual (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    0 arithmeticError center eps (by simp) (by simp)
    (by simpa using hCenter) (by simpa using hBudget)
  simpa using h

run_cmd
  for decl in [``afem_local_dual] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms afem_local_dual
