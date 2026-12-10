module

public import QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation.MortarCoupledAssembly

/-! Strict consumers for the published integer bridge. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation

-- The strict consumer fixes the positivity and pointwise-majorant interfaces.
example (energies : List Int) (localEnergy : Int)
    (hlocal : localEnergy ∈ energies) (hpos : ∀ e ∈ energies, 0 ≤ e) :
    localEnergy ≤ energies.sum :=
  local_le_assembled energies localEnergy hlocal hpos

example {K : Type} (cells : List K) (mass energy : K → Int) (ref : Int)
    (hlocal : ∀ k ∈ cells, energy k ≤ ref * mass k) :
    (cells.map energy).sum ≤ ref * (cells.map mass).sum :=
  gather_majorant cells mass energy ref hlocal

-- Two incident cells can attain the same upper bound in assembly.
example : (7 : Int) ≤ ([0, 7, 3] : List Int).sum :=
  local_le_assembled [0, 7, 3] 7 (by decide) (by simp)

example : ([true, false].map (fun k => if k then (6 : Int) else 9)).sum ≤ 15 := by
  apply gather_majorant [true, false] (fun k => if k then 2 else 3) _ 3
  intro k _
  cases k <;> decide
