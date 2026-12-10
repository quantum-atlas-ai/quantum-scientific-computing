module

public import QuantumScientificComputing.HotNeutronCollisionMomentClosure.HotNeutron

set_option autoImplicit false
set_option warningAsError true

namespace HotNeutronCheck

@[expose] public section

open QuantumScientificComputing

/-- Consume the exact mass and residual formulas with independently stated
list sums. -/
theorem atomic_bounds (cells : List (Rat × Rat)) (r : Rat)
    (h : ∀ c ∈ cells, 0 ≤ c.1 ∧ -r ≤ c.2 ∧ c.2 ≤ r) :
    (cells.map Prod.fst).sum * (-r) ≤ (cells.map (fun c => c.1 * c.2)).sum ∧
      (cells.map (fun c => c.1 * c.2)).sum ≤ (cells.map Prod.fst).sum * r :=
  HotNeutron.atomic_residual cells r h

/-- Check the two ramps at bandwidth three, including the zero endpoint. -/
theorem detector_bandwidth_three : [0, 1, 2].sum + [3, 2, 1].sum = (9 : Nat) :=
  HotNeutron.fejer_numerator_mass 3

#print axioms atomic_bounds
#print axioms detector_bandwidth_three

/-- A normalized rational mixture satisfies the common sector price bound. -/
theorem sharedSectorUpper (pairs : List (Rat × Rat)) (bound : Rat)
    (h : ∀ p ∈ pairs, 0 ≤ p.1 ∧ p.2 ≤ bound)
    (hm : (pairs.map Prod.fst).sum = 1) :
    (pairs.map fun p => p.1 * p.2).sum ≤ bound := by
  have upper := HotNeutron.sector_dual_upper pairs bound h
  change (pairs.map fun p => p.1 * p.2).sum ≤ (pairs.map Prod.fst).sum * bound at upper
  simpa [hm, Rat.one_mul] using upper

/-- The upper endpoint uses normalized weights 3/5 and 2/5. -/
theorem endpointSectorUpper :
    ([((3 / 5 : Rat), (0 : Rat)), (2 / 5, 1)].map fun p => p.1 * p.2).sum ≤ 1 := by
  apply sharedSectorUpper
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide +kernel
  · decide +kernel

#print axioms sharedSectorUpper
#print axioms endpointSectorUpper
end
end HotNeutronCheck
