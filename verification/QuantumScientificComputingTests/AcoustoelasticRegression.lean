module

public import QuantumScientificComputing.HighFrequencyAcoustoelasticEnergy.Acoustoelastic
public import Qatlib.Foundations.FiniteCombin.DirectedWalk.DirectedWalk
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option warningAsError true

namespace AcoustoelasticRegression

open QuantumScientificComputing.HighFrequencyAcoustoelasticEnergy
open Qatlib.Foundations.FiniteCombin.DirectedWalk

@[expose] public section

example : (9 / 40 : Rat) ≤ 3 / 8 :=
  normalGroupSpeed_le 3 4 5 (3 / 8) (9 / 40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : (9 / 40 : Rat) * (3 / 2) < 1 :=
  normalDisplacement_lt 3 4 5 (3 / 8) (9 / 40) (3 / 2) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : (25 : Rat) * (8 / 5) * (2 / 5) = 16 :=
  normalTransmission (3 / 5) (8 / 5) (2 / 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Directed edges of the integer test chain. -/
def chainEdge (a b : Nat) : Prop := b = a + 1 ∨ a = b + 1

private theorem walkDistance (a b k : Nat) (h : Walk chainEdge k a b) :
    a ≤ b + k ∧ b ≤ a + k := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    unfold chainEdge at step
    rcases step with step | step <;> omega

/-- A chain walk that visits vertex five before reaching port three traverses
at least five edges on the way to the defect and at least two on the return. -/
theorem defectPortDistance {m n : Nat}
    (first : Walk chainEdge m 0 5) (second : Walk chainEdge n 5 3) :
    Walk chainEdge (m + n) 0 3 ∧ 7 ≤ m + n := by
  refine ⟨walk_append first second, ?_⟩
  exact two_leg_bound (leftDist := 5) (rightDist := 2)
    (fun k h => by have bound := (walkDistance 0 5 k h).2; omega)
    (fun k h => by have bound := (walkDistance 5 3 k h).1; omega)
    first second

#print axioms defectPortDistance

#print axioms normalGroupSpeed_le
#print axioms normalDisplacement_lt
#print axioms normalTransmission

end
end AcoustoelasticRegression
