module

public import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Grind

/-! Rational certificates for the staggered acoustic symbol and normal transmission.

-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.HighFrequencyAcoustoelasticEnergy

@[expose] public section

/-- The cross-multiplied staggered acoustic symbol bounds the normal group
speed by the normal half-angle cosine. -/
theorem normalGroupSpeed_le (sx sy w cx group : Rat)
    (hw : 0 < w) (hc : 0 ≤ cx) (hs : sx * sx + sy * sy = w * w)
    (hg : group * w = sx * cx) :
    group ≤ cx := by
  have hcap : sx ≤ w := by
    by_cases h : sx ≤ w
    · exact h
    · exfalso
      have hsx : w < sx := Rat.not_le.mp h
      have h1 : 0 < sx - w := by grind
      have h2 : 0 < sx + w := by grind
      have hp : 0 < (sx - w) * (sx + w) := Rat.mul_pos h1 h2
      have hn : 0 ≤ sy * sy := by
        by_cases hy : 0 ≤ sy
        · exact Rat.mul_nonneg hy hy
        · have hneg : 0 ≤ -sy := by grind
          have hsq := Rat.mul_nonneg hneg hneg
          grind
      have hz : (sx - w) * (sx + w) + sy * sy = 0 := by grind
      grind
  have hbound := Rat.mul_le_mul_of_nonneg_right hcap hc
  rw [← hg] at hbound
  by_cases h : group ≤ cx
  · exact h
  · have hlt := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp h) hw
    grind [Rat.mul_comm]

/-- With a strict distance margin, the normal group displacement falls
short of the interface at the end of the allowed time. -/
theorem normalDisplacement_lt (sx sy w cx group T d : Rat)
    (hw : 0 < w) (hc : 0 ≤ cx) (hs : sx * sx + sy * sy = w * w)
    (hg : group * w = sx * cx) (hT : 0 ≤ T) (hmargin : cx * T < d) :
    group * T < d := by
  have hb := Rat.mul_le_mul_of_nonneg_right (normalGroupSpeed_le sx sy w cx group hw hc hs hg) hT
  grind

/-- The pressure and normal-velocity matches for impedances one and four
give an outgoing power of sixteen twenty-fifths by cross multiplication. -/
theorem normalTransmission (reflection pressure velocity : Rat)
    (hpressure : pressure = 1 + reflection)
    (hfluid : velocity = 1 - reflection)
    (hsolid : pressure = 4 * velocity) :
    25 * pressure * velocity = 16 := by
  have hp : 5 * pressure = 8 := by grind
  have hv : 5 * velocity = 2 := by grind
  calc
    25 * pressure * velocity = (5 * pressure) * (5 * velocity) := by grind
    _ = 16 := by rw [hp, hv]; grind

end
end QuantumScientificComputing.HighFrequencyAcoustoelasticEnergy
