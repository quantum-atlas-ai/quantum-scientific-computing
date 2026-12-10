module

public import Init.Grind
public import QuantumScientificComputing.ElasticWaveCrossing.ElasticBlochRound3

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.ElasticWaveCrossing.Round3

/-- Specialize to unit coupling and mean stiffness two. A low root and the
trace relation give the numerator identity used by the high-energy fraction. -/
private theorem blochOpticalNumerator (d e lo hi : Int)
    (hroot : (2 * d - lo) * (2 * e - lo) - d * e = 0)
    (htrace : lo + hi = 2 * (d + e)) :
    hi * (2 * d - lo) = d * (2 * hi - 3 * e) := by
  have hcharacter := elasticCharacter d e 1 2 lo
  have hproduct : lo * hi = 3 * d * e := by grind
  exact elasticOpticalShare lo hi d e hproduct

-- At d = e = 2 the normalized optical energy is 12 / 16.
example : (6 : Int) * (2 * 2 - 2) = 2 * (2 * 6 - 3 * 2) :=
  blochOpticalNumerator 2 2 2 6 (by decide) (by decide)

#print axioms elasticCharacter
#print axioms elasticOpticalShare
#print axioms blochOpticalNumerator
