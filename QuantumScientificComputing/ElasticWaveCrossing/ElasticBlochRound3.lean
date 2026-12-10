module

public import Init.Grind

/-!

# Bloch determinant and optical energy certificates
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.ElasticWaveCrossing.Round3

/-- The Bloch determinant in terms of gradient magnitudes and material coefficients. -/
theorem elasticCharacter (d e coupling mean z : Int) :
    (mean * d - z) * (mean * e - z) - coupling * coupling * d * e =
      z * z - mean * (d + e) * z + (mean * mean - coupling * coupling) * d * e := by
  grind

/-- The characteristic determinant gives the numerator of the optical energy share. -/
theorem elasticOpticalShare (lo hi d e : Int) (hd : lo * hi = 3 * d * e) :
    hi * (2 * d - lo) = d * (2 * hi - 3 * e) := by
  grind

end QuantumScientificComputing.ElasticWaveCrossing.Round3
