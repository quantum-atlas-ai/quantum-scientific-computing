module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Three-beam pulse identities and quartic phase and seed coefficients.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow

@[expose] public section

/-- The separatrix flux as a function of the exponential incoming intensity. -/
noncomputable def fluxProfile (x : ℝ) : ℝ := x / (1 + x / 4) ^ 2

/-- The transverse Gram determinant on the conserved three-beam orbit. -/
theorem neutrino_gram (f : ℝ) :
    (1 - (-1 + 2 * f) ^ 2) * (1 - (1 - 2 * f / 3) ^ 2) -
      (-(1 - 4 * f / 3) - (-1 + 2 * f) * (1 - 2 * f / 3)) ^ 2 =
        (32 / 9) * f ^ 2 * (1 - f) := by ring

/-- The rational pulse has the derivative fixed by its incoming intensity. -/
theorem neutrino_profile_derivative (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt fluxProfile ((1 - x / 4) / (1 + x / 4) ^ 3) x := by
  have hbase : 0 < 1 + x / 4 := by linarith
  have hden : HasDerivAt (fun y : ℝ => 1 + y / 4) (0 + 1 / 4) x :=
    HasDerivAt.add (hasDerivAt_const x (1 : ℝ)) ((hasDerivAt_id' x).div_const 4)
  have hquot := HasDerivAt.div (hasDerivAt_id' x) (HasDerivAt.pow hden 2)
    (pow_ne_zero 2 hbase.ne')
  convert hquot using 1
  · rfl
  · simp only [Pi.pow_apply]
    field_simp [hbase.ne']
    ring

/-- The pulse obeys the squared flavor-flux equation after exponential scaling. -/
theorem neutrino_pulse (x growth : ℝ) (hx : 0 ≤ x) (hg : growth ^ 2 = 1 / 2) :
    (2 * growth * x * ((1 - x / 4) / (1 + x / 4) ^ 3)) ^ 2 =
      2 * fluxProfile x ^ 2 * (1 - fluxProfile x) := by
  have hbase : 0 < 1 + x / 4 := by linarith
  have hfactor : (2 * growth) ^ 2 = 2 := by nlinarith
  unfold fluxProfile
  rw [mul_pow, mul_pow, hfactor]
  field_simp
  ring

/-- The common projected covariance yields the exact quartic seed discrepancy. -/
theorem neutrino_seed_gap :
    (-(1 / 2 : ℚ)) * (1 / 4) * ((81 / 64)^2 + (27 / 64)^2 + (54 / 64)^2) =
      -5103 / 16384 := by norm_num

/-- The fourth moment of the growing projection under independent Haar phases. -/
theorem neutrino_haar_fourth :
    (2 : ℚ) * (9 / 8 + 1 / 8 + 1 / 2)^2 - ((9 / 8)^2 + (1 / 8)^2 + (1 / 2)^2) =
      147 / 32 := by norm_num

end

end QuantumScientificComputing.OpenNeutrinoFlavorFluxLogWindow
