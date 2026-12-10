module

public import QuantumScientificComputing.NearshoreTsunamiWarningCorrection.Tsunami
public import Qatlib.Foundations.FiniteCertCore.ThresholdBands.RationalThresholdIntervals

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.NearshoreTsunamiWarningCorrection
open Qatlib.Foundations.FiniteCertCore.ThresholdBands

@[expose] public section

example : (∃ y : Rat, 1 ≤ y ∧ y ≤ 2 ∧ y ≤ 1) ∧
    (∃ y : Rat, 1 ≤ y ∧ y ≤ 2 ∧ 1 < y) :=
  (ambiguous_iff 1 2 1).2 ⟨by decide +kernel, by decide +kernel⟩

example : ¬ ((∃ y : Rat, 1 ≤ y ∧ y ≤ 2 ∧ y ≤ 2) ∧
    (∃ y : Rat, 1 ≤ y ∧ y ≤ 2 ∧ 2 < y)) := by
  intro h
  have habove := ((ambiguous_iff 1 2 2).1 h).2
  exact (by decide +kernel : ¬ ((2 : Rat) < 2)) habove

example (p : Rat) (hlo : 1 ≤ p) (hhi : p ≤ 5) :
    -(5 - 1) ≤ 1 + 5 - 2 * p ∧ 1 + 5 - 2 * p ≤ 5 - 1 :=
  (midpointMinimax 1 5).1 p hlo hhi

example (q e : Rat) (hlo : q - 1 ≤ e) (hhi : 5 - q ≤ e) :
    (5 : Rat) - 1 ≤ 2 * e :=
  (midpointMinimax 1 5).2 q e hlo hhi

example (uWet uDry : Rat) :
    (4 + uWet) * max 0 ((1 / 8 : Rat) + 0 - max 0 (1 / 8)) -
      (4 - uDry) * max 0 ((1 / 8 : Rat) - max 0 (1 / 8)) = 0 :=
  dryCut_massFlux_zero (1 / 8) 0 (1 / 8) uWet uDry 4
    (by decide +kernel) (by decide +kernel)

example (water reservoir : Nat → Rat) (rise : Rat)
    (hdry : water 0 = 0) (hcap : reservoir 0 ≤ rise)
    (hstep : ∀ n, water n = 0 → reservoir n ≤ rise →
      water (n + 1) = 0 ∧ reservoir (n + 1) = reservoir n) :
    water 2880 = 0 ∧ reservoir 2880 = reservoir 0 :=
  drySentinel_all water reservoir rise hdry hcap hstep 2880

example : sampledDepth true (3 / 131072) 4 = 3 / 204800 ∧
    sampledDepth true (3 / 131072) 2 = 1 / 49152 ∧
    firstMean true (3 / 131072) 2 = 1 / 3145728 := by
  decide +kernel

example : ((scenarios 4 ++ scenarios 2).all fun (a, k, _) =>
    rowCertified false a k && rowCertified true a k) = true :=
  long_rows_certified

example : warningMasses 4 = (1 / 4, 1 / 8, 0, 1 / 8, 1 / 4) ∧
    warningMasses 2 = (1 / 4, 1 / 4, 1 / 8, 1 / 8, 3 / 8) :=
  long_warning_masses

example (peak : Rat) (h : 0 ≤ peak ∧ peak ≤ 1 / 49152) :
    -(1 / 49152) ≤ peak - 0 ∧ peak - 0 ≤ 1 / 49152 := by
  have hmax : max 0 (1 / 49152 : Rat) = 1 / 49152 := by decide +kernel
  simpa only [hmax] using band_from_caps 0 peak 0 (1 / 49152)
    (by decide +kernel) h

example (left right rest : Rat) :
    (4 * rest - 4 * rest) / 2 = 0 ∧
    (rest * rest + rest * rest) / 4 + (left * left - rest * rest) / 2 = left * left / 2 ∧
    (rest * rest + rest * rest) / 4 + (right * right - rest * rest) / 2 = right * right / 2 :=
  restFace left right rest

end
