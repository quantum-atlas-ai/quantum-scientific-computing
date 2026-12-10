module

public import Init.Data.Rat.Lemmas
import Lean.Elab.Tactic.Grind

/-! Hydrostatic at-rest certificates and exact warning masses for two grid resolutions.

-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.NearshoreTsunamiWarningCorrection

@[expose] public section

/-- Both reconstructed depths vanish at a dry cut whose bed rise bounds
the adjacent depth, so the scaled hydrostatic mass flux vanishes. -/
theorem dryCut_massFlux_zero (h bedWet bedDry uWet uDry alpha : Rat)
    (hbed : bedWet ≤ bedDry) (hcap : h ≤ bedDry - bedWet) :
    (alpha + uWet) * max 0 (h + bedWet - max bedWet bedDry) -
      (alpha - uDry) * max 0 (bedDry - max bedWet bedDry) = 0 := by
  have hz : h + bedWet - bedDry ≤ 0 := by grind
  have hmax : max bedWet bedDry = bedDry := by rw [Rat.max_def, ite_eq_left hbed]
  rw [hmax]
  have hm : max 0 (h + bedWet - bedDry) = 0 := by
    rw [Rat.max_def]
    split <;> grind
  rw [hm]
  grind

/-- A dry sentinel remains dry, and its reservoir mass stays unchanged,
whenever the conservative one-step result applies below the initial cap. -/
theorem drySentinel_all (water reservoir : Nat → Rat) (rise : Rat)
    (hinit : water 0 = 0) (hcap : reservoir 0 ≤ rise)
    (hstep : ∀ n, water n = 0 → reservoir n ≤ rise →
      water (n + 1) = 0 ∧ reservoir (n + 1) = reservoir n) :
    ∀ n, water n = 0 ∧ reservoir n = reservoir 0 := by
  intro n
  induction n with
  | zero => exact ⟨hinit, rfl⟩
  | succ n ih =>
    have hcap' : reservoir n ≤ rise := by simpa only [ih.2] using hcap
    obtain ⟨hzero, hmass⟩ := hstep n ih.1 hcap'
    exact ⟨hzero, hmass.trans ih.2⟩

/-- Equal reconstructed depths at rest give zero mass flux and the two
original hydrostatic pressures after the cell-specific corrections. -/
theorem restFace (left right reconstructed : Rat) :
    (4 * reconstructed - 4 * reconstructed) / 2 = 0 ∧
    (reconstructed * reconstructed + reconstructed * reconstructed) / 4 +
      (left * left - reconstructed * reconstructed) / 2 = left * left / 2 ∧
    (reconstructed * reconstructed + reconstructed * reconstructed) / 4 +
      (right * right - reconstructed * reconstructed) / 2 = right * right / 2 := by
  grind

/-- The centre sample is the amplitude. At displacement 1/4 the dyad
is 2^(width/2), where the certificate uses even widths. -/
def sampledDepth (fine : Bool) (amplitude : Rat) (width : Nat) : Rat :=
  let dyad : Rat := ((2 ^ (if fine then width / 2 else 0) : Nat) : Rat)
  amplitude * (4 * dyad) / ((1 + dyad) * (1 + dyad))

/-- The difference of the two cell-centre bed elevations at the shoreline. -/
def cutRise (fine : Bool) : Rat := if fine then 1 / 65536 else 1 / 32768

/-- The first gauge average using the at-rest incoming flux and dt/dx = 1/16. -/
def firstMean (fine : Bool) (amplitude : Rat) (width : Nat) : Rat :=
  (if fine then 1 / 2 else 1) * max 0 (sampledDepth fine amplitude width - cutRise fine) / 8

/-- The physical total water depth integrated over the reservoir (length one). -/
def peakCap (fine : Bool) (amplitude : Rat) (width : Nat) : Rat :=
  if sampledDepth fine amplitude width ≤ cutRise fine then 0
  else sampledDepth fine amplitude width

/-- The six equally width-split scenarios with their actual probability masses. -/
def scenarios (wide : Nat) : List (Rat × Nat × Rat) :=
  [(1 / 262144, wide, 1 / 4), (1 / 262144, 32, 1 / 4),
   (3 / 131072, wide, 1 / 8), (3 / 131072, 32, 1 / 8),
   (1 / 16384, wide, 1 / 8), (1 / 16384, 32, 1 / 8)]

/-- The strict gauge alert threshold for the long-window scenarios. -/
def threshold : Rat := 1 / 4194304

/-- Each row has a zero cap at rest or a first-step mean over the threshold
and below its mass cap, with the velocity induction valid through T = 90. -/
def rowCertified (fine : Bool) (amplitude : Rat) (width : Nat) : Bool :=
  let depth := sampledDepth fine amplitude width
  let steps : Rat := if fine then 2880 else 1440
  let mass := (if fine then 2 else 1) * depth
  decide (0 ≤ depth ∧ steps * mass / 3 ≤ 15 / 128 ∧
    (depth ≤ cutRise fine ∨ threshold < firstMean fine amplitude width ∧
      firstMean fine amplitude width ≤ peakCap fine amplitude width))

/-- Both grids satisfy the row certificates for the old and repaired inputs. -/
theorem long_rows_certified :
    ((scenarios 4 ++ scenarios 2).all fun (a, k, _) =>
      rowCertified false a k && rowCertified true a k) = true := by
  decide +kernel

/-- Weighted masses in the order coarse, fine, missed, false, symmetric band. -/
def warningMasses (wide : Nat) : Rat × Rat × Rat × Rat × Rat :=
  (scenarios wide).foldr (fun (a, k, w) (c, f, p, m, b) =>
    let coarse := decide (threshold < firstMean false a k)
    let fine := decide (threshold < firstMean true a k)
    (c + (if coarse then w else 0), f + (if fine then w else 0),
      p + (if fine && !coarse then w else 0), m + (if coarse && !fine then w else 0),
      b + (if coarse || fine then w else 0))) (0, 0, 0, 0, 0)

/-- Summing the certified labels gives the old and repaired masses exactly. -/
theorem long_warning_masses :
    warningMasses 4 = (1 / 4, 1 / 8, 0, 1 / 8, 1 / 4) ∧
    warningMasses 2 = (1 / 4, 1 / 4, 1 / 8, 1 / 8, 3 / 8) := by
  decide +kernel

end
end QuantumScientificComputing.NearshoreTsunamiWarningCorrection
