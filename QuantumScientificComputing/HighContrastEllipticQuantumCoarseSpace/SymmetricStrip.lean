module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripCalibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact response of the rail-symmetric crossing strip


Each interior section has four conductances. The two rail potentials at
a column are represented by their mean and half difference.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- The two end contact sections and the m interior crossing sections. -/
abbrev StripSection (m : ℕ) := Option (Option (Fin m))

/-- The resistance of the two end contacts and of each four-edge section. -/
@[expose] noncomputable def seriesStripResistance {m : ℕ} (a : Fin m → ℝ) :
    StripSection m → ℝ
  | none => 1/2
  | some none => 1/2
  | some (some i) => 1/(4*a i)

/-- The full crossing-strip Dirichlet energy in longitudinal drops and
transverse rail differences, including unit rungs and end contacts. -/
@[expose] noncomputable def stripDirichletEnergy {m : ℕ} (a : Fin m → ℝ)
    (d : StripSection m → ℝ) (v : Fin (m+1) → ℝ) : ℝ :=
  (d none + v 0)^2 + (d none - v 0)^2 +
  (d (some none) + v (Fin.last m))^2 + (d (some none) - v (Fin.last m))^2 +
  (∑ i : Fin m, let u := v i.castSucc; let w := v i.succ; let z := d (some (some i))
    a i * ((z+w-u)^2 + (z-w-u)^2 + (z+w+u)^2 + (z-w+u)^2)) +
  ∑ j : Fin (m+1), (2*v j)^2

/-- At fixed longitudinal drops the symmetric rail potentials minimize the
original crossing-strip energy. -/
theorem strip_transverse_min {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (d : StripSection m → ℝ) (v : Fin (m+1) → ℝ) :
    stripDirichletEnergy a d (fun _ => 0) ≤ stripDirichletEnergy a d v := by
  unfold stripDirichletEnergy
  have cross : (∑ i : Fin m, 4*a i*(d (some (some i)))^2) ≤
      ∑ i : Fin m, let u := v i.castSucc; let w := v i.succ; let z := d (some (some i))
        a i * ((z+w-u)^2 + (z-w-u)^2 + (z+w+u)^2 + (z-w+u)^2) := by
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    rw [bridge_energy]
    exact le_add_of_nonneg_right (by positivity [ha i])
  have crossZero : (∑ i : Fin m, let u : ℝ := 0; let w : ℝ := 0; let z := d (some (some i))
      a i * ((z+w-u)^2 + (z-w-u)^2 + (z+w+u)^2 + (z-w+u)^2)) =
      ∑ i : Fin m, 4*a i*(d (some (some i)))^2 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    ring
  rw [crossZero]
  simp only [add_zero, sub_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]
  have hrungs : 0 ≤ ∑ j : Fin (m+1), (2*v j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [cross, hrungs, sq_nonneg (v 0), sq_nonneg (v (Fin.last m))]

/-- In the symmetric mode the energy is the weighted series-chain energy. -/
theorem strip_series_energy {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (d : StripSection m → ℝ) :
    stripDirichletEnergy a d (fun _ => 0) =
      ∑ i, (d i)^2 / seriesStripResistance a i := by
  simp only [stripDirichletEnergy, Fintype.sum_option, seriesStripResistance, add_zero, sub_zero,
    mul_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  have eq (i : Fin m) :
      a i * ((d (some (some i)))^2 + (d (some (some i)))^2 +
       (d (some (some i)))^2 + (d (some (some i)))^2) =
        (d (some (some i)))^2 / (1/(4*a i)) := by
    field_simp [(ha i).ne']
    ring
  simp only [eq]
  ring

/-- The two rail potentials have equal value at each column for the minimizing
choice, and the full strip conductance is the reciprocal series resistance. -/
theorem strip_full_minimum {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    let S := 1 + ∑ i, 1/(4*a i)
    ∃ d : StripSection m → ℝ,
      (∑ i, d i) = 1 ∧ stripDirichletEnergy a d (fun _ => 0) = 1/S ∧
      ∀ x : StripSection m → ℝ, (∑ i, x i) = 1 → ∀ v : Fin (m+1) → ℝ,
        1/S ≤ stripDirichletEnergy a x v := by
  let r := seriesStripResistance a
  have rpos (i : StripSection m) : 0 < r i := by
    rcases i with - | (i | i)
    · norm_num [r, seriesStripResistance]
    · norm_num [r, seriesStripResistance]
    · simp only [r, seriesStripResistance]
      positivity [ha i]
  have rsum : (∑ i, r i) = 1 + ∑ i, 1/(4*a i) := by
    simp only [Fintype.sum_option, r, seriesStripResistance]
    ring
  obtain ⟨mass, value, minimal⟩ := series_transport r rpos
  refine ⟨fun i => r i / (∑ j, r j), mass, ?_, ?_⟩
  · rw [strip_series_energy a ha, ← rsum]
    exact value
  · intro x hx v
    rw [← rsum]
    calc
      _ ≤ ∑ j, (x j)^2 / r j := minimal x hx
      _ = stripDirichletEnergy a x (fun _ => 0) := (strip_series_energy a ha x).symm
      _ ≤ _ := strip_transverse_min a (fun i => (ha i).le) x v

/-- The unit point-injection variational functional attains the same series
resistance, giving the reciprocal of the unit-drop Dirichlet minimum. -/
theorem strip_injection_maximum {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    let S := 1 + ∑ i, 1/(4*a i)
    ∃ d : StripSection m → ℝ,
      2*(∑ i, d i) - stripDirichletEnergy a d (fun _ => 0) = S ∧
      ∀ x : StripSection m → ℝ, ∀ v : Fin (m+1) → ℝ,
        2*(∑ i, x i) - stripDirichletEnergy a x v ≤ S := by
  let r := seriesStripResistance a
  have pos (i : StripSection m) : 0 < r i := by
    rcases i with - | (i | i)
    · norm_num [r, seriesStripResistance]
    · norm_num [r, seriesStripResistance]
    · simp only [r, seriesStripResistance]
      positivity [ha i]
  have sum : (∑ i, r i) = 1 + ∑ i, 1/(4*a i) := by
    simp only [Fintype.sum_option, r, seriesStripResistance]
    ring
  have one (i : StripSection m) (x : ℝ) :
      2*x - x^2 / r i = r i - (x-r i)^2 / r i := by
    field_simp [(pos i).ne']
    ring
  refine ⟨r, ?_, ?_⟩
  · rw [strip_series_energy a ha, Finset.mul_sum, ← Finset.sum_sub_distrib, ← sum]
    apply Finset.sum_congr rfl
    intro i _
    change 2*r i - (r i)^2 / r i = r i
    rw [one]
    simp
  · intro x v
    calc
      _ ≤ 2*(∑ i, x i) - stripDirichletEnergy a x (fun _ => 0) :=
        sub_le_sub_left (strip_transverse_min a (fun i => (ha i).le) x v) _
      _ ≤ ∑ i, r i := by
        rw [strip_series_energy a ha, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro i _
        change 2*x i - (x i)^2 / r i ≤ r i
        rw [one]
        exact sub_le_self _ (div_nonneg (sq_nonneg _) (pos i).le)
      _ = _ := sum

/-- The section conductance comes from the weak flag and the good-edge
precision bit. The weak flag selects the same coefficient on all four edges. -/
@[expose] noncomputable def symmetricSection {m : ℕ} (R : ℝ)
    (weak reduced : Fin m → Bool) (i : Fin m) : ℝ :=
  if weak i then 1/R else if reduced i then 3/4 else 1

/-- On every disjoint weak and reduced mask the physical series resistance
is affine in the two counts. -/
theorem symmetric_strip_count {m : ℕ} (R : ℝ)
    (weak reduced : Fin m → Bool) (separate : ∀ i, weak i = true → reduced i = false) :
    1 + (∑ i, 1/(4*symmetricSection R weak reduced i)) =
      1 + (m : ℝ)/4 + ((Finset.univ.filter fun i => reduced i = true).card : ℝ)/12 +
        ((Finset.univ.filter fun i => weak i = true).card : ℝ)*(R-1)/4 := by
  have each (i : Fin m) :
      1/(4*symmetricSection R weak reduced i) =
        (1/4 : ℝ) + (if reduced i = true then 1/12 else 0) +
          if weak i = true then (R-1)/4 else 0 := by
    by_cases h : weak i = true
    · simp [symmetricSection, h, separate i h]
      ring
    · cases hr : reduced i <;> norm_num [symmetricSection, h, hr]
  simp only [each, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
