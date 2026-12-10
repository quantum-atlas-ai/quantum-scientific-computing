module

import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.QueryHybrid
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.ScreenCapacity
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripReadout
import Lean.Util.CollectAxioms

open QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
open scoped BigOperators

-- Unit weights diagonalize the three reference modes with coefficient four.
example (x y z : ℝ) :
    let l₀ := x / 2 + y / Real.sqrt 2
    let l₁ := x / 2 - y / Real.sqrt 2
    let r₀ := -x / 2 + z / Real.sqrt 2
    let r₁ := -x / 2 - z / Real.sqrt 2
    (r₀-l₀)^2 + (r₁-l₀)^2 + (r₀-l₁)^2 + (r₁-l₁)^2 +
      (l₁-l₀)^2 + (r₁-r₀)^2 = 4*x^2 + 4*y^2 + 4*z^2 := by
  have energy := weak_patch_energy 1 1 1 x y z
  dsimp only at energy ⊢
  norm_num at energy
  linarith only [energy]

-- With no horizontal impedance and one open row, both the residual and capacity use u = 1.
example :
    (∀ _ : Fin 1, (2 : ℝ) * 1 +
      (∑ _ : Fin 1, (0 : ℝ)) - (2 - 1) * 1 = 1) ∧ (∑ _ : Fin 1, (1 : ℝ)) = 1 := by
  have result := reconstruct_screen_solution (ι := Fin 1) (fun _ _ => 0) 2 (by norm_num)
    (by simp) (by simp) (fun _ => True) (fun _ => 1/2) (fun _ => 1/4)
    (by simp) (by intro; norm_num [screenAction]) (by intros; norm_num)
  convert result using 1 <;> norm_num [screenAction]

-- A two-class gap of one-third cannot be obtained with an empty query prefix.
example (base : ℝ) (left right : Fin 1 → ℝ)
    (hLeft : ∀ j, left j ≤ base) (hRight : ∀ j, base ≤ right j)
    (hgap : ∀ j, (1/3 : ℝ) ≤ left j - right j) : False := by
  have lower := two_class_query_lower_bound 1 0 (by decide) base left right
    (fun _ _ => 0) (fun _ _ => 0)
    (by simp) (by simp) (by simp) (by simp)
    (by simpa [sub_nonpos] using hLeft)
    (by simpa [sub_nonpos] using hRight) hgap
  norm_num at lower

run_cmd
  for decl in [``weak_patch_energy, ``relative_intervals_intersect, ``paired_inverse_identity,
      ``inverse_tail_bounds, ``screen_minimum, ``reconstruct_screen_solution, ``baseline_hybrid,
      ``disjoint_projection_sum, ``two_class_query_lower_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
