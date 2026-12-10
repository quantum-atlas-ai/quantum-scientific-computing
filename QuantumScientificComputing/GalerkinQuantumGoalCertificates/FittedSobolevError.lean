module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedContinuousBoundary
import Mathlib.Tactic.Linarith

/-!
# Interpolation of the continuous truncations on the fitted grid


The analytic estimates enter as a tail in the energy norm and a broken
Hessian bound for a truncation of each solution. The approximant is the
actual bilinear interpolant at the grid nodes. Boundary values, cell
derivatives, and conversion to the weighted energy norm are explicit.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : Fin M × Fin M → ℝ} {g p : Fin M → ℝ}

@[expose] noncomputable def galGridPoint {M : ℕ} (i : Fin (M+1)) : ℝ :=
  i.val * ((1 : ℝ) / M)

@[expose] noncomputable def galSampleInterior (M : ℕ) (f : ℝ → ℝ → ℝ) :
    FittedInterior M → ℝ :=
  fun i => f (galGridPoint i.val.1) (galGridPoint i.val.2)

/-- The grid trace is precisely the set of nodes removed from the
Dirichlet extension. -/
@[expose] def GalZeroGridTrace (M : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ i : Fin (M+1) × Fin (M+1),
    ¬(0 < i.1.val ∧ i.1.val < M ∧ 0 < i.2.val ∧ i.2.val < M) →
      f (galGridPoint i.1) (galGridPoint i.2) = 0

theorem gal_fitted_extend_sample (M : ℕ) (f : ℝ → ℝ → ℝ) (zero : GalZeroGridTrace M f) :
    fittedDirichletExtend M (galSampleInterior M f) =
      fun i => f (galGridPoint i.1) (galGridPoint i.2) := by
  funext i
  change (if hi : _ then galSampleInterior M f ⟨i,hi⟩ else 0) = _
  split_ifs with hi
  · rfl
  · exact (zero i hi).symm

/-- The four Hessian components use the broken fitted-cell norm. -/
@[expose] noncomputable def galBrokenHessian (M : ℕ) (f : ℝ → ℝ → ℝ)
    (jets : ∀ c : Fin M × Fin M,
      FittedCellJet f (c.1.val*((1 : ℝ)/M)) (c.2.val*((1 : ℝ)/M)) ((1 : ℝ)/M)) : ℝ :=
  ∑ c, (galFittedCellIntegral c (fun x y => ((jets c).dxx x y)^2) +
    galFittedCellIntegral c (fun x y => ((jets c).dxy x y)^2) +
    galFittedCellIntegral c (fun x y => ((jets c).dyx x y)^2) +
    galFittedCellIntegral c (fun x y => ((jets c).dyy x y)^2))

/-- The analytic boundary supplies a truncation of the given physical
solution in the same energy space. Its scalar representative and all
first derivatives agree with the ones used in the physical forms. -/
structure GalFittedTruncation (C : GalContinuousBoundary M E a b g p) (u : E) (η : ℝ) where
  truncated : E
  function : ℝ → ℝ → ℝ
  jets : ∀ c : Fin M × Fin M,
    FittedCellJet function (c.1.val*((1 : ℝ)/M)) (c.2.val*((1 : ℝ)/M)) ((1 : ℝ)/M)
  trace : GalZeroGridTrace M function
  value_eq : ∀ c x y, C.value truncated c x y = function x y
  dx_eq : ∀ c x y, C.dx truncated c x y = (jets c).dx x y
  dy_eq : ∀ c x y, C.dy truncated c x y = (jets c).dy x y
  tail : ‖u - truncated‖ ≤ 69 * η
  interpolation : 2 * ((1 : ℝ)/M)^2 * galBrokenHessian M function jets ≤ (441 * η)^2

private theorem fitted_cell_integral_sq_nonneg (c : Fin M × Fin M)
    (f : ℝ → ℝ → ℝ) : 0 ≤ galFittedCellIntegral c (fun x y => (f x y)^2) := by
  unfold galFittedCellIntegral tensorCellIntegral
  have h : 0 ≤ (1 : ℝ) / M := by positivity
  apply intervalIntegral.integral_nonneg (le_add_of_nonneg_right h)
  intro y _
  apply intervalIntegral.integral_nonneg (le_add_of_nonneg_right h)
  intro x _
  exact sq_nonneg _

set_option maxHeartbeats 1500000 in
/-- The global weighted energy error is obtained directly by interpolating
the truncation. The two numerical constants are the tail and interpolation
budgets, respectively. -/
theorem gal_fitted_approximation (C : GalContinuousBoundary M E a b g p)
    (hM : 0 < M) (ha : ∀ c, a c ≤ 1) (u : E) (η : ℝ) (hη : 0 ≤ η)
    (T : GalFittedTruncation C u η) :
    ‖u - C.lift (galSampleInterior M T.function)‖ ≤ 510 * η := by
  let v := galSampleInterior M T.function
  let e := T.truncated - C.lift v
  have energy : ‖e‖^2 = C.base e e := by rw [C.energy, real_inner_self_eq_norm_sq]
  have plain := enriched_tensor_global_L2 M hM T.function T.jets
  change (∑ c, (galFittedCellIntegral c (fun x y => ((T.jets c).dx x y -
    deriv (fun t => enrichedCellInterpolant (fun i => T.function
      (galGridPoint i.1) (galGridPoint i.2)) c t y) x)^2) +
    galFittedCellIntegral c (fun x y => ((T.jets c).dy x y -
      deriv (fun t => enrichedCellInterpolant (fun i => T.function
        (galGridPoint i.1) (galGridPoint i.2)) c x t) y)^2))) ≤
    2 * ((1 : ℝ)/M)^2 * galBrokenHessian M T.function T.jets at plain
  rw [← gal_fitted_extend_sample M T.function T.trace] at plain
  have comp : ‖e‖ ^ 2 ≤ (441 * η)^2 := by
    refine le_trans ?_ (plain.trans T.interpolation)
    rw [energy, C.base_physical]
    apply Finset.sum_le_sum
    intro c _
    simp only [e, v, C.dx_sub, C.dy_sub, C.lift_dx, C.lift_dy, T.dx_eq, T.dy_eq, pow_two]
    apply add_le_add_right
    apply mul_le_of_le_one_left _ (ha c)
    simpa only [pow_two] using fitted_cell_integral_sq_nonneg c
      (fun x y => (T.jets c).dy x y -
        deriv (fun t => enrichedCellInterpolant (fittedDirichletExtend M v) c x t) y)
  have interp : ‖e‖ ≤ 441 * η := by
    nlinarith [norm_nonneg e]
  have hs : u - C.lift v = (u - T.truncated) + e := by dsimp only [e]; abel
  change ‖u - C.lift v‖ ≤ _
  rw [hs]
  exact (norm_add_le _ _).trans (by linarith [T.tail, interp])

/-- Four truncations of the exact weak solutions are sufficient analytic
data for the four global fitted energy estimates. -/
@[expose] def GalFittedSpectralBoundary (C : GalContinuousBoundary M E a b g p) (η : ℝ) : Prop :=
  ∀ u z t w, GalContinuousWeak C u z t w →
    Nonempty (GalFittedTruncation C u η) ∧ Nonempty (GalFittedTruncation C z η) ∧
    Nonempty (GalFittedTruncation C t η) ∧ Nonempty (GalFittedTruncation C w η)

theorem gal_fitted_regularity_of_truncations (C : GalContinuousBoundary M E a b g p)
    (hM : 0 < M) (ha : ∀ c, a c ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (spectral : GalFittedSpectralBoundary C η) : GalFittedRegularity C η := by
  intro u z t w weak
  obtain ⟨⟨U⟩, ⟨Z⟩, ⟨T⟩, ⟨W⟩⟩ := spectral u z t w weak
  exact ⟨⟨_, gal_fitted_approximation C hM ha u η hη U⟩,
    ⟨_, gal_fitted_approximation C hM ha z η hη Z⟩,
    ⟨_, gal_fitted_approximation C hM ha t η hη T⟩,
    ⟨_, gal_fitted_approximation C hM ha w η hη W⟩⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
