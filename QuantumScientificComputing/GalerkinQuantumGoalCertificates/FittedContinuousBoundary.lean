module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.EnrichedEnergy
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedRealNodes

/-!
# Continuous weak forms and their actual fitted discretizations


The continuous analytic boundary describes the energy space and the
approximation of its four weak solutions. All restrictions to the fitted
space are identities proved using the cell integrals and the original
material and load words.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

@[expose] noncomputable def galFittedCellIntegral {M : ℕ} (c : Fin M × Fin M) :
    (ℝ → ℝ → ℝ) → ℝ :=
  let Δ := (1 : ℝ) / M
  let x := c.1.val * Δ
  let y := c.2.val * Δ
  tensorCellIntegral x (x + Δ) y (y + Δ)

@[expose] noncomputable def galFittedLoadIntegral {M : ℕ} (g : Fin M → ℝ)
    (value : (Fin M × Fin M) → ℝ → ℝ → ℝ) : ℝ :=
  ∑ c, g c.1 * galFittedCellIntegral c (fun x y => galLoadProfile y * value c x y)

/-- A weighted Sobolev realization of the physical forms. The value and
weak gradients restricted to the lifted basis are its Q1 functions and
derivatives on every cell. The Hilbert norm is the base energy norm. -/
structure GalContinuousBoundary (M : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : Fin M × Fin M → ℝ) (g p : Fin M → ℝ) where
  lift : (FittedInterior M → ℝ) →ₗ[ℝ] E
  value : E → (Fin M × Fin M) → ℝ → ℝ → ℝ
  dx : E → (Fin M × Fin M) → ℝ → ℝ → ℝ
  dy : E → (Fin M × Fin M) → ℝ → ℝ → ℝ
  dx_sub : ∀ u v c x y, dx (u-v) c x y = dx u c x y - dx v c x y
  dy_sub : ∀ u v c x y, dy (u-v) c x y = dy u c x y - dy v c x y
  base : E →L[ℝ] E →L[ℝ] ℝ
  direction : E →L[ℝ] E →L[ℝ] ℝ
  source : E →L[ℝ] ℝ
  observation : E →L[ℝ] ℝ
  tangentSource : E →L[ℝ] ℝ
  lift_value : ∀ u c x y, value (lift u) c x y =
    enrichedCellInterpolant (fittedDirichletExtend M u) c x y
  lift_dx : ∀ u c x y, dx (lift u) c x y =
    deriv (fun t => enrichedCellInterpolant (fittedDirichletExtend M u) c t y) x
  lift_dy : ∀ u c x y, dy (lift u) c x y =
    deriv (fun t => enrichedCellInterpolant (fittedDirichletExtend M u) c x t) y
  base_physical : ∀ u v, base u v = ∑ c,
    (galFittedCellIntegral c (fun x y => dx u c x y * dx v c x y) +
      a c * galFittedCellIntegral c (fun x y => dy u c x y * dy v c x y))
  direction_physical : ∀ u v, direction u v = ∑ c,
    b c * galFittedCellIntegral c (fun x y => dy u c x y * dy v c x y)
  source_physical : ∀ u, source u = galFittedLoadIntegral g (value u)
  observation_physical : ∀ u, observation u =
    galFittedLoadIntegral (galObservationField M) (value u)
  tangentSource_physical : ∀ u, tangentSource u = galFittedLoadIntegral p (value u)
  energy : ∀ (u v : E), base u v = inner ℝ u v
  direction_bound : ∀ (u v : E), abs (direction u v) ≤ 2 * ‖u‖ * ‖v‖

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b : Fin M × Fin M → ℝ} {g p : Fin M → ℝ}

theorem GalContinuousBoundary.base_symmetric (C : GalContinuousBoundary M E a b g p)
    (u v : E) : C.base u v = C.base v u := by
  rw [C.energy, C.energy, real_inner_comm]

theorem GalContinuousBoundary.direction_symmetric (C : GalContinuousBoundary M E a b g p)
    (u v : E) : C.direction u v = C.direction v u := by
  simp only [C.direction_physical]
  exact Finset.sum_congr rfl fun c _ => by
    congr 2
    funext x y
    exact mul_comm _ _

theorem GalContinuousBoundary.coercive (C : GalContinuousBoundary M E a b g p) :
    IsCoercive C.base := by
  refine ⟨1, one_pos, fun x => ?_⟩
  rw [C.energy, real_inner_self_eq_norm_sq, one_mul, pow_two]

private theorem nodal_decompose (v : FittedInterior M → ℝ) :
    (∑ i, v i • Pi.single i 1) = v := by
  ext i
  simp [Pi.single_apply, mul_ite]

theorem GalContinuousBoundary.lift_base (C : GalContinuousBoundary M E a b g p)
    (u v : FittedInterior M → ℝ) :
    C.base (C.lift u) (C.lift v) = ∑ i, v i * fittedStiffness a u i := by
  rw [C.base_physical, fitted_stiffness_pair, fittedForm_symmetric,
    fitted_form_derivative_energy]
  simp only [C.lift_dx, C.lift_dy, galFittedCellIntegral]

theorem GalContinuousBoundary.lift_direction (C : GalContinuousBoundary M E a b g p)
    (u v : FittedInterior M → ℝ) :
    C.direction (C.lift u) (C.lift v) = ∑ i, v i * fittedDirection b u i := by
  simp only [C.direction_physical, C.lift_dy, fittedDirection, LinearMap.sub_apply,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, fitted_stiffness_pair,
    fitted_form_derivative_energy, galFittedCellIntegral, zero_mul, add_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by
    rw [add_sub_cancel_left]
    congr 2
    funext x y
    exact mul_comm _ _

theorem GalContinuousBoundary.lift_load (C : GalContinuousBoundary M E a b g p)
    (F : E →L[ℝ] ℝ) (f : Fin M → ℝ)
    (physical : ∀ u, F u = galFittedLoadIntegral f (C.value u))
    (v : FittedInterior M → ℝ) : F (C.lift v) = ∑ i, v i * galRealLoad f i := by
  have basis (i : FittedInterior M) : F (C.lift (Pi.single i 1)) = galRealLoad f i := by
    rw [physical]
    simp only [galFittedLoadIntegral, C.lift_value, galRealLoad, galFittedLoadColumn,
      Complex.ofReal_re, galFittedCellIntegral]
  simpa only [map_sum, map_smul, smul_eq_mul, basis] using
    (congrArg (fun u => F (C.lift u)) (nodal_decompose v)).symm

/-- The fitted representative is unique as a nodal field. -/
theorem GalContinuousBoundary.lift_injective (C : GalContinuousBoundary M E a b g p)
    (ha : ∀ c, 0 ≤ a c) : Function.Injective C.lift := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  have hz : C.lift v = 0 := LinearMap.mem_ker.mp hv
  apply fitted_dirichlet_energy_zero a ha
  rw [← fitted_stiffness_pair, ← C.lift_base, hz, map_zero]

/-- Every exact solution has a Ritz point in the same fitted Q1 space. -/
theorem GalContinuousBoundary.ritz (C : GalContinuousBoundary M E a b g p)
    (ha : ∀ c, 0 ≤ a c) (u : E) :
    ∃ w : FittedInterior M → ℝ, ∀ y ∈ LinearMap.range C.lift,
      C.base u y = C.base (C.lift w) y := by
  obtain ⟨w, hw⟩ := (fitted_stiffness_bijective a ha).2
    (fun i => C.base u (C.lift (Pi.single i 1)))
  refine ⟨w, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [C.lift_base, hw]
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (congrArg (fun v => C.base u (C.lift v)) (nodal_decompose y)).symm

/-- The four weak equations impose the physical source, adjoint observation,
and the two derivative right hand sides simultaneously. -/
@[expose] def GalContinuousWeak (C : GalContinuousBoundary M E a b g p)
    (u z t w : E) : Prop :=
  ∀ v, C.base u v = C.source v ∧ C.base v z = C.observation v ∧
    C.base t v = C.tangentSource v - C.direction u v ∧
    C.base v w = -C.direction v z

theorem GalContinuousBoundary.weak_exists [CompleteSpace E]
    (C : GalContinuousBoundary M E a b g p) : ∃ u z t w, GalContinuousWeak C u z t w :=
  four_weak_solutions C.base C.direction C.coercive C.base_symmetric C.direction_symmetric
    C.source C.observation C.tangentSource

/-- The affine family of physical forms is uniformly coercive for the
promised perturbation window. -/
theorem GalContinuousBoundary.perturbed_coercive (C : GalContinuousBoundary M E a b g p)
    (s : ℝ) (hs : |s| ≤ 1/4) : IsCoercive (C.base + s • C.direction) := by
  refine ⟨1/2, by norm_num, fun x => ?_⟩
  change (1/2 : ℝ)*‖x‖*‖x‖ ≤ C.base x x + s*C.direction x x
  rw [C.energy, real_inner_self_eq_norm_sq]
  have bnd : |s*C.direction x x| ≤ (1/4)*(2*‖x‖*‖x‖) := by
    rw [abs_mul]
    exact mul_le_mul hs (C.direction_bound x x) (abs_nonneg _) (by norm_num)
  nlinarith [(abs_le.mp bnd).1]

set_option maxHeartbeats 1000000 in
/-- In the same material family, the tangent weak solution is the
first-order term of the actual perturbed solve. The quadratic remainder
controls the derivative of the physical observation. -/
theorem GalContinuousBoundary.directional_remainder [CompleteSpace E]
    (C : GalContinuousBoundary M E a b g p) (u z t w : E)
    (weak : GalContinuousWeak C u z t w) (s : ℝ) (hs : |s| ≤ 1/4) :
    ∃ us : E, (∀ v, C.base us v + s*C.direction us v =
      C.source v + s*C.tangentSource v) ∧
    |C.observation us - C.observation u - s*C.observation t| ≤
      4*‖C.observation‖*‖t‖*s^2 := by
  let A := C.base + s • C.direction
  have coercive := C.perturbed_coercive s hs
  obtain ⟨us,solves⟩ := QuantumScientificComputing.GalerkinQuantumGoalCertificates.weak_exists
    A coercive (C.source + s • C.tangentSource)
  have sol (v : E) : C.base us v + s*C.direction us v = C.source v + s*C.tangentSource v := solves v
  let e := us-u-s • t
  have residual (v : E) : A e v = -s^2*C.direction t v := by
    change C.base e v + s*C.direction e v = _
    simp only [e, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [(weak v).1, (weak v).2.2.1]
    linarith only [sol v]
  have ene : (1/2 : ℝ)*‖e‖*‖e‖ ≤ A e e := by
    change (1/2 : ℝ)*‖e‖*‖e‖ ≤ C.base e e + s*C.direction e e
    rw [C.energy, real_inner_self_eq_norm_sq]
    have bnd := mul_le_mul hs (C.direction_bound e e) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at bnd
    nlinarith [(abs_le.mp bnd).1]
  have bound : ‖e‖ ≤ 4*‖t‖*s^2 := by
    by_cases he : ‖e‖ = 0
    · rw [he]
      positivity
    · have positive : 0 < ‖e‖ := (norm_nonneg e).lt_of_ne' he
      rw [residual] at ene
      have bnd := (neg_le_abs (C.direction t e)).trans (C.direction_bound t e)
      have mul := mul_le_mul_of_nonneg_left bnd (sq_nonneg s)
      apply (mul_le_mul_iff_of_pos_right positive).mp
      nlinarith only [ene, mul]
  refine ⟨us,sol,?_⟩
  have out : C.observation us - C.observation u - s*C.observation t = C.observation e := by
    simp only [e, map_sub, map_smul, smul_eq_mul]
  rw [out, ← Real.norm_eq_abs]
  exact (C.observation.le_opNorm e).trans
    ((mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq (by ring))

/-- Analytic input, stated on the solutions of the exact continuous forms.
The rate bounds best approximation in the weighted Sobolev norm by the
lifted zero-trace Q1 space. The hypothesis supplies no Ritz error or goal
error and cannot choose a separate solution for a readout instance. -/
@[expose] def GalFittedRegularity (C : GalContinuousBoundary M E a b g p) (η : ℝ) : Prop :=
  ∀ u z t w, GalContinuousWeak C u z t w →
    (∃ v, ‖u - C.lift v‖ ≤ 510 * η) ∧
    (∃ v, ‖z - C.lift v‖ ≤ 510 * η) ∧
    (∃ v, ‖t - C.lift v‖ ≤ 510 * η) ∧
    (∃ v, ‖w - C.lift v‖ ≤ 510 * η)

private def continuousBilinToLinear
    (A : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (A u).toLinearMap
  map_add' u v := by ext y; simp
  map_smul' r u := by ext y; simp

set_option maxHeartbeats 2000000 in
/-- The actual word-derived nodal fields are the Galerkin solutions of the
physical forms. Their energy and goal bounds follow from best approximation
in the fitted space. -/
theorem gal_fitted_physical_energy (N r B : ℕ) (hr : 0 < r) (seed : Fin N)
    (table : Fin N → GalMaterialBit B → Bool) (promise : GalRawMaterialPromise table)
    (g p : Fin (N*r) → ℝ)
    (C : GalContinuousBoundary (N*r) E (fittedTableCoefficient N r B hr false table)
      (fittedTableDirection N r B hr table) g p)
    (h η : ℝ) (hη : 0 ≤ η) (mesh : η ≤ h) (reg : GalFittedRegularity C η)
    (u z t w : E) (weak : GalContinuousWeak C u z t w) :
    let nodes := galRealNodes N r B hr seed table g p
    let targets := galFittedTargets N r B hr seed table g p
    ‖u - C.lift nodes.primal‖ ≤ 600 * h ∧ ‖z - C.lift nodes.adjoint‖ ≤ 600 * h ∧
    ‖t - C.lift nodes.tangent‖ ≤ 1800 * h ∧ ‖w - C.lift nodes.adjointTangent‖ ≤ 1800 * h ∧
    |C.observation u - targets.1| ≤ 360000 * h ^ 2 ∧
    |C.observation t - targets.2| ≤ 2880000 * h ^ 2 := by
  let nodes := galRealNodes N r B hr seed table g p
  let U := C.lift nodes.primal
  let Z := C.lift nodes.adjoint
  let T := C.lift nodes.tangent
  let W := C.lift nodes.adjointTangent
  let V := LinearMap.range C.lift
  let A := continuousBilinToLinear C.base
  let D := continuousBilinToLinear C.direction
  have mem (v : FittedInterior (N*r) → ℝ) : C.lift v ∈ V := ⟨v, rfl⟩
  obtain ⟨pr, ad, ta, da⟩ := gal_real_nodes_equations N r B hr seed table promise g p
  change fittedStiffness _ nodes.primal = _ at pr
  change fittedStiffness _ nodes.adjoint = _ at ad
  change fittedStiffness _ nodes.tangent = _ at ta
  change fittedStiffness _ nodes.adjointTangent = _ at da
  have source (v : V) : C.base U v = C.source v := by
    obtain ⟨y, e⟩ := v.property
    rw [← e, C.lift_base, pr, C.lift_load C.source g C.source_physical]
  have adjoint (v : V) : C.base Z v = C.observation v := by
    obtain ⟨y, e⟩ := v.property
    rw [← e, C.lift_base, ad, C.lift_load C.observation _ C.observation_physical]
  have tangent (v : V) : C.base T v = C.tangentSource v - C.direction U v := by
    obtain ⟨y, e⟩ := v.property
    rw [← e, C.lift_base, ta, C.lift_load C.tangentSource p C.tangentSource_physical,
      C.lift_direction]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, nodes]
  have adjointTangent (v : V) : C.base W v = -C.direction Z v := by
    obtain ⟨y, e⟩ := v.property
    rw [← e, C.lift_base, da, C.lift_direction]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, nodes]
  have ru (y : E) (hy : y ∈ V) : A u y = A U y :=
    ((weak y).1).trans (source ⟨y, hy⟩).symm
  have rz (y : E) (hy : y ∈ V) : A z y = A Z y := by
    change C.base z y = C.base Z y
    rw [C.base_symmetric z y, (weak y).2.1, adjoint ⟨y,hy⟩]
  have dt (y : E) (hy : y ∈ V) : A t y - A T y = -D (u-U) y := by
    change C.base t y - C.base T y = -C.direction (u-U) y
    rw [(weak y).2.2.1, tangent ⟨y,hy⟩]
    simp only [map_sub, sub_apply]
    ring
  have dw (y : E) (hy : y ∈ V) : A w y - A W y = -D (z-Z) y := by
    change C.base w y - C.base W y = -C.direction (z-Z) y
    rw [C.base_symmetric w y, (weak y).2.2.2, adjointTangent ⟨y,hy⟩,
      C.direction_symmetric y z]
    simp only [map_sub, sub_apply]
    ring
  have hac := gal_raw_base_nonnegative N r B hr table promise
  obtain ⟨tR, htR⟩ := C.ritz hac t
  obtain ⟨wR, hwR⟩ := C.ritz hac w
  obtain ⟨⟨vu, hu⟩, ⟨vz, hz⟩, ⟨vt, ht⟩, ⟨vw, hw⟩⟩ := reg u z t w weak
  have energy (x : E) : A x x = ‖x‖ ^ 2 := by
    change C.base x x = _
    rw [C.energy, real_inner_self_eq_norm_sq]
  obtain ⟨eu, et⟩ := enriched_primal_tangent_energy V A D energy C.base_symmetric
    C.direction_bound u U t T (C.lift tR) (C.lift vu) (C.lift vt)
    (mem _) (mem _) (mem _) (mem _) (mem _) ru htR dt h η hη mesh hu ht
  obtain ⟨ez, ew⟩ := enriched_primal_tangent_energy V A D energy C.base_symmetric
    C.direction_bound z Z w W (C.lift wR) (C.lift vz) (C.lift vw)
    (mem _) (mem _) (mem _) (mem _) (mem _) rz hwR dw h η hη mesh hz hw
  have base (x y : E) : |A x y| ≤ ‖x‖ * ‖y‖ := by
    change |C.base x y| ≤ _
    rw [C.energy]
    exact abs_real_inner_le_norm _ _
  have gap := enriched_goal_remainders V A D C.observation.toLinearMap
    C.tangentSource.toLinearMap u U z Z t T w W (mem _) (mem _)
    (fun v => (weak v).2.1) ru (fun v => (weak v).2.2.1) (fun v hv => tangent ⟨v,hv⟩)
    (fun v => (weak v).2.2.2) base C.direction_bound h (hη.trans mesh) eu ez et ew
  change |C.observation u - C.observation (C.lift nodes.primal)| ≤ _ ∧
    |C.observation t - C.observation (C.lift nodes.tangent)| ≤ _ at gap
  rw [C.lift_load C.observation _ C.observation_physical,
    C.lift_load C.observation _ C.observation_physical] at gap
  exact ⟨eu, ez, et, ew, gap⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
