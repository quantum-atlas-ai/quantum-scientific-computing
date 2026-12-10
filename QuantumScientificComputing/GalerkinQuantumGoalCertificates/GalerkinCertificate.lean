module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Tactic.Linarith

/-!

# Galerkin goal and directional error identities

The algebraic identities follow from the primal, adjoint, and directional weak
equations on a real module and its discrete submodule.
-/

public section

set_option autoImplicit false

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Galerkin orthogonality turns the goal gap into the product of two errors. -/
theorem goal_gap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] ℝ)
    (u uh z zh : E) (hzh : zh ∈ V)
    (dual : ∀ v, a v z = J v)
    (primal : ∀ v ∈ V, a u v = a uh v) :
    J u - J uh = a (u - uh) (z - zh) := by
  simp only [map_sub, LinearMap.sub_apply]
  linarith only [dual u, dual uh, primal zh hzh]

/-- The coupled primal and dual tangent equations imply the three-product error identity. -/
theorem tangent_gap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (a b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J p : E →ₗ[ℝ] ℝ)
    (u uh z zh t th w wh : E) (hzh : zh ∈ V) (hwh : wh ∈ V)
    (dual : ∀ v, a v z = J v)
    (primal : ∀ v ∈ V, a u v = a uh v)
    (tanPrimal : ∀ v, a t v = p v - b u v)
    (tanPrimalH : ∀ v ∈ V, a th v = p v - b uh v)
    (tanDual : ∀ v, a v w = -b v z) :
    J t - J th =
      b (u - uh) (z - zh) + a (u - uh) (w - wh) + a (t - th) (z - zh) := by
  simp only [map_sub, LinearMap.sub_apply]
  linarith only [dual t, dual th, primal wh hwh, tanPrimal zh, tanPrimalH zh hzh,
    tanDual u, tanDual uh]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
