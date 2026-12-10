module

import QuantumScientificComputing.WetDryQuantumInverseScale.CubicReadout
import QuantumScientificComputing.WetDryQuantumInverseScale.FiniteResponse
import QuantumScientificComputing.WetDryQuantumInverseScale.SharpSearch
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.WetDryQuantumInverseScale
open scoped BigOperators

/-- The odd restriction of the cubic star weak equation separates both rounded readouts. -/
theorem cubicPhysicalReadout {E : Type*} [AddCommGroup E] [Module ℝ E]
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (atStar : E → Fin 5 → ℝ)
    (b d x : E) (n τ H δ x0 x1 : ℝ)
    (hInv : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (nondegenerate : Function.Injective pair)
    (odd : ∀ v, atStar v = ![0, atStar v 1, -atStar v 1, 0, 0])
    (hcontact : ∀ v, contact v = n * (atStar v 1 - atStar v 2))
    (hdir : ∀ v, pair d v = contact v)
    (weak : ∀ v, pair (base x) v + τ * CubicReadout.starForm n (atStar x) (atStar v) = pair b v)
    (ht : 0 < τ) (ha : 0 ≤ contact (inv d)) (hH : 0 ≤ H)
    (hf : 1 / 16 ≤ contact (inv b))
    (hd : 16 + τ * contact (inv d) ≤ 8200 * (τ + H))
    (hδ : 2 * δ < (τ / (τ + H)) / 2^22)
    (hx0 : |x0 - observe (inv b)| ≤ δ) (hx1 : |x1 - observe x| ≤ δ) :
    x1 < (observe (inv b) + observe x) / 2 ∧
      (observe (inv b) + observe x) / 2 < x0 :=
  CubicReadout.physical_windows_of_cubic_star base inv contact observe pair atStar b d x n τ H δ
    x0 x1 hInv reciprocal nondegenerate odd hcontact hdir weak ht ha hH hf hd hδ hx0 hx1

/-- One raw edge can couple two candidate rows, including when their labels coincide. -/
theorem cubicEdgeQueryContract {V A S : Type} [DecidableEq V] [Fintype V] [Fintype S]
    (left right : A → V) (trees : S → QueryTree A)
    (weight : S → ℝ) (q : ℕ)
    (depth : ∀ s, (trees s).depth ≤ q)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance (fun a => {left a, right a}) trees weight none ≤ 1 / 3)
    (hit : ∀ mark, 2 / 3 ≤
      QueryTree.acceptance (fun a => {left a, right a}) trees weight (some mark)) :
    Fintype.card V ≤ 4 * q :=
  CubicReadout.edge_query_lower_bound left right trees weight q depth nonneg total empty hit

-- Opposite endpoint potentials at grid scale 4 give the same star and bridge energy.
example : starEnergy 4 3 0 (-3) 0 0 2 0 (-2) 0 0 = 24 := by
  rw [cubic_star_on_odd]
  norm_num

-- A weak form with bridge weight 1/16 gives the denominator in Round 2 (B1).
example {V : Type} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b g : V →ₗ[ℝ] ℝ) (u z v : V) (τ : ℝ)
    (hτ : 0 ≤ τ) (hpos : ∀ x : V, x ≠ 0 → 0 < E x x)
    (hsymm : ∀ x y : V, E x y = E y x)
    (hu : ∀ w : V, E u w = b w) (hz : ∀ w : V, E z w = g w)
    (hv : ∀ w : V, E v w + (τ / 16) * g v * g w = b w) :
    b u - b v = τ * (g u) ^ 2 / (16 + τ * g z) := by
  rw [rank_one_response E b g u z v (τ / 16) (div_nonneg hτ (by norm_num))
    hpos hsymm hu hz hv]
  rw [div_mul_eq_mul_div₀, div_div]
  congr 1
  ring

-- The midpoint rejects an accurate empty-input output and accepts an accurate marked one.
example (o₀ o₁ : ℝ) (h₀ : |o₀ - 1| ≤ 1 / 8) (h₁ : |o₁ - 1 / 2| ≤ 1 / 8) :
    ¬ o₀ < 3 / 4 ∧ o₁ < 3 / 4 := by
  have hgap : (2 : ℝ) * (1 / 8) < 1 - 1 / 2 := by norm_num
  have hmid : ((1 : ℝ) + 1 / 2) / 2 = 3 / 4 := by norm_num
  have h₀' := (midpoint_decision (o := o₀) hgap).1 h₀
  have h₁' := (midpoint_decision (o := o₁) hgap).2 h₁
  rw [hmid] at h₀' h₁'
  exact ⟨h₀', h₁'⟩

-- In the cubic family an edge address can detect at most its two endpoint marks.
example {ι σ : Type} [Fintype σ] (m q : ℕ)
    (targets : ι → Finset (Fin (4 * m))) (trees : σ → QueryTree ι) (weight : σ → ℝ)
    (hc : ∀ a, (targets a).card ≤ 2) (hd : ∀ s, (trees s).depth ≤ q)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (hempty : QueryTree.acceptance targets trees weight none ≤ 1 / 3)
    (hmark : ∀ j, 2 / 3 ≤ QueryTree.acceptance targets trees weight (some j)) :
    m ≤ q := by
  have h := QueryTree.sharp_randomized_lower_bound targets trees weight 2 q
    hc hd hw hsum hempty hmark
  rw [Fintype.card_fin] at h
  omega

run_cmd
  for decl in [``cubic_star_on_odd, ``rank_one_response, ``midpoint_decision,
      ``QueryTree.run_eq_empty_of_not_scanned, ``QueryTree.card_scanned_le,
      ``QueryTree.sharp_randomized_lower_bound] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
