module

public import QuantumScientificComputing.WetDryQuantumInverseScale.FiniteResponse
public import QuantumScientificComputing.WetDryQuantumInverseScale.SharpSearch
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!

The cubic single-bridge update and the readout window from the odd-space linear solve.
The cylinder spectrum and finite-precision oracle implementation supply separate inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CubicReadout

noncomputable section

open scoped BigOperators

/-- A binary height change on a dry-dry edge increases its cubic weight by one eighth. -/
theorem changed_edge : cubicMobility 1 0 - cubicMobility 0 0 = 1 / 8 := by
  norm_num [cubicMobility]

/-- The bilinear change in energy from updating a dry center on its four incident edges. -/
def starForm (n : ℝ) (u v : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 4, (cubicMobility 1 0 - cubicMobility 0 0) *
    (n * (u i.succ - u 0)) * (n * (v i.succ - v 0))

/-- On odd potentials, the four actual star edges give one contact outer product. -/
theorem odd_star (n l r : ℝ) (u v : Fin 5 → ℝ)
    (hu : u = ![0, l, -l, 0, 0]) (hv : v = ![0, r, -r, 0, 0]) :
    starForm n u v = (n * (u 1 - u 2)) * (n * (v 1 - v 2)) / 16 := by
  subst u
  subst v
  simp [starForm, Fin.sum_univ_succ, changed_edge]
  ring

/-- The scalar resolvent equation gives a nonnegative drop once the rank-one coefficient is positive. -/
theorem rank_one_drop (τ a f y J0 J1 : ℝ) (ht : 0 ≤ τ) (ha : 0 ≤ a)
    (hy : (16 + τ * a) * y = 16 * f) (hj : J1 = J0 - (τ / 16) * f * y) :
    J0 - J1 = τ * f ^ 2 / (16 + τ * a) := by
  have hd : 0 < 16 + τ * a := by positivity
  have hy' : y = (16 * f) / (16 + τ * a) :=
    (eq_div_iff (ne_of_gt hd)).2 (by simpa [mul_comm] using hy)
  rw [hj, hy']
  ring

/-- The two returned absolute-error windows lie on opposite sides of the physical midpoint. -/
theorem physical_windows (τ a f y J0 J1 H δ x0 x1 : ℝ)
    (ht : 0 < τ) (ha : 0 ≤ a) (hH : 0 ≤ H) (hf : 1/16 ≤ f)
    (hd : 16 + τ * a ≤ 8200 * (τ + H))
    (hy : (16 + τ * a) * y = 16 * f) (hj : J1 = J0 - (τ / 16) * f * y)
    (hδ : 2 * δ < (τ / (τ + H)) / 2^22)
    (hx0 : |x0 - J0| ≤ δ) (hx1 : |x1 - J1| ≤ δ) :
    x1 < (J0 + J1) / 2 ∧ (J0 + J1) / 2 < x0 := by
  have hden : 0 < 16 + τ * a := by positivity
  have hs : 0 < τ + H := by linarith
  have hf2 : (1/256 : ℝ) ≤ f^2 := by nlinarith [sq_nonneg (f - 1/16)]
  have hprod : (16 + τ*a) * (τ / (τ + H) / 2^22) ≤ τ * f^2 := by
    calc
      _ ≤ (8200 * (τ + H)) * (τ / (τ + H) / 2^22) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (8200 / 2^22) * τ := by field_simp
      _ ≤ τ * f^2 := by nlinarith [mul_le_mul_of_nonneg_left hf2 ht.le]
  have hgap : (τ / (τ + H)) / 2^22 ≤ J0 - J1 := by
    rw [rank_one_drop τ a f y J0 J1 ht.le ha hy hj]
    exact (le_div_iff₀ hden).2 (by simpa [mul_comm] using hprod)
  have hp0 := (abs_le.mp hx0).1
  have hp1 := (abs_le.mp hx1).2
  constructor <;> linarith

/-- The explicit Dirichlet parabola creates unit Laplacian forcing on the wet column. -/
theorem contact_normal (n L i : ℝ) (hn : n ≠ 0) :
    let v : ℝ → ℝ := fun j => j * (L + 1 - j) / (2 * n^2)
    n^2 * (2 * v i - v (i - 1) - v (i + 1)) = 1 := by
  dsimp
  field_simp
  ring

/-- The cylinder point-contact bound is obtained by summing the certified frequency shells. -/
theorem contact_shell_sum (n : ℝ) (hn : 0 < n) (m : ℕ) (shell : ℕ → ℝ)
    (h : ∀ i ∈ Finset.range m, shell i ≤ 3 / (n^2 * ((i : ℝ) + 1))) :
    (∑ i ∈ Finset.range m, shell i) ≤ 3 / n^2 * ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    shell i ≤ 3 / (n^2 * ((i : ℝ) + 1)) := h i hi
    _ = _ := by field_simp

/-- The odd component of a potential with respect to a reflection. -/
def oddPart {V : Type*} (R : V → V) (u : V → ℝ) (p : V) : ℝ :=
  (u p - u (R p)) / 2

/-- The reflected projection is odd and fixes all already-odd potentials. -/
theorem odd_projection {V : Type*} (R : V → V) (hR : Function.Involutive R) (u : V → ℝ)
    (p : V) :
    oddPart R u (R p) = -oddPart R u p ∧ oddPart R (oddPart R u) p = oddPart R u p := by
  simp only [oddPart, hR p]
  constructor <;> ring

/-- Applying the base inverse and two linear observations to the raw rank-one equation. -/
theorem rank_one_equations {E : Type*} [AddCommGroup E] [Module ℝ E]
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (b d x : E) (τ : ℝ) (hInv : Function.LeftInverse inv base)
    (hReciprocal : observe (inv d) = contact (inv b))
    (input : base x + (τ/16 * contact x) • d = b) :
    (16 + τ * contact (inv d)) * contact x = 16 * contact (inv b) ∧
    observe x = observe (inv b) - (τ/16) * contact (inv b) * contact x := by
  have h := congrArg inv input
  simp only [map_add, map_smul, hInv x] at h
  have a := congrArg contact h
  have f := congrArg observe h
  simp only [map_add, map_smul, smul_eq_mul] at a f
  rw [hReciprocal] at f
  constructor
  · nlinarith only [a]
  · nlinarith only [f]

/-- Changing one binary vertex exposes only the two endpoints of a queried edge. -/
theorem endpoint_visibility {V : Type*} [DecidableEq V] (h : V → ℝ) (p q mark : V)
    (np : p ≠ mark) (nq : q ≠ mark) :
    cubicMobility (if p = mark then 1 else h p) (if q = mark then 1 else h q) =
      cubicMobility (h p) (h q) := by
  simp [np, nq]

/-- The perturbed weak solve and contact bound separate both physical readout windows. -/
theorem physical_windows_of_solve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (b d x : E) (τ H δ x0 x1 : ℝ)
    (hInv : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (solve : base x + (τ / 16 * contact x) • d = b)
    (ht : 0 < τ) (ha : 0 ≤ contact (inv d)) (hH : 0 ≤ H)
    (hf : 1 / 16 ≤ contact (inv b))
    (hd : 16 + τ * contact (inv d) ≤ 8200 * (τ + H))
    (hδ : 2 * δ < (τ / (τ + H)) / 2^22)
    (hx0 : |x0 - observe (inv b)| ≤ δ) (hx1 : |x1 - observe x| ≤ δ) :
    x1 < (observe (inv b) + observe x) / 2 ∧
      (observe (inv b) + observe x) / 2 < x0 := by
  obtain ⟨contactEq, readoutEq⟩ :=
    rank_one_equations base inv contact observe b d x τ hInv reciprocal solve
  exact physical_windows τ (contact (inv d)) (contact (inv b)) (contact x)
    (observe (inv b)) (observe x) H δ x0 x1 ht ha hH hf hd contactEq readoutEq hδ hx0 hx1

/-- On the odd space the original cubic star weak equation yields the two separated physical readouts. -/
theorem physical_windows_of_cubic_star {E : Type*} [AddCommGroup E] [Module ℝ E]
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (atStar : E → Fin 5 → ℝ)
    (b d x : E) (n τ H δ x0 x1 : ℝ)
    (hInv : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (nondegenerate : Function.Injective pair)
    (odd : ∀ v, atStar v = ![0, atStar v 1, -atStar v 1, 0, 0])
    (hcontact : ∀ v, contact v = n * (atStar v 1 - atStar v 2))
    (hdir : ∀ v, pair d v = contact v)
    (weak : ∀ v, pair (base x) v + τ * starForm n (atStar x) (atStar v) = pair b v)
    (ht : 0 < τ) (ha : 0 ≤ contact (inv d)) (hH : 0 ≤ H)
    (hf : 1 / 16 ≤ contact (inv b))
    (hd : 16 + τ * contact (inv d) ≤ 8200 * (τ + H))
    (hδ : 2 * δ < (τ / (τ + H)) / 2^22)
    (hx0 : |x0 - observe (inv b)| ≤ δ) (hx1 : |x1 - observe x| ≤ δ) :
    x1 < (observe (inv b) + observe x) / 2 ∧
      (observe (inv b) + observe x) / 2 < x0 := by
  have solve : base x + (τ / 16 * contact x) • d = b := by
    apply nondegenerate
    apply LinearMap.ext
    intro v
    have energy := odd_star n (atStar x 1) (atStar v 1) (atStar x) (atStar v) (odd x) (odd v)
    rw [← hcontact x, ← hcontact v] at energy
    have original := weak v
    rw [energy] at original
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hdir]
    nlinarith only [original]
  exact physical_windows_of_solve base inv contact observe b d x τ H δ x0 x1 hInv
    reciprocal solve ht ha hH hf hd hδ hx0 hx1

/-- Each raw edge exposes only its endpoints, so the finite-seed decision rule needs
at least a quarter as many queries as there are possible singleton marks. -/
theorem edge_query_lower_bound {V A S : Type} [DecidableEq V] [Fintype V] [Fintype S]
    (left right : A → V) (trees : S → QueryTree A)
    (weight : S → ℝ) (q : ℕ)
    (depth : ∀ s, (trees s).depth ≤ q)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance (fun a => {left a, right a}) trees weight none ≤ 1 / 3)
    (hit : ∀ mark, 2 / 3 ≤
      QueryTree.acceptance (fun a => {left a, right a}) trees weight (some mark)) :
    Fintype.card V ≤ 4 * q := by
  have visible (a : A) : ({left a, right a} : Finset V).card ≤ 2 := by
    calc
      _ ≤ ({right a} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have lower := QueryTree.sharp_randomized_lower_bound _ trees weight 2 q
    visible depth nonneg total empty hit
  omega

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CubicReadout
