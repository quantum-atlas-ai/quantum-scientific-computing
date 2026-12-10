module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.ScreenSchur
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The original two-half thin-screen network


The two copies share only the W screen edges. The left and right horizontal
edges are oriented with the entering and leaving currents respectively.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- Side, depth from the exterior, and transverse row of a grid vertex. -/
abbrev GridVertex (W L : ℕ) := Bool × (Fin (L+1) × Fin W)

/-- The three address classes are horizontal edges, vertical edges, and screen edges. -/
abbrev GridEdge (W L : ℕ) :=
  (Bool × (Fin L × Fin W)) ⊕ ((Bool × (Fin (L+1) × Fin (W-1))) ⊕ Fin W)

/-- The two endpoint depth coordinates of an interior horizontal edge. -/
@[expose] def horizontalEnds {L : ℕ} (i : Fin L) : Fin (L+1) × Fin (L+1) :=
  (⟨i, by omega⟩, ⟨i.val+1, by omega⟩)

/-- The two endpoint row coordinates of an interior vertical edge. -/
@[expose] def verticalEnds {W : ℕ} (j : Fin (W-1)) : Fin W × Fin W :=
  (⟨j, by omega⟩, ⟨j.val+1, by omega⟩)

/-- The actual oriented endpoints of every public edge address. -/
@[expose] def gridEndpoints {W L : ℕ} : GridEdge W L → GridVertex W L × GridVertex W L
  | .inl (side,i,j) =>
    let (lo,hi) := horizontalEnds i
    if side then ((true,hi,j),(true,lo,j)) else ((false,lo,j),(false,hi,j))
  | .inr (.inl (side,i,j)) =>
    let (lo,hi) := verticalEnds j
    ((side,i,lo),(side,i,hi))
  | .inr (.inr j) =>
    ((false,⟨L, by omega⟩,j),(true,⟨L, by omega⟩,j))

/-- Only the edges crossing the screen depend on the open-row mask. -/
@[expose] def gridResistance {W L : ℕ} (R : ℝ) (openRow : Fin W → Bool) :
    GridEdge W L → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr j) => if openRow j then 1 else R

/-- The high-contrast screen coefficient is loaded as a conductance. -/
@[expose] noncomputable def gridConductance {W L : ℕ} (R : ℝ) (openRow : Fin W → Bool)
    (e : GridEdge W L) : ℝ := (gridResistance R openRow e)⁻¹

/-- The resistance convention assigns unit conductance to open edges and
inverse contrast to the closed edges of the actual screen. -/
theorem grid_screen_conductance {W L : ℕ} (R : ℝ) (openRow : Fin W → Bool) (j : Fin W) :
    gridConductance R openRow (.inr (.inr j) : GridEdge W L) =
      if openRow j then 1 else 1 / R := by
  cases hj : openRow j <;> simp [gridConductance, gridResistance, hj, one_div]

/-- A vertex divergence counts each edge positively where its current leaves. -/
@[expose] noncomputable def gridDivergence {W L : ℕ} (flow : GridEdge W L → ℝ)
    (v : GridVertex W L) : ℝ :=
  ∑ e, ((if (gridEndpoints e).1 = v then flow e else 0) -
    (if (gridEndpoints e).2 = v then flow e else 0))

/-- The full original grid has the expected cut: summing divergences on the
left half cancels each interior edge and leaves each crossing exactly once. -/
theorem grid_screen_cut {W L : ℕ} (flow : GridEdge W L → ℝ) :
    (∑ v : Fin (L+1) × Fin W, gridDivergence flow (false,v)) =
      ∑ j : Fin W, flow (.inr (.inr j)) := by
  unfold gridDivergence
  rw [Finset.sum_comm]
  have leftSum (v : GridVertex W L) (t : ℝ) :
      (∑ w : Fin (L+1) × Fin W, if v = (false,w) then t else 0) =
        if v.1 = false then t else 0 := by
    rcases v with ⟨side,v⟩
    cases side
    · simp only [Prod.mk.injEq, true_and, ite_true]
      simp
    · simp
  simp only [Finset.sum_sub_distrib, leftSum, Fintype.sum_sum_type]
  have horizontal (h : Bool × (Fin L × Fin W)) :
      ((gridEndpoints (.inl h : GridEdge W L)).1).1 =
        ((gridEndpoints (.inl h : GridEdge W L)).2).1 := by
    rcases h with ⟨side,i,j⟩
    cases side <;> rfl
  simp only [horizontal]
  simp only [gridEndpoints, Bool.true_eq_false, ite_false, ite_true, Finset.sum_const_zero,
    add_zero]
  let A := (∑ e : Bool × (Fin L × Fin W),
    if (gridEndpoints (.inl e : GridEdge W L)).2.1 = false then flow (.inl e) else 0) +
    ∑ e : Bool × (Fin (L+1) × Fin (W-1)),
      if e.1 = false then flow (.inr (.inl e)) else 0
  let B := ∑ j : Fin W, flow (.inr (.inr j))
  change (_ + (_ + B)) - A = B
  rw [← add_assoc]
  exact add_sub_cancel_left A B

/-- When the left boundary injects one unit, the actual screen profile has
unit mass, regardless of the distribution of the other vertex divergences. -/
theorem grid_unit_screen_flow {W L : ℕ} (flow : GridEdge W L → ℝ)
    (leftBoundary : ∑ v : Fin (L+1) × Fin W, gridDivergence flow (false,v) = 1) :
    (∑ j : Fin W, flow (.inr (.inr j))) = 1 :=
  (grid_screen_cut flow).symm.trans leftBoundary

/-- Thomson's energy on the full finite grid, using the raw edge coefficients. -/
@[expose] noncomputable def gridEnergy {W L : ℕ} (R : ℝ) (openRow : Fin W → Bool)
    (flow : GridEdge W L → ℝ) : ℝ := ∑ e, gridResistance R openRow e * (flow e)^2

/-- The resistance energy separates into the two half-grid energies and the
actual screen flows. This identity holds for all flow vectors before minimizing. -/
theorem grid_energy_split {W L : ℕ} (R : ℝ) (openRow : Fin W → Bool)
    (flow : GridEdge W L → ℝ) :
    gridEnergy R openRow flow =
      (∑ e : Bool × (Fin L × Fin W), (flow (.inl e))^2) +
      (∑ e : Bool × (Fin (L+1) × Fin (W-1)), (flow (.inr (.inl e)))^2) +
      (∑ j : Fin W, (if openRow j then 1 else R) * (flow (.inr (.inr j)))^2) := by
  simp only [gridEnergy, Fintype.sum_sum_type, gridResistance, one_mul]
  ring

/-- At finite contrast the closed-screen component of the energy vanishes
when the current is supported on physically open rows. -/
theorem grid_screen_no_leakage {W : ℕ} (R : ℝ) (openRow : Fin W → Bool) (f : Fin W → ℝ)
    (hs : ∀ j, openRow j = false → f j = 0) :
    (∑ j, (if openRow j then 1 else R) * (f j)^2) = ∑ j, (f j)^2 := by
  apply Finset.sum_congr rfl
  intro j _
  cases hj : openRow j
  · simp [hs j hj]
  · simp

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
