module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

A reference cylinder repairs the missing vertical boundary bonds by paths of
length three. The comparison is for arbitrary potentials, before inversion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CylinderComparison

open scoped BigOperators

noncomputable section

/-- Energy of one vertical column of the periodic strip. -/
def vertical {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i : ℕ) : ℝ :=
  ∑ y, (u i (y + 1) - u i y)^2

/-- Horizontal bonds between two specified columns. -/
def horizontal {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i j : ℕ) : ℝ :=
  ∑ y, (u j y - u i y)^2

theorem vertical_nonneg {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i : ℕ) :
    0 ≤ vertical u i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem horizontal_nonneg {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i j : ℕ) :
    0 ≤ horizontal u i j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cross the boundary twice, on consecutive rows, and take one interior vertical step. -/
theorem boundary_detour {n : ℕ} [NeZero n] (u : ℕ → ZMod n → ℝ) (i j : ℕ) :
    vertical u i ≤ 6 * horizontal u i j + 3 * vertical u j := by
  have hshift :
      (∑ y : ZMod n, (u j (y + 1) - u i (y + 1))^2) = horizontal u i j := by
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun y => (u j y - u i y)^2)
  calc
    vertical u i ≤ ∑ y : ZMod n, (3 * (u j y - u i y)^2 +
        3 * (u j (y + 1) - u j y)^2 + 3 * (u j (y + 1) - u i (y + 1))^2) := by
      refine Finset.sum_le_sum fun y _ => ?_
      nlinarith only [sq_nonneg ((u j y - u i y) - (u j (y + 1) - u j y)),
        sq_nonneg ((u j y - u i y) + (u j (y + 1) - u i (y + 1))),
        sq_nonneg ((u j (y + 1) - u j y) + (u j (y + 1) - u i (y + 1)))]
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
      unfold vertical horizontal
      ring

/-- The two mixed-height bonds contribute weight one eighth. The two dry
    endpoint columns contribute no vertical bonds. Columns are numbered
    from zero through `core + 3`. -/
def wetEnergy {n : ℕ} [NeZero n] (core : ℕ) (u : ℕ → ZMod n → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (core + 2), vertical u (i + 1)) +
  (∑ i ∈ Finset.range (core + 1), horizontal u (i + 1) (i + 2)) +
  (horizontal u 0 1 + horizontal u (core + 3) (core + 2))/8

/-- Unit bonds on the same vertex set with Neumann horizontal endpoints. -/
def referenceEnergy {n : ℕ} [NeZero n] (core : ℕ) (u : ℕ → ZMod n → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (core + 2), vertical u (i + 1)) +
  (∑ i ∈ Finset.range (core + 1), horizontal u (i + 1) (i + 2)) +
  (horizontal u 0 1 + horizontal u (core + 3) (core + 2)) +
  vertical u 0 + vertical u (core + 3)

/-- Every periodic strip potential has comparable weighted and unit energies. -/
theorem cylinder_energy_comparison {n : ℕ} [NeZero n] (core : ℕ) (u : ℕ → ZMod n → ℝ) :
    wetEnergy core u ≤ referenceEnergy core u ∧
    referenceEnergy core u ≤ 56 * wetEnergy core u := by
  let V := ∑ i ∈ Finset.range (core + 2), vertical u (i + 1)
  let H := ∑ i ∈ Finset.range (core + 1), horizontal u (i + 1) (i + 2)
  let B := horizontal u 0 1 + horizontal u (core + 3) (core + 2)
  have hv : 0 ≤ V := Finset.sum_nonneg fun i _ => vertical_nonneg u (i + 1)
  have hh : 0 ≤ H := Finset.sum_nonneg fun i _ => horizontal_nonneg u (i + 1) (i + 2)
  have hb : 0 ≤ B := add_nonneg (horizontal_nonneg ..) (horizontal_nonneg ..)
  have hV : vertical u 1 + vertical u (core + 2) ≤ V := by
    have hs : ({0, core + 1} : Finset ℕ) ⊆ Finset.range (core + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have h := Finset.sum_le_sum_of_subset_of_nonneg hs
      (f := fun i => vertical u (i + 1)) (fun i _ _ => vertical_nonneg u (i + 1))
    simpa using h
  have hx := boundary_detour u 0 1
  have hy := boundary_detour u (core + 3) (core + 2)
  change V + H + B/8 ≤ V + H + B + vertical u 0 + vertical u (core + 3) ∧
    V + H + B + vertical u 0 + vertical u (core + 3) ≤ 56 * (V + H + B/8)
  constructor
  · linarith only [hb, vertical_nonneg u 0, vertical_nonneg u (core + 3)]
  · dsimp only [B] at *
    linarith only [hx, hy, hV, hv, hh]

/-- Inverting a quadratic energy comparison by testing at the rescaled
    solution. `bound` can be a Green diagonal or a mixed-load dual bound. -/
theorem wet_green_le_reference {n : ℕ} [NeZero n] (core : ℕ)
    (load : (ℕ → ZMod n → ℝ) →ₗ[ℝ] ℝ) (u : ℕ → ZMod n → ℝ) (bound : ℝ)
    (solved : wetEnergy core u = load u)
    (dual : ∀ v, 2 * load v - referenceEnergy core v ≤ bound) :
    load u ≤ 56 * bound := by
  have scale : referenceEnergy core ((1/56 : ℝ) • u) =
      (1/56 : ℝ)^2 * referenceEnergy core u := by
    have hv (i : ℕ) : vertical ((1/56 : ℝ) • u) i = (1/56 : ℝ)^2 * vertical u i := by
      unfold vertical
      rw [Finset.mul_sum]
      congr 1
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hh (i j : ℕ) :
        horizontal ((1/56 : ℝ) • u) i j = (1/56 : ℝ)^2 * horizontal u i j := by
      unfold horizontal
      rw [Finset.mul_sum]
      congr 1
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [referenceEnergy, hv, hh, ← Finset.mul_sum]
    ring
  have h := dual ((1/56 : ℝ) • u)
  rw [map_smul, smul_eq_mul, scale] at h
  have hc := (cylinder_energy_comparison core u).2
  rw [solved] at hc
  linarith only [h, hc]

open GridOracle

/-- The right-hand component inherited from the physical strip. Its first
    column has mesh coordinate one, and the two boundary columns are dry. -/
def rightProfile {n : ℕ} (u : Vertex n → ℝ) : ℕ → ZMod n → ℝ :=
  fun i y => u ((↑(i+1) : ZMod n), y)

theorem right_height {n : ℕ} [NeZero n] (hn : 32 ≤ n)
    (i : ℕ) (hi : i ≤ n/4) (y : ZMod n) :
    publicHeight (↑(i+1), y) = decide (1 ≤ i ∧ i+1 < n/4) := by
  have hv : ((↑(i+1) : ZMod n)).val = i+1 := ZMod.val_natCast_of_lt (by omega)
  have hne : ((↑(i+1) : ZMod n)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [hv, ZMod.val_zero] at this
    omega
  let _ : NeZero ((↑(i+1) : ZMod n)) := ⟨hne⟩
  have hv' : (-(↑(i+1) : ZMod n)).val = n-(i+1) :=
    (ZMod.val_neg_of_ne_zero _).trans (by rw [hv])
  have hno : ¬ n-(i+1) < n/4 := by omega
  have hiff : (2 ≤ i+1 ∧ i+1 < n/4) ↔ (1 ≤ i ∧ i+1 < n/4) := by omega
  simp only [publicHeight, hv, hv', hno, and_false, or_false, hiff]

/-- The exact unmarked physical energy of one oriented edge. -/
def edgeEnergy {n : ℕ} (u : Vertex n → ℝ) (e : Edge n) : ℝ :=
  decode (rawWord none e) * ((n : ℝ)*(u e.2-u (head e)))^2

theorem edgeEnergy_nonneg {n : ℕ} (u : Vertex n → ℝ) (e : Edge n) :
    0 ≤ edgeEnergy u e := by
  have ha (x : Bool) : 0 ≤ (if x then (1/8 : ℝ) else 0) := by cases x <;> norm_num
  have hb (x : Bool) : 0 ≤ (if x then (1 : ℝ) else 0) := by cases x <;> norm_num
  exact mul_nonneg (add_nonneg (ha _) (hb _)) (sq_nonneg _)

private theorem edge_sum_le {n : ℕ} [NeZero n] {A : Type*} [Fintype A]
    (u : Vertex n → ℝ) (f : A → Edge n) (hf : Function.Injective f) :
    (∑ a, edgeEnergy u (f a)) ≤ ∑ e : Edge n, edgeEnergy u e := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ ha => hf ha)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun e _ _ => edgeEnergy_nonneg u e)

/-- The three actual vertical/horizontal conductances on the right strip. -/
private theorem rail_vertical {n : ℕ} [NeZero n] (hn : 32 ≤ n) (u : Vertex n → ℝ)
    (i : ℕ) (y : ZMod n) (hlo : 1 ≤ i) (hhi : i+1 < n/4) :
    edgeEnergy u (true, ↑(i+1), y) =
      (n : ℝ)^2 * (rightProfile u i (y+1) - rightProfile u i y)^2 := by
  have hnone (r : ZMod n) : ¬ (none : Option (ZMod n)) = some r := by simp
  simp only [edgeEnergy, rawWord, head, ite_true, height, hnone, false_and,
    decide_false, Bool.or_false, right_height hn i (by omega)]
  simp [hlo, hhi, encodeMobility, decode, rightProfile]
  ring

private theorem rail_horizontal {n : ℕ} [NeZero n] (hn : 32 ≤ n) (u : Vertex n → ℝ)
    (i : ℕ) (y : ZMod n) (hi : i+1 ≤ n/4) :
    edgeEnergy u (false, ↑(i+1), y) =
      decode (encodeMobility (decide (1 ≤ i ∧ i+1 < n/4))
          (decide (1 ≤ i+1 ∧ i+2 < n/4))) *
        ((n : ℝ)^2 * (rightProfile u (i+1) y - rightProfile u i y)^2) := by
  have hcast : (↑(i+1) : ZMod n)+1 = ↑(i+2) := by push_cast; ring
  have hnone : ¬ (none : Option (ZMod n)) = some y := by simp
  simp only [edgeEnergy, rawWord, head, Bool.false_eq_true, ite_false, height,
    hnone, false_and, decide_false, Bool.or_false, hcast,
    right_height hn i (by omega), right_height hn (i+1) hi]
  unfold rightProfile
  ring

/-- A normalized physical strip energy keeps both end bonds and all core
    columns, using precisely the edge labels of the periodic grid. -/
theorem right_strip_energy_le_grid {n : ℕ} [NeZero n] (hn : 32 ≤ n)
    (u : Vertex n → ℝ) :
    (n : ℝ)^2 * wetEnergy (n/4-4) (rightProfile u) ≤ bilinear none u u := by
  classical
  let c := n/4-4
  let V := Fin (c+2) × ZMod n
  let H := Fin (c+3) × ZMod n
  let addr : V ⊕ H → Edge n :=
    Sum.elim (fun a => (true, ↑(a.1.val+2), a.2))
      (fun a => (false, ↑(a.1.val+1), a.2))
  have hinj : Function.Injective addr := by
    intro a b hab
    rcases a with ⟨i,y⟩ | ⟨i,y⟩ <;> rcases b with ⟨j,z⟩ | ⟨j,z⟩
    · have hx := congrArg (fun e : Edge n => e.2.1.val) hab
      have hy := congrArg (fun e : Edge n => e.2.2) hab
      change (↑(i.val+2) : ZMod n).val = (↑(j.val+2) : ZMod n).val at hx
      rw [ZMod.val_natCast_of_lt (by have := i.isLt; dsimp [c] at *; omega),
        ZMod.val_natCast_of_lt (by have := j.isLt; dsimp [c] at *; omega)] at hx
      change y = z at hy
      have he : i = j := Fin.ext (by omega)
      simp only [he, hy]
    · have hx := congrArg Prod.fst hab
      cases hx
    · have hx := congrArg Prod.fst hab
      cases hx
    · have hx := congrArg (fun e : Edge n => e.2.1.val) hab
      have hy := congrArg (fun e : Edge n => e.2.2) hab
      change (↑(i.val+1) : ZMod n).val = (↑(j.val+1) : ZMod n).val at hx
      rw [ZMod.val_natCast_of_lt (by have := i.isLt; dsimp [c] at *; omega),
        ZMod.val_natCast_of_lt (by have := j.isLt; dsimp [c] at *; omega)] at hx
      change y = z at hy
      have he : i = j := Fin.ext (by omega)
      simp only [he, hy]
  have hsumV :
      (∑ i : Fin (c+2), ∑ y : ZMod n, edgeEnergy u (true, ↑(i.val+2), y)) =
        (n : ℝ)^2 * (∑ i ∈ Finset.range (c+2), vertical (rightProfile u) (i+1)) := by
    simp only [← Fin.sum_univ_eq_sum_range, vertical, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun y _ => ?_)
    exact rail_vertical hn u (i.val+1) y (by omega) (by have := i.isLt; dsimp [c] at *; omega)
  have hsumH :
      (∑ i : Fin (c+3), ∑ y : ZMod n, edgeEnergy u (false, ↑(i.val+1), y)) =
        (n : ℝ)^2 * ((∑ i ∈ Finset.range (c+1), horizontal (rightProfile u) (i+1) (i+2)) +
          (horizontal (rightProfile u) 0 1 + horizontal (rightProfile u) (c+3) (c+2))/8) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hcore :
        (∑ i : Fin (c+1), ∑ y : ZMod n, edgeEnergy u (false, ↑(i.val+2), y)) =
          (n : ℝ)^2 * (∑ i ∈ Finset.range (c+1), horizontal (rightProfile u) (i+1) (i+2)) := by
      simp only [← Fin.sum_univ_eq_sum_range, horizontal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun y _ => ?_)
      have h1 : 1 ≤ i.val+1 := by omega
      have h2 : i.val+1+1 < n/4 := by have := i.isLt; dsimp [c] at *; omega
      have h3 : i.val+1+2 < n/4 := by have := i.isLt; dsimp [c] at *; omega
      rw [rail_horizontal hn u (i.val+1) y h2.le]
      simp [h1, h2, h3, decode, encodeMobility]
    have hleft :
        (∑ y : ZMod n, edgeEnergy u (false, (1 : ZMod n), y)) =
          (n : ℝ)^2 * horizontal (rightProfile u) 0 1 / 8 := by
      unfold horizontal
      rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : 1 < n/4 := by omega
      have h2 : 2 < n/4 := by omega
      rw [show (1 : ZMod n) = ↑(0+1 : ℕ) by norm_num,
        rail_horizontal hn u 0 y h1.le]
      simp [h2, decode, encodeMobility]
      ring
    have hright :
        (∑ y : ZMod n, edgeEnergy u (false, ↑(c+3), y)) =
          (n : ℝ)^2 * horizontal (rightProfile u) (c+3) (c+2) / 8 := by
      unfold horizontal
      rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h1 : c+2+1 < n/4 := by dsimp [c]; omega
      have h2 : ¬ c+2+2 < n/4 := by dsimp [c]; omega
      rw [rail_horizontal hn u (c+2) y h1.le]
      simp [h1, h2, decode, encodeMobility]
      ring
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.zero_add, Nat.cast_one]
    change _ + ((∑ i : Fin (c+1), ∑ y : ZMod n, edgeEnergy u (false, ↑(i.val+2), y)) +
      (∑ y : ZMod n, edgeEnergy u (false, ↑(c+3), y))) = _
    rw [hleft, hright, hcore]
    ring
  have h := edge_sum_le u addr hinj
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change ((∑ i : Fin (c+2), ∑ y : ZMod n, edgeEnergy u (true, ↑(i.val+2), y)) +
    (∑ i : Fin (c+3), ∑ y : ZMod n, edgeEnergy u (false, ↑(i.val+1), y))) ≤ _ at h
  rw [hsumV, hsumH] at h
  calc
    _ = (n : ℝ)^2 * (∑ i ∈ Finset.range (c+2), vertical (rightProfile u) (i+1)) +
        (n : ℝ)^2 * ((∑ i ∈ Finset.range (c+1), horizontal (rightProfile u) (i+1) (i+2)) +
          (horizontal (rightProfile u) 0 1 + horizontal (rightProfile u) (c+3) (c+2))/8) := by
      simp only [wetEnergy, c]
      ring
    _ ≤ _ := by simpa only [bilinear, edgeEnergy, pow_two, mul_assoc] using h

/-- The normed reference energy is dominated by the energy of every lattice
    potential, so the cylinder comparison applies to the actual edge list. -/
theorem right_reference_le_grid {n : ℕ} [NeZero n] (hn : 32 ≤ n)
    (u : Vertex n → ℝ) :
    (n : ℝ)^2 * referenceEnergy (n/4-4) (rightProfile u) ≤ 56 * bilinear none u u := by
  calc
    _ ≤ (n : ℝ)^2 * (56 * wetEnergy (n/4-4) (rightProfile u)) :=
      mul_le_mul_of_nonneg_left (cylinder_energy_comparison _ _).2 (sq_nonneg _)
    _ = 56 * ((n : ℝ)^2 * wetEnergy (n/4-4) (rightProfile u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (right_strip_energy_le_grid hn u) (by norm_num)

/-- Variational Green comparison on the full lattice for a source supported
    on the physical right component. The shifted equation may have other
    nonnegative energy terms, hence the inequality in `dissipation`. -/
theorem lattice_green_le_reference {n : ℕ} [NeZero n] (hn : 32 ≤ n)
    (u : Vertex n → ℝ) (load : (ℕ → ZMod n → ℝ) →ₗ[ℝ] ℝ) (bound : ℝ)
    (dissipation : bilinear none u u ≤ load (rightProfile u))
    (dual : ∀ v, 2 * load v - (n : ℝ)^2 * referenceEnergy (n/4-4) v ≤ bound) :
    load (rightProfile u) ≤ 56 * bound := by
  let c : ℝ := 1/56
  have h := dual (c • rightProfile u)
  have scale : referenceEnergy (n/4-4) (c • rightProfile u) =
      c^2 * referenceEnergy (n/4-4) (rightProfile u) := by
    have hv (i : ℕ) : vertical (c • rightProfile u) i =
        c^2 * vertical (rightProfile u) i := by
      simp only [vertical, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hh (i j : ℕ) : horizontal (c • rightProfile u) i j =
        c^2 * horizontal (rightProfile u) i j := by
      simp only [horizontal, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [referenceEnergy, hv, hh, ← Finset.mul_sum]
    ring
  rw [map_smul, smul_eq_mul, scale] at h
  have hcomp := (right_reference_le_grid hn u).trans
    (mul_le_mul_of_nonneg_left dissipation (by norm_num : (0 : ℝ) ≤ 56))
  dsimp only [c] at h
  linear_combination 56*h + (1/56 : ℝ)*hcomp

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CylinderComparison
