module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.ThinScreenGrid
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Grounded half-grid impedance


The operator and energy are assembled from the original unit-resistance
edges. Grounding the exterior models an equipotential well. Grounding just
one exterior vertex fixes the additive gauge for a specified load; the
unlisted divergence at that vertex is determined by current conservation.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- Vertices and edge addresses of either half of the original thin-screen grid. -/
abbrev HalfVertex (W L : ℕ) := Fin (L+1) × Fin W

/-- Both edge directions, with the same addresses as the original grid. -/
abbrev HalfEdge (W L : ℕ) := (Fin L × Fin W) ⊕ (Fin (L+1) × Fin (W-1))

/-- Embed the half-grid addresses into the full grid. -/
@[expose] def halfEdgeEmbed {W L : ℕ} (side : Bool) : HalfEdge W L → GridEdge W L
  | .inl (i,j) => .inl (side,i,j)
  | .inr (i,j) => .inr (.inl (side,i,j))

/-- In this orientation horizontal edges point toward the screen. -/
@[expose] def halfEnds {W L : ℕ} (e : HalfEdge W L) : HalfVertex W L × HalfVertex W L :=
  let v := gridEndpoints (halfEdgeEmbed false e)
  (v.1.2, v.2.2)

/-- Endpoint vertices at the well and the screen. -/
@[expose] def halfWell {W L : ℕ} (j : Fin W) : HalfVertex W L := (0, j)

/-- The screen endpoint of the half-grid. -/
@[expose] def halfScreen {W L : ℕ} (j : Fin W) : HalfVertex W L :=
  (⟨L, by omega⟩, j)

/-- Free potential coordinates, with fixed zero potential at grounded vertices. -/
abbrev HalfFree {W L : ℕ} (ground : HalfVertex W L → Bool) :=
  { v : HalfVertex W L // ground v = false }

/-- Extend a free potential to every vertex. -/
@[expose] def halfExtend {W L : ℕ} (ground : HalfVertex W L → Bool)
    (u : HalfFree ground → ℝ) (v : HalfVertex W L) : ℝ :=
  if h : ground v = false then u ⟨v,h⟩ else 0

/-- Voltage drops on the underlying graph edges. -/
@[expose] def halfGradient {W L : ℕ} (ground : HalfVertex W L → Bool) :
    (HalfFree ground → ℝ) →ₗ[ℝ] (HalfEdge W L → ℝ) where
  toFun u e := halfExtend ground u (halfEnds e).1 - halfExtend ground u (halfEnds e).2
  map_add' u v := by
    ext e
    simp only [halfExtend, Pi.add_apply]
    split_ifs <;> ring
  map_smul' r u := by
    ext e
    simp only [halfExtend, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Edge-current divergence restricted to the free vertices. -/
@[expose] noncomputable def halfDivergence {W L : ℕ} (ground : HalfVertex W L → Bool) :
    (HalfEdge W L → ℝ) →ₗ[ℝ] (HalfFree ground → ℝ) where
  toFun f v := ∑ e, ((if (halfEnds e).1 = v.val then f e else 0) -
    (if (halfEnds e).2 = v.val then f e else 0))
  map_add' f g := by
    ext v
    change (∑ e, ((if (halfEnds e).1 = v.val then f e + g e else 0) -
      (if (halfEnds e).2 = v.val then f e + g e else 0))) =
      (∑ e, ((if (halfEnds e).1 = v.val then f e else 0) -
        (if (halfEnds e).2 = v.val then f e else 0))) +
      (∑ e, ((if (halfEnds e).1 = v.val then g e else 0) -
        (if (halfEnds e).2 = v.val then g e else 0)))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  map_smul' r f := by
    ext v
    change (∑ e, ((if (halfEnds e).1 = v.val then r * f e else 0) -
      (if (halfEnds e).2 = v.val then r * f e else 0))) =
      r * ∑ e, ((if (halfEnds e).1 = v.val then f e else 0) -
        (if (halfEnds e).2 = v.val then f e else 0))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring

/-- The grounded energy operator is the incidence Gram operator. -/
@[expose] noncomputable def halfLaplacian {W L : ℕ} (ground : HalfVertex W L → Bool) :
    (HalfFree ground → ℝ) →ₗ[ℝ] (HalfFree ground → ℝ) :=
  (halfDivergence ground).comp (halfGradient ground)

/-- The discrete Green identity for the actual edge addresses. -/
theorem half_green_identity {W L : ℕ} (ground : HalfVertex W L → Bool)
    (u : HalfFree ground → ℝ) (f : HalfEdge W L → ℝ) :
    (∑ v, u v * halfDivergence ground f v) = ∑ e, halfGradient ground u e * f e := by
  change (∑ v : HalfFree ground, u v *
    ∑ e : HalfEdge W L, ((if (halfEnds e).1 = v.val then f e else 0) -
      (if (halfEnds e).2 = v.val then f e else 0))) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have eval (v : HalfVertex W L) (r : ℝ) :
      (∑ z : HalfFree ground, u z * (if v = z.val then r else 0)) =
        halfExtend ground u v * r := by
    by_cases hv : ground v = false
    · rw [halfExtend, dite_eq_left hv, Finset.sum_eq_single (⟨v,hv⟩ : HalfFree ground)]
      · simp
      · intro z _ hz
        have hn : v ≠ z.val := fun he => hz (Subtype.ext he.symm)
        simp [hn]
      · simp
    · rw [halfExtend, dite_eq_right hv, zero_mul]
      apply Finset.sum_eq_zero
      intro z _
      have hn : v ≠ z.val := fun h => hv (h ▸ z.property)
      simp [hn]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_sub, Finset.sum_sub_distrib, eval]
  change _ = (halfExtend ground u (halfEnds e).1 - halfExtend ground u (halfEnds e).2) * f e
  ring

/-- A potential constant on every edge equals its value at one fixed well row. -/
theorem half_constant {W L : ℕ} (u : HalfVertex W L → ℝ) (j₀ : Fin W)
    (hd : ∀ e, u (halfEnds e).1 = u (halfEnds e).2)
    (v : HalfVertex W L) : u v = u (halfWell j₀) := by
  have depth (j : Fin W) (n : ℕ) (hn : n < L+1) :
      u (⟨n,hn⟩, j) = u (halfWell j) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := hd (.inl ((⟨n, by omega⟩ : Fin L),j))
      exact (show u (⟨n, by omega⟩, j) = u (⟨n+1, hn⟩, j) from e).symm.trans
        (ih (by omega))
  have row (n : ℕ) (hn : n < W) : u (halfWell ⟨n,hn⟩) = u (halfWell ⟨0, by omega⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := hd (.inr ((0 : Fin (L+1)), (⟨n, by omega⟩ : Fin (W-1))))
      exact (show u (halfWell ⟨n,by omega⟩) = u (halfWell ⟨n+1,hn⟩) from e).symm.trans
        (ih (by omega))
  rcases v with ⟨i,j⟩
  exact (depth j i.val i.isLt).trans ((row j.val j.isLt).trans (row j₀.val j₀.isLt).symm)

/-- One grounded well row is sufficient for the actual grounded Laplacian
to have a unique solution for every load. -/
theorem half_laplacian_bijective {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) :
    Function.Bijective (halfLaplacian ground) := by
  have hi : Function.Injective (halfLaplacian ground) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hz : halfLaplacian ground u = 0 := LinearMap.mem_ker.mp hu
    have energy := half_green_identity ground u (halfGradient ground u)
    change (∑ v, u v * halfLaplacian ground u v) =
      ∑ e, halfGradient ground u e * halfGradient ground u e at energy
    rw [hz] at energy
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, ← pow_two] at energy
    have he (e : HalfEdge W L) : halfGradient ground u e = 0 := by
      have h := Finset.single_le_sum (f := fun e => (halfGradient ground u e)^2)
        (fun i (_ : i ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ e)
      rw [← energy] at h
      nlinarith
    have hc := half_constant (halfExtend ground u) j₀ (fun e => sub_eq_zero.mp (he e))
    funext v
    simpa [halfExtend, v.property, hg] using hc v.val
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

/-- The inverse instantiated with the physical half-grid Laplacian. -/
@[expose] noncomputable def halfSolve {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) :
    (HalfFree ground → ℝ) ≃ₗ[ℝ] (HalfFree ground → ℝ) :=
  (LinearEquiv.ofBijective (halfLaplacian ground) (half_laplacian_bijective ground j₀ hg)).symm

/-- Thomson minimization at given free divergence, attained by a current on
the original edge addresses. The impedance value is the load/voltage pairing. -/
theorem half_grid_thomson {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) (load : HalfFree ground → ℝ) :
    let u := halfSolve ground j₀ hg load
    let f := halfGradient ground u
    halfDivergence ground f = load ∧
      (∑ e, (f e)^2) = (∑ v, load v * u v) ∧
      ∀ g : HalfEdge W L → ℝ, halfDivergence ground g = load →
        (∑ e, (f e)^2) ≤ ∑ e, (g e)^2 := by
  let u := halfSolve ground j₀ hg load
  let f := halfGradient ground u
  have hf : halfDivergence ground f = load :=
    (LinearEquiv.ofBijective (halfLaplacian ground)
      (half_laplacian_bijective ground j₀ hg)).apply_symm_apply load
  have pair (g : HalfEdge W L → ℝ) (h : halfDivergence ground g = load) :
      (∑ e, f e * g e) = ∑ v, load v * u v := by
    rw [← half_green_identity ground u g, h]
    simp only [mul_comm]
  have energy : (∑ e, (f e)^2) = ∑ v, load v * u v := by
    simpa only [pow_two] using pair f hf
  refine ⟨hf, energy, fun g hg' => ?_⟩
  have hnonneg := Finset.sum_nonneg (s := Finset.univ)
    (fun e (_ : e ∈ Finset.univ) => sq_nonneg (g e - f e))
  have square (e : HalfEdge W L) : (g e - f e)^2 =
      (g e)^2 - 2 * (f e * g e) + (f e)^2 := by ring
  simp only [square, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, pair g hg', energy] at hnonneg
  change (∑ e, (f e)^2) ≤ ∑ e, (g e)^2
  rw [energy]
  linarith

/-- The centered screen load is zero on constants and on free vertices
away from the screen. -/
@[expose] noncomputable def halfCenteredLoad {W L : ℕ} (ground : HalfVertex W L → Bool) :
    (Fin W → ℝ) →ₗ[ℝ] (HalfFree ground → ℝ) where
  toFun f v := if v.val.1 = (halfScreen v.val.2 : HalfVertex W L).1 then
    f v.val.2 - (∑ j, f j) / (W : ℝ) else 0
  map_add' f g := by
    ext v
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' r f := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    split_ifs <;> ring

/-- The least-energy physical edge current for the centered screen load. -/
@[expose] noncomputable def halfCenteredCurrent {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) :
    (Fin W → ℝ) →ₗ[ℝ] (HalfEdge W L → ℝ) :=
  (halfGradient ground).comp ((halfSolve ground j₀ hg).toLinearMap.comp (halfCenteredLoad ground))

/-- The two-half impedance is the energy Gram matrix of screen basis loads. -/
@[expose] noncomputable def halfScreenImpedance {W L : ℕ}
    (ground : HalfVertex W L → Bool) (j₀ : Fin W) (hg : ground (halfWell j₀) = true)
    (i j : Fin W) : ℝ :=
  2 * ∑ e, halfCenteredCurrent ground j₀ hg (Pi.single i 1) e *
    halfCenteredCurrent ground j₀ hg (Pi.single j 1) e

/-- The impedance pairing is twice the true half-grid current pairing. -/
theorem halfScreenImpedance_form {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) (x y : Fin W → ℝ) :
    screenForm (halfScreenImpedance ground j₀ hg) x y =
    2 * ∑ e, halfCenteredCurrent ground j₀ hg x e * halfCenteredCurrent ground j₀ hg y e := by
  let C := halfCenteredCurrent ground j₀ hg
  have hspan (z : Fin W → ℝ) : (∑ j, z j • Pi.single j 1) = z := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have hsum (z : Fin W → ℝ) (e : HalfEdge W L) :
      (∑ j, z j * C (Pi.single j 1) e) = C z e := by
    have h := congrArg (fun a => C a e) (hspan z)
    simpa only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  have hform (i j : Fin W) : halfScreenImpedance ground j₀ hg i j =
      2 * ∑ e, C (Pi.single i 1) e * C (Pi.single j 1) e := rfl
  unfold screenForm
  simp only [hform, Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ e, x i * ((2 * (C (Pi.single i 1) e * C (Pi.single j 1) e)) * y j)) =
        ∑ i, ∑ j, ∑ e, 2 * ((x i * C (Pi.single i 1) e) * (y j * C (Pi.single j 1) e)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 2 * ∑ e, C x e * C y e := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin W)))]
      have inner (j : Fin W) :
          (∑ i : Fin W, ∑ e : HalfEdge W L,
            (x i * C (Pi.single i 1) e) * (y j * C (Pi.single j 1) e)) =
          ∑ e, C x e * (y j * C (Pi.single j 1) e) := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hsum]
      simp only [inner]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsum]
    _ = _ := Finset.mul_sum _ _ _

/-- The impedance produced by the original grid meets all three hypotheses
of the screen Schur reduction. -/
theorem halfScreenImpedance_properties {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) :
    let H := halfScreenImpedance ground j₀ hg
    (∀ i j, H i j = H j i) ∧ (∀ x, 0 ≤ screenForm H x x) ∧ (∀ i, ∑ j, H i j = 0) := by
  let H := halfScreenImpedance ground j₀ hg
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [halfScreenImpedance, mul_comm]
  · intro x
    rw [halfScreenImpedance_form]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => mul_self_nonneg _)
  · intro i
    let one : Fin W → ℝ := fun _ => 1
    have hpos : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j₀.isLt)
    have hload : halfCenteredLoad ground one = 0 := by
      ext v
      change (if _ then 1 - (∑ _ : Fin W, (1 : ℝ)) / W else 0) = 0
      simp [nsmul_eq_mul, hpos.ne']
    have hcurrent : halfCenteredCurrent ground j₀ hg one = 0 := by
      simp [halfCenteredCurrent, hload]
    have hform := halfScreenImpedance_form ground j₀ hg (Pi.single i 1) one
    rw [hcurrent] at hform
    simpa [screenForm, one, Pi.single_apply, ite_mul, H] using hform

/-- Zero voltage at the exterior models shorted well terminals. -/
@[expose] def equipotentialGround {W L : ℕ} (v : HalfVertex W L) : Bool :=
  decide (v.1 = 0)

/-- Grounding one exterior vertex fixes the gauge for specified injections. -/
@[expose] def injectionGround {W L : ℕ} (j₀ : Fin W) (v : HalfVertex W L) : Bool :=
  decide (v = halfWell j₀)

/-- Substitution of the assembled two-half matrix into the exact Schur
decoder works for every open-row mask and either grounding. -/
theorem grounded_thin_screen_schur {W L : ℕ} [Nonempty (Fin W)]
    (ground : HalfVertex W L → Bool) (j₀ : Fin W) (hg : ground (halfWell j₀) = true)
    (R : ℝ) (hR : 1 < R) (openRow : Fin W → Prop) [DecidablePred openRow]
    (z y : Fin W → ℝ) (support : ∀ i, ¬ openRow i → z i = 0) :
    let H := halfScreenImpedance ground j₀ hg
    let K := screenImpedance H (fun i => if openRow i then 1 else R)
    let c := (W : ℝ) / R + ∑ i, z i
    (∀ i, R * y i + screenAction H y i = z i) →
    (∀ i, openRow i → R / (R - 1) * z i + R * (z i - R * y i) = 1) →
    0 < c ∧ ∃ f : Fin W → ℝ, (∑ i, f i) = 1 ∧
      (2 * L / (W : ℝ)) + screenForm K f f = (2 * L / (W : ℝ)) + 1 / c ∧
      ∀ g : Fin W → ℝ, (∑ i, g i) = 1 →
        (2 * L / (W : ℝ)) + 1 / c ≤ (2 * L / (W : ℝ)) + screenForm K g g := by
  obtain ⟨symm, pos, rows⟩ := halfScreenImpedance_properties ground j₀ hg
  dsimp only
  intro response reduced
  have result := thin_screen_schur (halfScreenImpedance ground j₀ hg) R hR symm pos rows
    openRow z y support response reduced
  simp only [Fintype.card_fin] at result
  obtain ⟨positive, f, mass, energy, minimum⟩ := result
  exact ⟨positive, f, mass, by linarith, fun g h => by linarith [minimum g h]⟩

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
