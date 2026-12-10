module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedElements
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fitted Dirichlet operator on the actual interior nodal coordinates


The only free variables are interior nodal values. The stiffness map
assembles the fitted element form and the four discrete problems use the
same inverse. Each directional term contains only the transverse energy.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Interval

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The finite coordinate set of actual interior nodes. -/
abbrev FittedInterior (M : ℕ) :=
  {i : Fin (M+1) × Fin (M+1) // 0 < i.1.val ∧ i.1.val < M ∧ 0 < i.2.val ∧ i.2.val < M}

/-- Extend the interior degrees of freedom by the prescribed zero trace. -/
@[expose] def fittedDirichletExtend (M : ℕ) :
    (FittedInterior M → ℝ) →ₗ[ℝ] (Fin (M+1) × Fin (M+1) → ℝ) where
  toFun u p := if h : 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < M
    then u ⟨p,h⟩ else 0
  map_add' u v := by
    funext p
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r u := by
    funext p
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The element assembly is linear in the field paired against a given test. -/
@[expose] noncomputable def fittedFullTestAction {M : ℕ} (a : Fin M × Fin M → ℝ)
    (v : Fin (M+1) × Fin (M+1) → ℝ) :
    (Fin (M+1) × Fin (M+1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fittedForm a v
      map_add' := by
        intro x y
        change fittedForm a v (x+y) = fittedForm a v x + fittedForm a v y
        simp only [fittedForm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        simp only [fittedCell, affineMass, horizontalSlope, transverseSlope, cellNodes, Pi.add_apply]
        ring
      map_smul' := by
        intro r x
        change fittedForm a v (r • x) = r * fittedForm a v x
        simp only [fittedForm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        simp only [fittedCell, affineMass, horizontalSlope, transverseSlope, cellNodes,
          Pi.smul_apply, smul_eq_mul]
        ring }
/-- The form associated with a fixed test field is a linear functional
on the actual Dirichlet degrees of freedom. -/
@[expose] noncomputable def fittedTestAction {M : ℕ} (a : Fin M × Fin M → ℝ)
    (v : FittedInterior M → ℝ) : (FittedInterior M → ℝ) →ₗ[ℝ] ℝ :=
  (fittedFullTestAction a (fittedDirichletExtend M v)).comp (fittedDirichletExtend M)

/-- The assembled action uses the actual fitted element energy. -/
theorem fittedTestAction_apply {M : ℕ} (a : Fin M × Fin M → ℝ) (v w : FittedInterior M → ℝ) :
    fittedTestAction a v w = fittedForm a (fittedDirichletExtend M v) (fittedDirichletExtend M w) :=
  rfl

/-- Coordinates of the stiffness operator against the nodal test basis. -/
@[expose] noncomputable def fittedStiffness {M : ℕ} (a : Fin M × Fin M → ℝ) :
    (FittedInterior M → ℝ) →ₗ[ℝ] (FittedInterior M → ℝ) :=
  LinearMap.pi fun i => fittedTestAction a (Pi.single i 1)

/-- Pairing the assembled stiffness with nodal values reproduces the full
bilinear form, including cells adjoining the zero boundary. -/
theorem fitted_stiffness_pair {M : ℕ} (a : Fin M × Fin M → ℝ) (v w : FittedInterior M → ℝ) :
    (∑ i, v i * fittedStiffness a w i) =
      fittedForm a (fittedDirichletExtend M v) (fittedDirichletExtend M w) := by
  have span : (∑ i, v i • Pi.single i 1) = v := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have eval : (∑ i, v i * fittedTestAction a w (Pi.single i 1)) = fittedTestAction a w v := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fittedTestAction a w) span
  simp only [fittedStiffness, LinearMap.pi_apply]
  calc
    _ = ∑ i, v i * fittedTestAction a w (Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [fittedTestAction_apply]
      rw [fittedForm_symmetric]
    _ = _ := by rw [eval, fittedTestAction_apply, fittedForm_symmetric]

private theorem affineMass_zero (p : Fin 2 → ℝ) (h : affineMass p p = 0) : ∀ j, p j = 0 := by
  have h0 : p 0 = 0 := by
    unfold affineMass at h
    nlinarith only [h,sq_nonneg (p 0+p 1),sq_nonneg (p 0),sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by
    unfold affineMass at h
    nlinarith only [h,sq_nonneg (p 0+p 1),sq_nonneg (p 0),sq_nonneg (p 1)]
  intro j
  fin_cases j <;> assumption

/-- If the positive fitted energy vanishes, all interior values vanish.
The zero trace at the left boundary fixes each horizontal component. -/
theorem fitted_dirichlet_energy_zero {M : ℕ} (a : Fin M × Fin M → ℝ) (ha : ∀ i, 0 ≤ a i)
    (u : FittedInterior M → ℝ)
    (zero : fittedForm a (fittedDirichletExtend M u) (fittedDirichletExtend M u) = 0) :
    u = 0 := by
  let v := fittedDirichletExtend M u
  have hcell (c : Fin M × Fin M) : fittedCell (a c) (cellNodes v c) (cellNodes v c) = 0 := by
    have each (e : Fin M × Fin M) : 0 ≤ fittedCell (a e) (cellNodes v e) (cellNodes v e) :=
      add_nonneg (affineMass_nonneg _) (mul_nonneg (ha e) (affineMass_nonneg _))
    have le := Finset.single_le_sum (f := fun e => fittedCell (a e) (cellNodes v e) (cellNodes v e))
      (fun e (_ : e ∈ Finset.univ) => each e) (Finset.mem_univ c)
    change _ ≤ fittedForm a v v at le
    exact le_antisymm (le.trans_eq zero) (each c)
  have horiz (c : Fin M × Fin M) (j : Fin 2) : horizontalSlope (cellNodes v c) j = 0 := by
    have h := hcell c
    unfold fittedCell at h
    have h₀ := affineMass_nonneg (horizontalSlope (cellNodes v c))
    have h₁ := mul_nonneg (ha c) (affineMass_nonneg (transverseSlope (cellNodes v c)))
    exact affineMass_zero _ (by linarith) j
  have left (j : Fin (M+1)) : v (0,j) = 0 := by
    simp [v, fittedDirichletExtend]
  have trace (j : Fin M) (n : ℕ) (hn : n < M+1) : v (⟨n,hn⟩,j.castSucc) = 0 := by
    induction n with
    | zero => exact left j.castSucc
    | succ n ih =>
      have h := horiz (⟨n,by omega⟩,j) 0
      change v (⟨n+1,hn⟩,j.castSucc) - v (⟨n,by omega⟩,j.castSucc) = 0 at h
      linarith [ih (by omega)]
  funext q
  let j : Fin M := ⟨q.val.2.val,q.property.2.2.2⟩
  have hq := trace j q.val.1.val q.val.1.isLt
  have same : ((⟨q.val.1.val,q.val.1.isLt⟩ : Fin (M+1)),j.castSucc) = q.val := rfl
  rw [same] at hq
  change (if h : 0 < q.val.1.val ∧ q.val.1.val < M ∧ 0 < q.val.2.val ∧ q.val.2.val < M
    then u ⟨q.val,h⟩ else 0) = 0 at hq
  rw [dite_eq_left q.property] at hq
  exact hq

/-- The actual fitted stiffness has a unique solution for every finite load. -/
theorem fitted_stiffness_bijective {M : ℕ} (a : Fin M × Fin M → ℝ) (ha : ∀ c, 0 ≤ a c) :
    Function.Bijective (fittedStiffness a) := by
  have hI : Function.Injective (fittedStiffness a) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    have ht := fitted_stiffness_pair a u u
    rw [LinearMap.mem_ker.mp hu] at ht
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at ht
    exact fitted_dirichlet_energy_zero a ha u ht.symm
  exact ⟨hI,LinearMap.surjective_of_injective hI⟩

/-- The physical direction is the vertical part of the same fitted
assembly, with signed material coefficients. -/
@[expose] noncomputable def fittedDirection {M : ℕ} (b : Fin M × Fin M → ℝ) :
    (FittedInterior M → ℝ) →ₗ[ℝ] (FittedInterior M → ℝ) :=
  fittedStiffness b - fittedStiffness (fun _ => 0)

/-- Subtracting the two stiffness maps leaves exactly the weighted
transverse term, with the same boundary values and cells. -/
theorem fitted_direction_pair {M : ℕ} (b : Fin M × Fin M → ℝ)
    (v w : FittedInterior M → ℝ) :
    (∑ i, v i * fittedDirection b w i) =
      ∑ c, b c * affineMass (transverseSlope (cellNodes (fittedDirichletExtend M v) c))
        (transverseSlope (cellNodes (fittedDirichletExtend M w) c)) := by
  simp only [fittedDirection, LinearMap.sub_apply, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, fitted_stiffness_pair, fittedForm, fittedCell, zero_mul, add_zero]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Addition of a transverse coefficient to the base leaves the
horizontal contribution unchanged. -/
theorem fitted_stiffness_add_direction {M : ℕ} (a b : Fin M × Fin M → ℝ) :
    fittedStiffness (a+b) = fittedStiffness a + fittedDirection b := by
  apply LinearMap.ext
  intro u
  funext i
  simp only [fittedDirection, fittedStiffness, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply, fittedTestAction_apply, fittedForm,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [fittedCell, zero_mul, add_zero]
  ring

/-- On one mesh the discrete primal, adjoint, and their directional
derivatives are constructed by the same finite stiffness inverse. -/
theorem fitted_four_discrete_solutions {M : ℕ} (a b : Fin M × Fin M → ℝ) (ha : ∀ c, 0 ≤ a c)
    (g p j : FittedInterior M → ℝ) :
    ∃ u z t w : FittedInterior M → ℝ,
      fittedStiffness a u = g ∧ fittedStiffness a z = j ∧
      fittedStiffness a t = p - fittedDirection b u ∧
      fittedStiffness a w = -fittedDirection b z := by
  let S := LinearEquiv.ofBijective (fittedStiffness a) (fitted_stiffness_bijective a ha)
  refine ⟨S.symm g,S.symm j,S.symm (p - fittedDirection b (S.symm g)),
    S.symm (-fittedDirection b (S.symm j)), ?_, ?_, ?_, ?_⟩
  · exact S.apply_symm_apply g
  · exact S.apply_symm_apply j
  · exact S.apply_symm_apply _
  · exact S.apply_symm_apply _

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
