module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalStencil
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Variational comparison of the tested contact response within a public
frequency bin. Two distinct forms are compared before their solutions
are paired with the common contact column.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.ModalBinComparison

open scoped BigOperators
open CylinderFourier FrequencyBlocks PhysicalStencil
noncomputable section

/-- The two forms have a common linear source. Writing the energy of the
    difference establishes the lower bound on the rescaled trial. -/
theorem response_compare {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (source : V →ₗ[ℝ] ℝ) (x y : V) (c : ℝ)
    (hc : 0 < c) (bpos : ∀ v, 0 ≤ b v v) (bSym : ∀ v w, b v w = b w v)
    (hx : a x = source) (hy : b y = source) (compare : ∀ v, b v v ≤ c*a v v) :
    source x ≤ c*source y := by
  have h := bpos (y-(c⁻¹ • x))
  have hxy : b x y = source x := by rw [bSym,hy]
  have hyx : b y x = source x := by rw [hy]
  have hyy : b y y = source y := by rw [hy]
  have hxx : a x x = source x := congrFun (congrArg DFunLike.coe hx) x
  have hh := compare x
  rw [hxx] at hh
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
  rw [hyy,hxy,hyx] at h
  have hmul := mul_nonneg h (by positivity : 0 ≤ c^2)
  have hs : (source y-c⁻¹*source x-(c⁻¹*(source x-c⁻¹*b x x)))*c^2 =
      c^2*source y-2*c*source x+b x x := by
    field_simp
    ring
  rw [hs] at hmul
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [hmul,hh]

/-- Two-sided comparable real energies give two-sided comparable
    contact observables for the same source. -/
theorem response_interval {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (source : V →ₗ[ℝ] ℝ) (x y : V) (c : ℝ)
    (hc : 0 < c) (apos : ∀ v, 0 ≤ a v v) (bpos : ∀ v, 0 ≤ b v v)
    (aSym : ∀ v w, a v w = a w v) (bSym : ∀ v w, b v w = b w v)
    (hx : a x = source) (hy : b y = source)
    (compare : ∀ v, b v v ≤ c*a v v ∧ a v v ≤ c*b v v) :
    source x/c ≤ source y ∧ source y ≤ c*source x :=
  ⟨(div_le_iff₀ hc).2 ((response_compare a b source x y c hc bpos bSym hx hy
      (fun v => (compare v).1)).trans_eq (mul_comm _ _)),
    response_compare b a source y x c hc apos aSym hy hx (fun v => (compare v).2)⟩

/-- The bin representative's actual vertical symbol is below all its
    members, and each member is bounded by the exact bin ratio. -/
theorem symbol_bin_interval {n : ℕ} [NeZero n] (d q i r : ℕ) (hd : 0 < d)
    (hl : (bin d q i).first ≤ r) (hu : r < (bin d q i).first+(bin d q i).width)
    (hn : 2*r ≤ n) :
    verticalSymbol (((bin d q i).first : ℕ) : ZMod n) ≤ verticalSymbol (r : ZMod n) ∧
    verticalSymbol (r : ZMod n) ≤
      (1+1/(d : ℝ))^2*verticalSymbol (((bin d q i).first : ℕ) : ZMod n) := by
  refine ⟨?_,symbol_bin_upper d q i r hd hl hu hn⟩
  let b := (bin d q i).first
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hr : r < n := by omega
  have hb : b < n := hl.trans_lt hr
  rw [symbol_formula,symbol_formula,ZMod.val_natCast_of_lt hb,ZMod.val_natCast_of_lt hr]
  let x := Real.pi*(b : ℝ)/(n : ℝ)
  let y := Real.pi*(r : ℝ)/(n : ℝ)
  have hxy : x ≤ y := by unfold x y; gcongr
  have hy : y ≤ Real.pi/2 := by
    apply (div_le_iff₀ hn₁).2
    have hh : 2*(r : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hx₀ : 0 ≤ x := by unfold x; positivity
  have hy₀ : 0 ≤ y := by unfold y; positivity
  have hmono := Real.strictMonoOn_sin.monotoneOn
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hxy.trans hy⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hy⟩) hxy
  have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith [Real.pi_pos])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hmono _) (by norm_num)

/-- Multiplicity weighting propagates the uniform per-bin inequality
    through the complete frequency sum. -/
theorem weighted_interval {J : Type*} (s : Finset J) (w a b : J → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, b i ≤ c*a i ∧ a i ≤ c*b i) :
    (∑ i ∈ s, w i*b i) ≤ c*(∑ i ∈ s, w i*a i) ∧
      (∑ i ∈ s, w i*a i) ≤ c*(∑ i ∈ s, w i*b i) := by
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i hi).1 (hw i hi)
  · apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i hi).2 (hw i hi)


open SegmentInitialization PhysicalModalLoads ModalCoercivity

abbrev Column (n : ℕ) := ZMod n → ℝ

/-- Euclidean testing in the same coordinate order as the stencil. -/
def pairing {n : ℕ} [NeZero n] : Column n →ₗ[ℝ] Column n →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := ModalCoercivity.inner u
      map_add' := fun v w => by simp only [ModalCoercivity.inner,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [ModalCoercivity.inner,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp only [ModalCoercivity.inner,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    simp only [ModalCoercivity.inner,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      mul_assoc,Finset.mul_sum,RingHom.id_apply]

def form {n : ℕ} [NeZero n] (a : Column n →ₗ[ℝ] Column n) :
    Column n →ₗ[ℝ] Column n →ₗ[ℝ] ℝ := pairing.comp a

@[simp] theorem form_apply {n : ℕ} [NeZero n] (a : Column n →ₗ[ℝ] Column n) (x y : Column n) :
    form a x y = ModalCoercivity.inner (a x) y := rfl

theorem pair_symm {n : ℕ} [NeZero n] (x y : Column n) : ModalCoercivity.inner x y = ModalCoercivity.inner y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A real symmetric stencil gives a symmetric form in the chosen
    coordinate representation. -/
theorem form_symm {n : ℕ} [NeZero n] (m : Matrix (ZMod n) (ZMod n) ℝ)
    (h : ∀ i j, m i j = m j i) (x y : Column n) :
    form m.mulVecLin x y = form m.mulVecLin y x := by
  change ModalCoercivity.inner (m.mulVec x) y = ModalCoercivity.inner (m.mulVec y) x
  unfold ModalCoercivity.inner Matrix.mulVec dotProduct
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h j i]; ring

/-- A positive shift makes the actual unweighted stencil invertible. -/
def inverseB {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) : Column n ≃ₗ[ℝ] Column n := by
  let B := (unweighted j).mulVecLin
  have h : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).1
    apply (LinearMap.ker_eq_bot').2
    intro x hx
    have h₁ : (unweighted j).mulVec x = 0 := hx
    have h₂ := shifted_unweighted j hj x
    rw [h₁] at h₂
    have h₃ : (∑ i : ZMod n, (x i)^2) ≤ 0 := by simpa [ModalCoercivity.inner] using h₂
    funext i
    have hi := Finset.single_le_sum (f := fun i => (x i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    change x i = 0
    nlinarith only [hi,h₃]
  exact (LinearEquiv.ofBijective B ⟨h,LinearMap.injective_iff_surjective.1 h⟩).symm

theorem inverse_left {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (u : Column n) :
    inverseB j hj ((unweighted j).mulVec u) = u :=
  (inverseB j hj).apply_symm_apply u

theorem inverse_right {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (u : Column n) :
    (unweighted j).mulVec (inverseB j hj u) = u :=
  (inverseB j hj).symm_apply_apply u

theorem inverse_symm {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (x y : Column n) :
    form (inverseB j hj).toLinearMap x y = form (inverseB j hj).toLinearMap y x := by
  change ModalCoercivity.inner (inverseB j hj x) y = ModalCoercivity.inner (inverseB j hj y) x
  have he := form_symm (unweighted j) (unweighted_symmetric j) (inverseB j hj x) (inverseB j hj y)
  change ModalCoercivity.inner ((unweighted j).mulVec (inverseB j hj x)) (inverseB j hj y) =
    ModalCoercivity.inner ((unweighted j).mulVec (inverseB j hj y)) (inverseB j hj x) at he
  rw [inverse_right,inverse_right,pair_symm x,pair_symm y] at he
  exact he.symm

theorem inverse_nonneg {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (x : Column n) :
    0 ≤ form (inverseB j hj).toLinearMap x x := by
  change 0 ≤ ModalCoercivity.inner (inverseB j hj x) x
  have h := shifted_unweighted j hj (inverseB j hj x)
  rw [inverse_right] at h
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans h

private theorem shift_scalar (u v a b c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : a ≤ b) (h' : b ≤ c*a) (hc : 1 ≤ c) :
    u+a*v ≤ u+b*v ∧ u+b*v ≤ c*(u+a*v) := by
  have h₀ := mul_le_mul_of_nonneg_right h hv
  have h₁ := mul_le_mul_of_nonneg_right h' hv
  have h₂ := mul_nonneg hu (show 0 ≤ c-1 by linarith)
  constructor <;> nlinarith only [h₀,h₁,h₂]

/-- The two nonzero modes are comparable before inversion and have
    the same positive horizontal energy. -/
theorem unweighted_interval {n : ℕ} [NeZero n] (j l : ZMod n) (c : ℝ)
    (hc : 1 ≤ c) (hl : verticalSymbol j ≤ verticalSymbol l)
    (hu : verticalSymbol l ≤ c*verticalSymbol j) (x : Column n) :
    form (unweighted j).mulVecLin x x ≤ form (unweighted l).mulVecLin x x ∧
      form (unweighted l).mulVecLin x x ≤ c*form (unweighted j).mulVecLin x x := by
  change ModalCoercivity.inner ((unweighted j).mulVec x) x ≤ ModalCoercivity.inner ((unweighted l).mulVec x) x ∧
    ModalCoercivity.inner ((unweighted l).mulVec x) x ≤ c*ModalCoercivity.inner ((unweighted j).mulVec x) x
  rw [pair_symm ((unweighted j).mulVec x),pair_symm ((unweighted l).mulVec x)]
  rw [unweighted_energy,unweighted_energy]
  obtain ⟨h₀,h₁⟩ := shift_scalar (∑ i : ZMod n, (x i-x (i+1))^2)
    (∑ i : ZMod n, (x i)^2) _ _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl hu hc
  refine ⟨mul_le_mul_of_nonneg_left h₀ (sq_nonneg _),?_⟩
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)

/-- The two wet mode forms keep the same horizontal part and differ
    only by the nonnegative vertical weight. -/
theorem wet_interval {n : ℕ} [NeZero n] (j l : ZMod n) (c : ℝ)
    (hc : 1 ≤ c) (hl : verticalSymbol j ≤ verticalSymbol l)
    (hu : verticalSymbol l ≤ c*verticalSymbol j) (x : Column n) :
    form (wet j).mulVecLin x x ≤ form (wet l).mulVecLin x x ∧
      form (wet l).mulVecLin x x ≤ c*form (wet j).mulVecLin x x := by
  change ModalCoercivity.inner ((wet j).mulVec x) x ≤ ModalCoercivity.inner ((wet l).mulVec x) x ∧
    ModalCoercivity.inner ((wet l).mulVec x) x ≤ c*ModalCoercivity.inner ((wet j).mulVec x) x
  rw [pair_symm ((wet j).mulVec x),pair_symm ((wet l).mulVec x),wet_energy,wet_energy]
  have hmob (a : Bool) (i : ZMod n) :
      0 ≤ GridOracle.decode (GridOracle.rawWord none (a,i,0)) := by
    unfold GridOracle.decode
    split <;> split <;> norm_num
  obtain ⟨h₀,h₁⟩ := shift_scalar
    (∑ i : ZMod n, horizontalMobility i*(x i-x (i+1))^2) (∑ i : ZMod n, verticalMobility i*(x i)^2) _ _ _
    (Finset.sum_nonneg fun i _ => mul_nonneg (hmob false i) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hmob true i) (sq_nonneg _)) hl hu hc
  refine ⟨mul_le_mul_of_nonneg_left h₀ (sq_nonneg _),?_⟩
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)

private theorem form_unweighted_nonneg {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (x : Column n) :
    0 ≤ form (unweighted j).mulVecLin x x := by
  change 0 ≤ ModalCoercivity.inner ((unweighted j).mulVec x) x
  rw [pair_symm]
  exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (shifted_unweighted j hj x)

/-- Inverse comparability follows from the same source test, applied to
    the two unweighted inverses on an arbitrary trial column. -/
theorem inverse_interval {n : ℕ} [NeZero n] (j l : ZMod n) (hj : j ≠ 0) (hl : l ≠ 0) (c : ℝ)
    (hc : 1 ≤ c) (h₀ : verticalSymbol j ≤ verticalSymbol l)
    (h₁ : verticalSymbol l ≤ c*verticalSymbol j) (x : Column n) :
    form (inverseB l hl).toLinearMap x x ≤ form (inverseB j hj).toLinearMap x x ∧
    form (inverseB j hj).toLinearMap x x ≤ c*form (inverseB l hl).toLinearMap x x := by
  have hL : form (unweighted j).mulVecLin (inverseB j hj x) = pairing x := by
    apply LinearMap.ext
    intro z
    change ModalCoercivity.inner ((unweighted j).mulVec (inverseB j hj x)) z = ModalCoercivity.inner x z
    rw [inverse_right]
  have hR : form (unweighted l).mulVecLin (inverseB l hl x) = pairing x := by
    apply LinearMap.ext
    intro z
    change ModalCoercivity.inner ((unweighted l).mulVec (inverseB l hl x)) z = ModalCoercivity.inner x z
    rw [inverse_right]
  have hh (u : Column n) := unweighted_interval j l c hc h₀ h₁ u
  have hleft := response_compare _ _ (pairing x) _ _ 1 zero_lt_one
    (form_unweighted_nonneg j hj) (form_symm (unweighted j) (unweighted_symmetric j))
    hR hL (fun v => by rw [one_mul]; exact (hh v).1)
  have hright := response_compare _ _ (pairing x) _ _ c (by linarith)
    (form_unweighted_nonneg l hl) (form_symm (unweighted l) (unweighted_symmetric l))
    hL hR (fun v => (hh v).2)
  change ModalCoercivity.inner x (inverseB l hl x) ≤ 1*ModalCoercivity.inner x (inverseB j hj x) at hleft
  change ModalCoercivity.inner x (inverseB j hj x) ≤ c*ModalCoercivity.inner x (inverseB l hl x) at hright
  simpa only [form_apply,LinearEquiv.coe_coe,one_mul,pair_symm x] using And.intro hleft hright

def responseForm {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) :
    Column n →ₗ[ℝ] Column n →ₗ[ℝ] ℝ :=
  form (inverseB j hj).toLinearMap+(64 : ℝ) • form (wet j).mulVecLin

theorem response_symm {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (x y : Column n) :
    responseForm j hj x y = responseForm j hj y x := by
  unfold responseForm
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    inverse_symm j hj x y,form_symm (wet j) (wet_symmetric j) x y]

theorem response_nonneg {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (x : Column n) :
    0 ≤ responseForm j hj x x := by
  have h : 0 ≤ form (wet j).mulVecLin x x := by
    change 0 ≤ ModalCoercivity.inner ((wet j).mulVec x) x
    rw [pair_symm]
    exact wet_nonneg j x
  unfold responseForm
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith only [h,inverse_nonneg j hj x]

/-- For nonzero modes the exact modal solve gives the variational
    equation on the tested potential B y, preserving the original load. -/
theorem mode_variational {n : ℕ} [NeZero n] (j : ZMod n) (hj : j ≠ 0) (y : Column n)
    (solve : (modalMatrix 64 j).mulVec y = (unweighted j).mulVec contactColumn) :
    responseForm j hj ((unweighted j).mulVec y) = pairing contactColumn := by
  let v := (unweighted j).mulVec y
  let B := unweighted j
  let K := wet j
  have hh : B.mulVec (y+(64 : ℝ) • K.mulVec v) = B.mulVec contactColumn := by
    funext i
    rw [Matrix.mulVec_add,Matrix.mulVec_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (modalMatrix_apply 64 j y i).symm.trans (congrFun solve i)
  have he := congrArg (inverseB j hj) hh
  change inverseB j hj ((unweighted j).mulVec (y+(64 : ℝ) • K.mulVec v)) =
    inverseB j hj ((unweighted j).mulVec contactColumn) at he
  rw [inverse_left,inverse_left] at he
  apply LinearMap.ext
  intro x
  change ModalCoercivity.inner (inverseB j hj ((unweighted j).mulVec y)) x+64*ModalCoercivity.inner (K.mulVec v) x = ModalCoercivity.inner contactColumn x
  rw [inverse_left]
  rw [← he]
  conv_rhs =>
    unfold ModalCoercivity.inner
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  unfold ModalCoercivity.inner
  rw [Finset.mul_sum]

/-- The relative comparison applies to the actual Galerkin solves of
    the two physical frequencies, with the original contact response. -/
theorem contact_interval {n : ℕ} [NeZero n] (j l : ZMod n) (hj : j ≠ 0) (hl : l ≠ 0)
    (c : ℝ) (hc : 1 ≤ c) (h₀ : verticalSymbol j ≤ verticalSymbol l)
    (h₁ : verticalSymbol l ≤ c*verticalSymbol j) (y z : Column n)
    (sy : (modalMatrix 64 j).mulVec y = (unweighted j).mulVec contactColumn)
    (sz : (modalMatrix 64 l).mulVec z = (unweighted l).mulVec contactColumn) :
    ModalCoercivity.inner contactColumn ((unweighted j).mulVec y)/c ≤ ModalCoercivity.inner contactColumn ((unweighted l).mulVec z) ∧
      ModalCoercivity.inner contactColumn ((unweighted l).mulVec z) ≤ c*ModalCoercivity.inner contactColumn ((unweighted j).mulVec y) := by
  have hcompare (x : Column n) :
      responseForm l hl x x ≤ c*responseForm j hj x x ∧
        responseForm j hj x x ≤ c*responseForm l hl x x := by
    obtain ⟨hi,hi'⟩ := inverse_interval j l hj hl c hc h₀ h₁ x
    obtain ⟨hw,hw'⟩ := wet_interval j l c hc h₀ h₁ x
    have hi₀ := inverse_nonneg j hj x
    have hw₀ : 0 ≤ form (wet l).mulVecLin x x := by
      change 0 ≤ ModalCoercivity.inner ((wet l).mulVec x) x
      rw [pair_symm]
      exact wet_nonneg l x
    have ha := le_mul_of_one_le_left hi₀ hc
    have hb := le_mul_of_one_le_left hw₀ hc
    unfold responseForm
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    constructor <;> nlinarith only [hi,hi',hw,hw',ha,hb]
  exact response_interval _ _ (pairing contactColumn) _ _ c (by linarith)
    (response_nonneg j hj) (response_nonneg l hl) (response_symm j hj) (response_symm l hl)
    (mode_variational j hj y sy) (mode_variational l hl z sz) hcompare

end

end QuantumScientificComputing.WetDryQuantumInverseScale.ModalBinComparison
