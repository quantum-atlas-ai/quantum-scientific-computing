module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization
public import QuantumScientificComputing.WetDryQuantumInverseScale.GridGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The two physical loads have different Fourier support. The drive occupies
mode zero. The point contact has the same horizontal profile in every mode
after removing its unit phase. Parseval assembles the actual readouts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalLoads

open scoped BigOperators ComplexConjugate ZMod
open Real GridOracle GridGreen CylinderFourier SegmentInitialization

noncomputable section

/-- The drive is centered at the dry bridge column in the same modular
    coordinate system as the raw grid oracle. -/
def driveColumn {n : ℕ} (x : ZMod n) : ℝ :=
  (√2/(n : ℝ))*sin (-(2*π*(x.val : ℝ))/(n : ℝ))

def drive {n : ℕ} (p : Vertex n) : ℝ := driveColumn p.1

/-- The physical unit-horizontal-wave eigenvalue of the unweighted grid. -/
def driveEigenvalue (n : ℕ) : ℝ :=
  4*(n : ℝ)^2*sin (π/(n : ℝ))^2

/-- The two opposite sites read by the original lattice contact functional. -/
def contactColumn {n : ℕ} (x : ZMod n) : ℝ :=
  (n : ℝ)*((if x = -1 then 1 else 0)-(if x = 1 then 1 else 0))

def pointLoad {n : ℕ} (m : ZMod n) (p : Vertex n) : ℝ :=
  if p.2 = m then contactColumn p.1 else 0

def complexify {n : ℕ} (f : Vertex n → ℝ) : Vertex n → ℂ :=
  fun p => (f p : ℂ)

def columnInner {I : Type*} [Fintype I] (f g : I → ℂ) : ℂ :=
  ∑ i, conj (f i)*g i

theorem pointLoad_pairing {n : ℕ} [NeZero n] (m : ZMod n) (u : Vertex n → ℝ) :
    pairing (pointLoad m) u = contactGradient m u := by
  rw [pairing, Fintype.sum_prod_type]
  simp only [pointLoad, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold contactColumn contactGradient
  simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The full sesquilinear Parseval identity retains the cardinality factor,
    so no mode multiplicity is absorbed into a readout coefficient. -/
theorem pair_parseval {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
    (∑ j, conj (𝓕 f j)*𝓕 g j) = (n : ℂ)*∑ x, conj (f x)*g x := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have inv (x : ZMod n) : (∑ j, ZMod.stdAddChar (j*x)*𝓕 g j) = (n : ℂ)*g x := by
    have h := congrFun (ZMod.dft.symm_apply_apply g) x
    rw [ZMod.invDFT_apply] at h
    exact (inv_mul_eq_iff_eq_mul₀ hn).mp (by simpa only [smul_eq_mul] using h)
  have hc (j : ZMod n) : conj (𝓕 f j) =
      ∑ x, conj (f x)*ZMod.stdAddChar (j*x) := by
    rw [ZMod.dft_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, map_mul, char_conj, neg_neg, mul_comm x j, mul_comm]
  calc
    _ = ∑ j, ∑ x, conj (f x)*(ZMod.stdAddChar (j*x)*𝓕 g j) := by
      simp only [hc, Finset.sum_mul, mul_assoc]
    _ = ∑ x, conj (f x)*((n : ℂ)*g x) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, inv]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem modal_parseval {n : ℕ} [NeZero n] (f g : Vertex n → ℂ) :
    (∑ j : ZMod n, columnInner (modalColumn j f) (modalColumn j g)) =
      (n : ℂ)*columnInner f g := by
  unfold columnInner modalColumn
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => pair_parseval _ _

theorem real_pairing_modes {n : ℕ} [NeZero n] (f g : Vertex n → ℝ) :
    pairing f g =
      ((∑ j : ZMod n, columnInner (modalColumn j (complexify f))
        (modalColumn j (complexify g))).re)/(n : ℝ) := by
  rw [modal_parseval]
  have hg : columnInner (complexify f) (complexify g) = (pairing f g : ℂ) := by
    simp only [columnInner, complexify, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, pairing]
  rw [hg, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    zero_mul, sub_zero]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn]

/-- Transforming the row-constant drive gives just the original horizontal
    array at mode zero, scaled by the vertical cardinality. -/
theorem drive_mode {n : ℕ} [NeZero n] (j : ZMod n) (x : ZMod n) :
    modalColumn j (complexify drive) x =
      if j = 0 then (n : ℂ)*(driveColumn x : ℂ) else 0 := by
  rw [modalColumn, ZMod.dft_apply]
  simp only [complexify, drive, smul_eq_mul, ← Finset.sum_mul, ← mul_neg]
  by_cases hj : j = 0
  · simp [hj]
  · rw [ite_eq_right hj]
    have h : (∑ y : ZMod n, ZMod.stdAddChar (y * -j)) = 0 := by
      simp_rw [mul_comm _ (-j)]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n (neg_ne_zero.mpr hj))
    rw [h,zero_mul]

/-- The marked row becomes a unit phase times the same horizontal point
    source in every vertical Fourier block. -/
theorem point_mode {n : ℕ} [NeZero n] (m j : ZMod n) (x : ZMod n) :
    modalColumn j (complexify (pointLoad m)) x =
      ZMod.stdAddChar (-(m*j))*(contactColumn x : ℂ) := by
  rw [modalColumn, ZMod.dft_apply]
  simp only [complexify, pointLoad, apply_ite Complex.ofReal, Complex.ofReal_zero,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Public horizontal unweighted operator in the indicated vertical mode. -/
def Bmode {n : ℕ} [NeZero n] (j : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  (unweighted j).map Complex.ofReal

/-- Symmetric operator on the original lattice, with the two-sided
    unweighted factors represented explicitly. -/
def Bgrid {n : ℕ} (f : Vertex n → ℂ) : Vertex n → ℂ :=
  latticeAction (fun _ => 1) (fun _ => 1) f

theorem Bgrid_mode {n : ℕ} [NeZero n] (j : ZMod n) (f : Vertex n → ℂ) :
    modalColumn j (Bgrid f) = (Bmode j).mulVec (modalColumn j f) :=
  funext (physical_unweighted_mode j f)

def Tmode {n : ℕ} [NeZero n] (τ : ℝ) (j : ZMod n) : Matrix (ZMod n) (ZMod n) ℂ :=
  (modalMatrix τ j).map Complex.ofReal

/-- Dephase the contact solution; the prescribed marked row disappears
    from the RHS of every modal solve. -/
def publicContactMode {n : ℕ} [NeZero n] (m j : ZMod n) (y : Vertex n → ℝ) :
    ZMod n → ℂ :=
  ZMod.stdAddChar (m*j) • modalColumn j (complexify y)

theorem contact_mode_rhs {n : ℕ} [NeZero n] (τ : ℝ) (m j : ZMod n) (y : Vertex n → ℝ)
    (solve : latticeContactOperator τ (complexify y) = Bgrid (complexify (pointLoad m))) :
    (Tmode τ j).mulVec (publicContactMode m j y) =
      (Bmode j).mulVec (fun x => (contactColumn x : ℂ)) := by
  have h := congrArg (modalColumn j) solve
  rw [physical_contact_mode, Bgrid_mode] at h
  change (Tmode τ j).mulVec (modalColumn j (complexify y)) = _ at h
  have hp : modalColumn j (complexify (pointLoad m)) =
      ZMod.stdAddChar (-(m*j)) • (fun x => (contactColumn x : ℂ)) := funext (point_mode m j)
  unfold publicContactMode
  rw [Matrix.mulVec_smul, h, hp, Matrix.mulVec_smul, smul_smul,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul]

theorem drive_mode_rhs {n : ℕ} [NeZero n] (τ : ℝ) (y : Vertex n → ℝ)
    (solve : latticeContactOperator τ (complexify y) = Bgrid (complexify drive)) :
    (Tmode τ (0 : ZMod n)).mulVec (modalColumn 0 (complexify y)) =
      (n : ℂ) • (Bmode (0 : ZMod n)).mulVec (fun x => (driveColumn x : ℂ)) := by
  have h := congrArg (modalColumn (0 : ZMod n)) solve
  rw [physical_contact_mode, Bgrid_mode] at h
  change (Tmode τ (0 : ZMod n)).mulVec (modalColumn 0 (complexify y)) = _ at h
  have hp : modalColumn (0 : ZMod n) (complexify drive) =
      (n : ℂ) • (fun x => (driveColumn x : ℂ)) := by
    funext x
    simp only [drive_mode, ite_true, Pi.smul_apply, smul_eq_mul]
  rw [hp, Matrix.mulVec_smul] at h
  exact h

/-- Exact output of the public modal load/observation pair for one contact
    mode. The right-hand side is the same at every candidate row. -/
def contactGram {n : ℕ} [NeZero n] (j : ZMod n) (u : ZMod n → ℂ) : ℂ :=
  columnInner (fun x => (contactColumn x : ℂ)) ((Bmode j).mulVec u)

theorem contact_pair_modes {n : ℕ} [NeZero n] (m : ZMod n) (y : Vertex n → ℝ) :
    columnInner (complexify (pointLoad m)) (Bgrid (complexify y)) =
      (∑ j : ZMod n, contactGram j (publicContactMode m j y))/(n : ℂ) := by
  have h := modal_parseval (complexify (pointLoad m)) (Bgrid (complexify y))
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine (eq_div_iff hn).2 ?_
  rw [mul_comm _ (n : ℂ), ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bgrid_mode,contactGram,publicContactMode,Matrix.mulVec_smul]
  unfold columnInner
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [point_mode, map_mul, char_conj, neg_neg, Complex.conj_ofReal,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- A readout against the physical drive sees only the actual zero mode. -/
theorem drive_pair_mode {n : ℕ} [NeZero n] (u : Vertex n → ℂ) :
    columnInner (complexify drive) u =
      columnInner (fun x => (driveColumn x : ℂ)) (modalColumn 0 u) := by
  have h := modal_parseval (complexify (drive (n := n))) u
  rw [Finset.sum_eq_single (0 : ZMod n)] at h
  · have he :
        columnInner (modalColumn 0 (complexify (drive (n := n)))) (modalColumn 0 u) =
          (n : ℂ)*columnInner (fun x => (driveColumn x : ℂ)) (modalColumn 0 u) := by
      unfold columnInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [drive_mode, ite_true, map_mul, map_natCast, Complex.conj_ofReal, mul_assoc]
    rw [he] at h
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) h).symm
  · intro j _ hj
    simp only [columnInner, drive_mode, hj, ite_false, map_zero, zero_mul, Finset.sum_const_zero]
  · simp

/-- The three exact assembled quantities for the two public-response
    solves. Their definitions use the original grid pairing and the
    original two-site contact, before any grouping or rounding. -/
theorem assembled_readouts {n : ℕ} [NeZero n] (m : ZMod n)
    (u₀ u₁ : Vertex n → ℝ) :
    columnInner (complexify (drive (n := n))) (complexify u₀) =
        columnInner (fun x => (driveColumn x : ℂ)) (modalColumn 0 (complexify u₀)) ∧
    columnInner (complexify (pointLoad m)) (Bgrid (complexify u₁)) =
        (∑ j : ZMod n, contactGram j (publicContactMode m j u₁))/(n : ℂ) ∧
    columnInner (complexify (drive (n := n))) (Bgrid (complexify u₁))/(√(driveEigenvalue n) : ℂ) =
        columnInner (fun x => (driveColumn x : ℂ))
          ((Bmode (0 : ZMod n)).mulVec (publicContactMode m 0 u₁))/(√(driveEigenvalue n) : ℂ) := by
  refine ⟨drive_pair_mode _, contact_pair_modes _ _, ?_⟩
  rw [drive_pair_mode, Bgrid_mode, publicContactMode, mul_zero, AddChar.map_zero_eq_one, one_smul]

private theorem drive_char_im {n : ℕ} [NeZero n] (x : ZMod n) :
    driveColumn x = -(√2/(n : ℝ))*(ZMod.stdAddChar x).im := by
  rw [driveColumn, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : 2*(π : ℂ)*Complex.I*(x.val : ℂ)/(n : ℂ) =
      (↑(2*π*(x.val : ℝ)/(n : ℝ)) : ℂ)*Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im, neg_div, Real.sin_neg]
  ring

theorem zero_symbol {n : ℕ} [NeZero n] : verticalSymbol (0 : ZMod n) = 0 := by
  simp [verticalSymbol, AddChar.map_zero_eq_one]

/-- The actual sine drive has the wave-one eigenvalue of the physical
    unweighted difference operator. -/
theorem drive_column_eigen {n : ℕ} [NeZero n] (hn : n ≠ 1) :
    (unweighted (0 : ZMod n)).mulVec driveColumn =
      driveEigenvalue n • (driveColumn : ZMod n → ℝ) := by
  funext x
  have hc :
      (2 : ℂ)*ZMod.stdAddChar x-ZMod.stdAddChar (x+1)-ZMod.stdAddChar (x-1) =
        (verticalSymbol (1 : ZMod n) : ℂ)*ZMod.stdAddChar x := by
    rw [sub_eq_add_neg x 1, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, symbol_complex]
    ring
  have hi := congrArg Complex.im hc
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi
  norm_num at hi
  have hν : (n : ℝ)^2*verticalSymbol (1 : ZMod n) = driveEigenvalue n := by
    rw [symbol_formula, ZMod.val_one'' hn, Nat.cast_one, mul_one, driveEigenvalue]
    ring
  rw [unweighted_apply, zero_symbol, add_zero, Pi.smul_apply, smul_eq_mul, ← hν]
  simp_rw [drive_char_im]
  linear_combination (n : ℝ)^2*(-(√2/(n : ℝ)))*hi

/-- Pairing against the shifted unweighted matrix may be moved to the
    original load, so the observable column is itself a public stencil. -/
theorem unweighted_symmetric {n : ℕ} [NeZero n] (j x y : ZMod n) :
    unweighted j x y = unweighted j y x := by
  have h₁ : (y = x+1) ↔ (x = y-1) := by
    exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h₂ : (y = x-1) ↔ (x = y+1) := by
    exact ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [unweighted,h₁,h₂,eq_comm (a := y) (b := x)]
  ring

def realColumnPair {I : Type*} [Fintype I] (f g : I → ℝ) : ℝ := ∑ i, f i*g i

theorem unweighted_move {n : ℕ} [NeZero n] (j : ZMod n) (f g : ZMod n → ℝ) :
    realColumnPair f ((unweighted j).mulVec g) =
      realColumnPair ((unweighted j).mulVec f) g := by
  unfold realColumnPair Matrix.mulVec dotProduct
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [unweighted_symmetric j y x]
  ring

theorem re_mulVec {I : Type*} [Fintype I] (M : Matrix I I ℝ) (u : I → ℂ) (i : I) :
    ((M.map Complex.ofReal).mulVec u i).re = M.mulVec (fun x => (u x).re) i := by
  change (RCLike.reLm (K := ℂ)) (∑ x, (↑(M i x) : ℂ)*u x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((↑(M i x) : ℂ)*u x).re = M i x*(u x).re
  simp [Complex.mul_re]

theorem re_columnInner {I : Type*} [Fintype I] (f : I → ℝ) (u : I → ℂ) :
    (columnInner (fun i => (f i : ℂ)) u).re = realColumnPair f (fun i => (u i).re) := by
  change (RCLike.reLm (K := ℂ)) (∑ i, conj (f i : ℂ)*u i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (conj (f i : ℂ)*u i).re = f i*(u i).re
  simp [Complex.mul_re]

/-- Use the actual real coordinates of the dephased mode. The initialized
    right-hand side and observation are concrete real stencil columns. -/
theorem real_contact_mode_rhs {n : ℕ} [NeZero n] (τ : ℝ) (m j : ZMod n) (y : Vertex n → ℝ)
    (solve : latticeContactOperator τ (complexify y) = Bgrid (complexify (pointLoad m))) :
    (modalMatrix τ j).mulVec (fun x => (publicContactMode m j y x).re) =
      (unweighted j).mulVec contactColumn := by
  funext x
  have h := congrArg (fun v : ZMod n → ℂ => (v x).re) (contact_mode_rhs τ m j y solve)
  change (((modalMatrix τ j).map Complex.ofReal).mulVec (publicContactMode m j y) x).re =
    (((unweighted j).map Complex.ofReal).mulVec (fun i => (contactColumn i : ℂ)) x).re at h
  simpa only [re_mulVec, Complex.ofReal_re] using h

/-- The two tested inverse actions and the contact Gram sum are the three
    real physical readouts. The drive carries no nonzero vertical term. -/
theorem real_assembled_readouts {n : ℕ} [NeZero n] (m : ZMod n) (u₀ u₁ : Vertex n → ℝ) :
    pairing (drive (n := n)) u₀ =
        realColumnPair driveColumn (fun x => (modalColumn 0 (complexify u₀) x).re) ∧
    (columnInner (complexify (pointLoad m)) (Bgrid (complexify u₁))).re =
        (∑ j : ZMod n, realColumnPair ((unweighted j).mulVec contactColumn)
          (fun x => (publicContactMode m j u₁ x).re))/(n : ℝ) ∧
    (columnInner (complexify (drive (n := n))) (Bgrid (complexify u₁))).re/√(driveEigenvalue n) =
        realColumnPair ((unweighted (0 : ZMod n)).mulVec driveColumn)
          (fun x => (publicContactMode m 0 u₁ x).re)/√(driveEigenvalue n) := by
  obtain ⟨h₀,h₁,_⟩ := assembled_readouts m u₀ u₁
  constructor
  · have h := congrArg Complex.re h₀
    rw [re_columnInner] at h
    have hg : columnInner (complexify (drive (n := n))) (complexify u₀) =
        (pairing drive u₀ : ℂ) := by
      simp only [columnInner, complexify, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, pairing]
    rw [hg,Complex.ofReal_re] at h
    exact h
  · constructor
    · rw [h₁, Complex.div_natCast_re]
      have hs :
          (∑ j : ZMod n, contactGram j (publicContactMode m j u₁)).re =
            ∑ j : ZMod n, realColumnPair ((unweighted j).mulVec contactColumn)
              (fun x => (publicContactMode m j u₁ x).re) := by
        change (RCLike.reLm (K := ℂ)) (∑ j, contactGram j (publicContactMode m j u₁)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (contactGram j (publicContactMode m j u₁)).re = _
        simp only [contactGram, re_columnInner, Bmode, re_mulVec]
        exact unweighted_move _ _ _
      rw [hs]
    · rw [drive_pair_mode, Bgrid_mode, re_columnInner]
      simp only [Bmode, re_mulVec, publicContactMode, mul_zero, AddChar.map_zero_eq_one, one_smul]
      rw [unweighted_move]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalLoads
