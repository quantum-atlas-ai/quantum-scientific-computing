module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurReplay
public import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderFourier
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

Initialize the affine records from the public finite-difference matrix and
its actual load and observation columns. Exact reads follow by replay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization

open scoped BigOperators
open SchurTrace GridOracle CylinderFourier

noncomputable section

/-- The exact public raw-edge conductance of the outgoing horizontal bond. -/
def horizontalMobility {n : ℕ} (x : ZMod n) : ℝ :=
  decode (rawWord none (false,x,0))

/-- The exact public conductance of the vertical bond, constant on a column. -/
def verticalMobility {n : ℕ} (x : ZMod n) : ℝ :=
  decode (rawWord none (true,x,0))

/-- The shifted periodic unweighted Laplacian in one vertical frequency. -/
def unweighted {n : ℕ} (j : ZMod n) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  fun x y => (n : ℝ)^2 * ((2+verticalSymbol j)*(if y = x then 1 else 0) -
    (if y = x+1 then 1 else 0) - (if y = x-1 then 1 else 0))

/-- The shifted periodic cubic operator in the same frequency. Both
    horizontal bonds are selected by their actual oriented edge addresses. -/
def wet {n : ℕ} (j : ZMod n) [NeZero n] : Matrix (ZMod n) (ZMod n) ℝ :=
  fun x y => (n : ℝ)^2 *
    ((horizontalMobility x+horizontalMobility (x-1)+verticalSymbol j*verticalMobility x) *
      (if y = x then 1 else 0) -
      horizontalMobility x*(if y = x+1 then 1 else 0) -
      horizontalMobility (x-1)*(if y = x-1 then 1 else 0))

theorem unweighted_apply {n : ℕ} [NeZero n] (j : ZMod n) (f : ZMod n → ℝ) (x : ZMod n) :
    (unweighted j).mulVec f x =
      (n : ℝ)^2*((2+verticalSymbol j)*f x-f (x+1)-f (x-1)) := by
  unfold Matrix.mulVec dotProduct unweighted
  simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem wet_apply {n : ℕ} [NeZero n] (j : ZMod n) (f : ZMod n → ℝ) (x : ZMod n) :
    (wet j).mulVec f x =
      (n : ℝ)^2*(horizontalMobility x*(f x-f (x+1)) +
        horizontalMobility (x-1)*(f x-f (x-1)) + verticalSymbol j*verticalMobility x*f x) := by
  unfold Matrix.mulVec dotProduct wet
  simp only [mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The symmetric matrix seen by the public contact solve in this frequency. -/
def modalMatrix {n : ℕ} [NeZero n] (τ : ℝ) (j : ZMod n) : Matrix (ZMod n) (ZMod n) ℝ :=
  unweighted j + τ • (unweighted j * wet j * unweighted j)

theorem modalMatrix_apply {n : ℕ} [NeZero n] (τ : ℝ) (j : ZMod n)
    (f : ZMod n → ℝ) (x : ZMod n) :
    (modalMatrix τ j).mulVec f x = (unweighted j).mulVec f x +
      τ*(unweighted j).mulVec ((wet j).mulVec ((unweighted j).mulVec f)) x := by
  simp only [modalMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc]

/-- Include load and observation columns as retained labels. This initial
    augmented matrix consists of the original entries and their signed loads. -/
def augmented {I R : Type*} (operator : Entries I) (load observe : R → I → ℝ)
    (offset : Entries R) : Entries (I ⊕ R)
  | .inl i, .inl j => operator i j
  | .inl i, .inr j => -load j i
  | .inr i, .inl j => observe i j
  | .inr i, .inr j => offset i j

/-- Interiors can never contain the retained load and observation labels. -/
def pivotDomain {I R : Type*} (domain : Finset I) : Finset (I ⊕ R) :=
  domain.map Function.Embedding.inl

/-- Lift the physical solution onto the augmented indices. -/
def extend {I R : Type*} (x : I → ℝ) : I ⊕ R → ℝ
  | .inl i => x i
  | .inr _ => 0

theorem augmented_equation {I R : Type*}
    (operator : Entries I) (load observe : R → I → ℝ) (offset : Entries R) (domain : Finset I)
    (rhs : R) (x : I → ℝ)
    (solve : ∀ i ∈ domain, (∑ k ∈ domain, operator i k*x k) = load rhs i) :
    ∀ i ∈ pivotDomain (R := R) domain,
      affineRow (augmented operator load observe offset) (pivotDomain domain)
        (extend x) i (.inr rhs) = 0 := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  simp only [affineRow, pivotDomain, Finset.sum_map, Function.Embedding.inl_apply,
    augmented, extend, solve j hj, neg_add_cancel]

theorem augmented_observation {I R : Type*}
    (operator : Entries I) (load observe : R → I → ℝ) (offset : Entries R) (domain : Finset I)
    (test rhs : R) (x : I → ℝ) :
    affineRow (augmented operator load observe offset) (pivotDomain domain)
      (extend x) (.inr test) (.inr rhs) =
      offset test rhs + ∑ i ∈ domain, observe test i*x i := by
  simp only [affineRow, pivotDomain, Finset.sum_map, Function.Embedding.inl_apply,
    augmented, extend]

/-- Once the ordered segment pivots have removed the interior, the record
    returns the physical tested inverse action; the output equality is a
    consequence of the initialized entries. -/
theorem segmented_exact_readout {I R : Type*} [DecidableEq I] [DecidableEq R]
    (operator : Entries I) (load observe : R → I → ℝ) (offset : Entries R) (domain : Finset I)
    (pivot : ℕ → I ⊕ R) (depth : ℕ) (test rhs : R) (x : I → ℝ)
    (solve : ∀ i ∈ domain, (∑ k ∈ domain, operator i k*x k) = load rhs i)
    (pivots : ∀ t < depth, pivot t ∈ live pivot (pivotDomain domain) t ∧
      exactTrace pivot (augmented operator load observe offset) t (pivot t) (pivot t) ≠ 0)
    (complete : live pivot (pivotDomain domain) depth = ∅) :
    exactTrace pivot (augmented operator load observe offset) depth (.inr test) (.inr rhs) =
      offset test rhs + ∑ i ∈ domain, observe test i*x i := by
  rw [exact_record_output pivot (augmented operator load observe offset) (pivotDomain domain)
    (extend x) depth _ _ pivots (augmented_equation operator load observe offset domain rhs x solve)
    complete, augmented_observation]

/-- For a public frequency the load and observation may be the original
    contact after multiplying by the shifted unweighted lattice operator. -/
theorem modal_contact_readout {n : ℕ} [NeZero n]
    (τ : ℝ) (j : ZMod n) (g x : ZMod n → ℝ)
    (pivot : ℕ → ZMod n ⊕ Unit) (depth : ℕ)
    (solve : (modalMatrix τ j).mulVec x = (unweighted j).mulVec g)
    (pivots : ∀ t < depth, pivot t ∈ live pivot (pivotDomain Finset.univ) t ∧
      exactTrace pivot
        (augmented (modalMatrix τ j) (fun _ : Unit => (unweighted j).mulVec g)
          (fun _ => (unweighted j).mulVec g) (fun _ _ => 0)) t (pivot t) (pivot t) ≠ 0)
    (complete : live pivot (pivotDomain Finset.univ) depth = ∅) :
    exactTrace pivot (augmented (modalMatrix τ j) (fun _ : Unit => (unweighted j).mulVec g)
      (fun _ => (unweighted j).mulVec g) (fun _ _ => 0)) depth (.inr ()) (.inr ()) =
      ∑ i, (unweighted j).mulVec g i*x i := by
  have hr (i : ZMod n) (_ : i ∈ Finset.univ) :
      (∑ k : ZMod n, modalMatrix τ j i k*x k) = (unweighted j).mulVec g i :=
    congrFun solve i
  simpa only [zero_add] using
    segmented_exact_readout (modalMatrix τ j) (fun _ : Unit => (unweighted j).mulVec g)
      (fun _ => (unweighted j).mulVec g) (fun _ _ => 0) Finset.univ pivot depth () () x
      hr pivots complete

open scoped ZMod

/-- The physical nearest-neighbor operator with columnwise horizontal and
    vertical bond weights on the original modular lattice. -/
def latticeAction {n : ℕ} (h v : ZMod n → ℝ)
    (f : Vertex n → ℂ) (p : Vertex n) : ℂ :=
  let x := p.1
  let y := p.2
  (n : ℂ)^2 *
    ((h x : ℂ)*(f (x,y)-f (x+1,y)) +
      (h (x-1) : ℂ)*(f (x,y)-f (x-1,y)) +
      (v x : ℂ)*(2*f (x,y)-f (x,y+1)-f (x,y-1)))

/-- The original empty-oracle weights are constant across rows. -/
theorem horizontal_weight_eq {n : ℕ} (x y : ZMod n) :
    decode (rawWord none (false,x,y)) = horizontalMobility x := rfl

theorem vertical_weight_eq {n : ℕ} (x y : ZMod n) :
    decode (rawWord none (true,x,y)) = verticalMobility x := rfl

/-- Fourier transform only along the periodic direction. -/
def modalColumn {n : ℕ} [NeZero n] (j : ZMod n) (f : Vertex n → ℂ) (x : ZMod n) : ℂ :=
  𝓕 (fun y => f (x,y)) j

theorem modalColumn_latticeAction {n : ℕ} [NeZero n] (h v : ZMod n → ℝ)
    (j : ZMod n) (f : Vertex n → ℂ) (x : ZMod n) :
    modalColumn j (latticeAction h v f) x = (n : ℂ)^2 *
      ((h x : ℂ)*(modalColumn j f x-modalColumn j f (x+1)) +
        (h (x-1) : ℂ)*(modalColumn j f x-modalColumn j f (x-1)) +
        (v x : ℂ)*(verticalSymbol j : ℂ)*modalColumn j f x) := by
  let c := fun y : ZMod n => f (x,y)
  let a := fun y : ZMod n => f (x+1,y)
  let b := fun y : ZMod n => f (x-1,y)
  let d := fun y : ZMod n => 2*f (x,y)-f (x,y+1)-f (x,y-1)
  have he : (fun y => latticeAction h v f (x,y)) =
      (n : ℂ)^2 • ((h x : ℂ) • (c-a) + (h (x-1) : ℂ) • (c-b) + (v x : ℂ) • d) := rfl
  rw [modalColumn, he]
  simp only [map_smul, map_add, map_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul]
  rw [show 𝓕 d j = (verticalSymbol j : ℂ)*modalColumn j f x by
    exact dft_vertical_stencil c j]
  dsimp only [modalColumn, c,a,b]
  ring

/-- The concrete wet modal matrix is the partial Fourier representation of
    the original empty-oracle stencil. -/
theorem physical_wet_mode {n : ℕ} [NeZero n] (j : ZMod n)
    (f : Vertex n → ℂ) (x : ZMod n) :
    modalColumn j (latticeAction horizontalMobility verticalMobility f) x =
      ((wet j).map Complex.ofReal).mulVec (modalColumn j f) x := by
  rw [modalColumn_latticeAction]
  change _ = ∑ y, (↑(wet j x y) : ℂ)*modalColumn j f y
  unfold wet
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The concrete unweighted modal matrix represents the full lattice
    stiffness using the same partial Fourier transform. -/
theorem physical_unweighted_mode {n : ℕ} [NeZero n] (j : ZMod n)
    (f : Vertex n → ℂ) (x : ZMod n) :
    modalColumn j (latticeAction (fun _ => 1) (fun _ => 1) f) x =
      ((unweighted j).map Complex.ofReal).mulVec (modalColumn j f) x := by
  rw [modalColumn_latticeAction]
  change _ = ∑ y, (↑(unweighted j x y) : ℂ)*modalColumn j f y
  unfold unweighted
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, mul_assoc, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The full symmetric finite-difference operator before the public
    frequency split. -/
def latticeContactOperator {n : ℕ} (τ : ℝ) (f : Vertex n → ℂ) :
    Vertex n → ℂ :=
  let B : (Vertex n → ℂ) → Vertex n → ℂ := latticeAction (fun _ => 1) (fun _ => 1)
  let K : (Vertex n → ℂ) → Vertex n → ℂ := latticeAction horizontalMobility verticalMobility
  B f + (τ : ℂ) • B (K (B f))

/-- The actual initialized contact matrix is the Fourier block of the full
    symmetric finite-difference operator, including the product term. -/
theorem physical_contact_mode {n : ℕ} [NeZero n] (τ : ℝ) (j : ZMod n)
    (f : Vertex n → ℂ) :
    modalColumn j (latticeContactOperator τ f) =
      ((modalMatrix τ j).map Complex.ofReal).mulVec (modalColumn j f) := by
  let B : (Vertex n → ℂ) → Vertex n → ℂ := latticeAction (fun _ => 1) (fun _ => 1)
  let K : (Vertex n → ℂ) → Vertex n → ℂ := latticeAction horizontalMobility verticalMobility
  let B' : Matrix (ZMod n) (ZMod n) ℂ := (unweighted j).map Complex.ofReal
  let K' : Matrix (ZMod n) (ZMod n) ℂ := (wet j).map Complex.ofReal
  have hB (u : Vertex n → ℂ) : modalColumn j (B u) = B'.mulVec (modalColumn j u) :=
    funext (physical_unweighted_mode j u)
  have hK (u : Vertex n → ℂ) : modalColumn j (K u) = K'.mulVec (modalColumn j u) :=
    funext (physical_wet_mode j u)
  have hT :
      (modalMatrix τ j).map Complex.ofReal = B' + (τ : ℂ) • (B' * K' * B') := by
    have hprod : (unweighted j * wet j * unweighted j).map Complex.ofReal =
         B' * K' * B' := by
      change (unweighted j * wet j * unweighted j).map Complex.ofRealHom =
        (unweighted j).map Complex.ofRealHom * (wet j).map Complex.ofRealHom *
          (unweighted j).map Complex.ofRealHom
      rw [Matrix.map_mul, Matrix.map_mul]
    ext i l
    change (↑(unweighted j i l + τ * (unweighted j * wet j * unweighted j) i l) : ℂ) =
      B' i l+(τ : ℂ)*(B' * K' * B') i l
    rw [Complex.ofReal_add, Complex.ofReal_mul, ← hprod]
    rfl
  funext x
  have hL : modalColumn j (latticeContactOperator τ f) x =
      modalColumn j (B f) x+(τ : ℂ)*modalColumn j (B (K (B f))) x := by
    change 𝓕 ((fun y : ZMod n => B f (x,y))+
      (τ : ℂ) • (fun y : ZMod n => B (K (B f)) (x,y))) j = _
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hL,hT,hB,hB,hK,hB]
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_mulVec,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.mul_assoc]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentInitialization
