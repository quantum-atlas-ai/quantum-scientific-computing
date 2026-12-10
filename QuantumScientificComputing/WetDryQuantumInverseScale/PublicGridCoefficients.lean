module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicRotor
public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalStencil
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The normalized modal stencil uses a cubic polynomial in the vertical
symbol. Its coefficients use the original two directed mobility words in
each row. Exactly nine terms describe the product B K B.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicGridCoefficients

open GridOracle SegmentInitialization CylinderFourier
open MeteredBitRuntime (Run)
open BoundedSchurWord (Slot)
open SegmentGenerator (addSlots addSlots_bounded)
open PublicFixedPoint
open ModalRankReadout (chain chain_bounded)

structure Linear where
  constant : ℤ
  symbol : ℤ

structure Cubic where
  constant : ℤ
  first : ℤ
  second : ℤ
  third : ℤ

def plus (a b : Cubic) : Cubic :=
  ⟨a.constant+b.constant,a.first+b.first,a.second+b.second,a.third+b.third⟩

def product (a b c : Linear) : Cubic :=
  let x := a.constant*b.constant
  let y := a.constant*b.symbol+a.symbol*b.constant
  let z := a.symbol*b.symbol
  ⟨x*c.constant,x*c.symbol+y*c.constant,y*c.symbol+z*c.constant,z*c.symbol⟩

noncomputable def Linear.eval (p : Linear) (x : ℝ) : ℝ := p.constant+p.symbol*x

noncomputable def Cubic.eval (p : Cubic) (x : ℝ) : ℝ :=
  p.constant+x*(p.first+x*(p.second+x*p.third))

/-- Horner evaluation of the emitted coefficients preserves sums. -/
theorem eval_plus (a b : Cubic) (x : ℝ) : (plus a b).eval x = a.eval x+b.eval x := by
  simp only [plus,Cubic.eval,Int.cast_add]
  ring

/-- The emitted cubic is the exact product of the three local factors. -/
theorem eval_product (a b c : Linear) (x : ℝ) :
    (product a b c).eval x = a.eval x*b.eval x*c.eval x := by
  simp only [product,Cubic.eval,Linear.eval,Int.cast_mul,Int.cast_add]
  ring

def numerator {n : ℕ} (dir : Bool) (x : ZMod n) : ℤ :=
  let word := rawWord none (dir,x,0)
  (if word 0 then 1 else 0)+(if word 3 then 8 else 0)

/-- Edge numerators divide by eight to give the original decoded words. -/
theorem numerator_eq {n : ℕ} (dir : Bool) (x : ZMod n) :
    (numerator dir x : ℝ) = 8*GridOracle.decode (rawWord none (dir,x,0)) := by
  unfold numerator GridOracle.decode
  split <;> split <;> norm_num [*]

def wetCoeff {n : ℕ} (x y : ZMod n) : Linear :=
  let a := numerator false x
  let b := numerator false (x-1)
  let v := numerator true x
  ⟨(if y=x then a+b else 0)-(if y=x+1 then a else 0)-(if y=x-1 then b else 0),
    if y=x then v else 0⟩

def middle : Linear := ⟨2,1⟩
def side : Linear := ⟨-1,0⟩

def bandCoeff {n : ℕ} (x y : ZMod n) : Linear :=
  ⟨(if y=x then 2 else 0)-(if y=x+1 then 1 else 0)-(if y=x-1 then 1 else 0),
    if y=x then 1 else 0⟩

@[simp] theorem eval_middle (u : ℝ) : middle.eval u = 2+u := by simp [middle,Linear.eval]
@[simp] theorem eval_side (u : ℝ) : side.eval u = -1 := by simp [side,Linear.eval]

/-- Unweighted local coefficients evaluated at the physical symbol. -/
theorem bandCoeff_eq {n : ℕ} [NeZero n] (j x y : ZMod n) :
    (unweighted j) x y = (n : ℝ)^2*(bandCoeff x y).eval (verticalSymbol j) := by
  unfold unweighted bandCoeff Linear.eval
  split <;> split <;> split <;> push_cast <;> ring

/-- Wet local coefficients use the exact cubic mobility in the grid. -/
theorem wetCoeff_eq {n : ℕ} [NeZero n] (j x y : ZMod n) :
    8*(wet j) x y = (n : ℝ)^2*(wetCoeff x y).eval (verticalSymbol j) := by
  simp only [wet,wetCoeff,Linear.eval,Int.cast_sub,Int.cast_ite,Int.cast_add,Int.cast_zero,
    numerator_eq,horizontalMobility,verticalMobility]
  split <;> split <;> split <;> ring

/-- Coefficients of the normalized three-column product, respecting
    the order of both periodic neighbours even when addresses wrap. -/
def cubicCoeff {n : ℕ} (x y : ZMod n) : Cubic :=
  let row := fun a c => plus
    (plus (product c (wetCoeff a y) middle) (product c (wetCoeff a (y+1)) side))
    (product c (wetCoeff a (y-1)) side)
  plus (plus (row x middle) (row (x+1) side)) (row (x-1) side)

/-- The stencil expression is exactly the physical modal matrix. This
    equation needs no traversal over the full lattice. -/
theorem modal_coeff_eq {n : ℕ} [NeZero n] (j x y : ZMod n) :
    modalMatrix 64 j x y = (n : ℝ)^2*(bandCoeff x y).eval (verticalSymbol j)+
      8*(n : ℝ)^6*(cubicCoeff x y).eval (verticalSymbol j) := by
  let f : ZMod n → ℝ := fun z => if z = y then 1 else 0
  have hδ (M : Matrix (ZMod n) (ZMod n) ℝ) (a : ZMod n) : M.mulVec f a = M a y := by
    simp only [Matrix.mulVec,dotProduct,f,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h := modalMatrix_apply 64 j f x
  rw [hδ,hδ] at h
  have he (a : ZMod n) : (wet j).mulVec ((unweighted j).mulVec f) a =
      (n : ℝ)^2*((2+verticalSymbol j)*wet j a y-wet j a (y+1)-wet j a (y-1)) := by
    have hu : (unweighted j).mulVec f = fun b => unweighted j b y := funext (hδ _)
    rw [hu]
    have hs : (fun b : ZMod n => unweighted j b y) = (unweighted j).mulVec
        (fun b => if b=y then 1 else 0) := (funext (hδ _)).symm
    have hh : ((wet j)*unweighted j).transpose.mulVec (fun b => if b=a then 1 else 0) y =
        (wet j).mulVec (fun b => unweighted j b y) a := by
      unfold Matrix.mulVec dotProduct
      rw [← Matrix.mul_apply]
      simp only [Matrix.transpose_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
    have hb : ((wet j)*unweighted j).transpose = (unweighted j)*(wet j).transpose := by
      rw [Matrix.transpose_mul]
      congr 1
      ext u v
      exact PhysicalModalLoads.unweighted_symmetric j _ _
    rw [← hh,hb,← Matrix.mulVec_mulVec,unweighted_apply]
    have hz (b : ZMod n) :
        ((wet j).transpose).mulVec (fun c => if c=a then 1 else 0) b = wet j a b := by
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [hz]
  rw [unweighted_apply,he,he,he,bandCoeff_eq] at h
  rw [h]
  simp only [cubicCoeff,eval_plus,eval_product,eval_middle,eval_side]
  have eqwet (a b : ZMod n) :
      wet j a b = (n : ℝ)^2*(wetCoeff a b).eval (verticalSymbol j)/8 := by
    linarith only [wetCoeff_eq j a b]
  simp only [eqwet]
  ring

/-- Quadratic precision leaves room for the square-root initialization
    and all six-pivot updates along a segment dependency path. -/
def precision (k : ℕ) : ℕ := 4096*(k+2)^2

/-- The public precision fits in the same bounded slots as Schur storage. -/
theorem precision_fits (k : ℕ) : precision k+2 ≤ PublicSegmentSchedule.width k := by
  unfold precision PublicSegmentSchedule.width
  have h : 0 < (k+2)^2 := by positivity
  omega

def literal (k : ℕ) (z : ℤ) : Slot (PublicSegmentSchedule.width k) :=
  signedScalar _ (z<0) (z.natAbs*2^(precision k+1))

def literalRun (k : ℕ) (z : ℤ) : Run (Option (Slot (PublicSegmentSchedule.width k))) :=
  ⟨some (literal k z),operationBound (PublicSegmentSchedule.width k)⟩

/-- Binary shifts of the decoded magnitude account for all added digits
    and the destination resize. -/
def shiftRun {w : ℕ} (b : ℕ) (x : Slot w) : Run (Option (Slot w)) :=
  let q := ⟨x.code.negative,MeteredSquareRoot.padLow b x.code.magnitude⟩
  let a := BoundedSchurWord.pack w q
  ⟨a.value,a.work+8*(b+1)⟩

theorem shift_bounded {w : ℕ} (b : ℕ) (x : Slot w) (h : b ≤ w) :
    (shiftRun b x).work ≤ operationBound w := by
  dsimp only [shiftRun]
  rw [BoundedSchurWord.pack_cost,MeteredSquareRoot.padLow_width]
  have hx := x.bounded
  unfold operationBound
  nlinarith

/-- One paid Horner row. Both operands of the product are the emitted
    slots, and the coefficient is converted at the same precision. -/
def horner (k : ℕ) (x acc : Slot (PublicSegmentSchedule.width k)) (z : ℤ) :
    Run (Option (Slot (PublicSegmentSchedule.width k))) :=
  chain (fixedProduct (precision k) x acc) fun a =>
  chain (literalRun k z) fun c => addSlots a c

set_option maxRecDepth 4096 in
theorem horner_bounded (k : ℕ) (x acc : Slot (PublicSegmentSchedule.width k)) (z : ℤ) :
    (horner k x acc z).work ≤ 3*operationBound (PublicSegmentSchedule.width k)+2 := by
  let b := operationBound (PublicSegmentSchedule.width k)
  have hl (a c : Slot (PublicSegmentSchedule.width k)) : (addSlots a c).work ≤ b := by
    have h := addSlots_bounded a c
    unfold b operationBound
    nlinarith
  have ht (a : Slot (PublicSegmentSchedule.width k)) :
      (chain (literalRun k z) (addSlots a)).work ≤ b+b+1 :=
    chain_bounded (literalRun k z) (addSlots a) b (hl a)
  have h := chain_bounded (fixedProduct (precision k) x acc) _ (b+b+1) ht
  have hp : (fixedProduct (precision k) x acc).work ≤ b :=
    product_bounded (precision k) x acc (precision_fits k)
  change _ ≤ 3*b+2
  exact h.trans (by omega)

/-- Three paid Horner rows evaluate the cubic from the local stencil. -/
def evalCubic (k : ℕ) (x : Slot (PublicSegmentSchedule.width k)) (p : Cubic) :
    Run (Option (Slot (PublicSegmentSchedule.width k))) :=
  chain (literalRun k p.third) fun a =>
  chain (horner k x a p.second) fun b =>
  chain (horner k x b p.first) fun c =>
  horner k x c p.constant

theorem evalCubic_bounded (k : ℕ) (x : Slot (PublicSegmentSchedule.width k)) (p : Cubic) :
    (evalCubic k x p).work ≤ 10*operationBound (PublicSegmentSchedule.width k)+9 := by
  let b := operationBound (PublicSegmentSchedule.width k)
  have h₁ (a : Slot (PublicSegmentSchedule.width k)) :
      (chain (horner k x a p.first) (fun c => horner k x c p.constant)).work ≤ 6*b+5 := by
    have hh := chain_bounded (horner k x a p.first) _ (3*b+2)
      (fun c => horner_bounded k x c p.constant)
    have ht : (horner k x a p.first).work ≤ 3*b+2 := horner_bounded k x a p.first
    exact hh.trans (by omega)
  have h₂ (a : Slot (PublicSegmentSchedule.width k)) :
      (chain (horner k x a p.second) (fun c =>
        chain (horner k x c p.first) (fun d => horner k x d p.constant))).work ≤ 9*b+8 := by
    have hh := chain_bounded (horner k x a p.second) _ (6*b+5) h₁
    have ht : (horner k x a p.second).work ≤ 3*b+2 := horner_bounded k x a p.second
    exact hh.trans (by omega)
  have h := chain_bounded (literalRun k p.third) _ (9*b+8) h₂
  change _ ≤ 10*b+9
  exact h.trans (by change b+(9*b+8)+1 ≤ _; omega)

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicGridCoefficients
