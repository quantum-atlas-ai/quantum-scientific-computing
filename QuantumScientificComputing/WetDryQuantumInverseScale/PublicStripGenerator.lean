module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicSegmentSeed
import Mathlib.Tactic.Positivity

/-!

The four public quadrants are split into two explicit boundary leaves
and an interior built by doubling. The right copy is translated by the
size of the left copy. No list of grid cells is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicStripGenerator

open MeteredBitRuntime (Run)
open BoundedSchurWord (Slot)
open PublicSegmentSchedule (width)
open PublicGridCoefficients (precision precision_fits shiftRun shift_bounded)
open PublicFixedPoint
open PublicSegmentSeed
open SegmentGenerator
open ModalRankReadout (chain chain_bounded)

theorem bind_le {A B : Type} (a : Run (Option A)) (f : A → Run (Option B))
    {x y : ℕ} (hx : a.work ≤ x) (hy : ∀ v, (f v).work ≤ y) :
    (chain a f).work ≤ x+y+1 := (chain_bounded _ _ _ hy).trans (by omega)

structure Segment (k : ℕ) where
  first : ZMod (2^k)
  length : ℕ
  table : Table (width k) 9

abbrev Build (k : ℕ) := Run (Option (Segment k))

def leafSegment (k : ℕ) (m : Mode k) (x : ZMod (2^k)) : Build k :=
  let out := leaf k m x
  ⟨out.value.map (fun table => ⟨x,8,table⟩),out.work+2⟩

theorem leafSegment_bounded (k : ℕ) (m : Mode k) (x : ZMod (2^k)) :
    (leafSegment k m x).work ≤ leafBound k+2 :=
  Nat.add_le_add_right (leaf_bounded k m x) _

/-- Only the adjacent three port rows on either side of a cut can have
    coefficients across that cut. -/
def seamCell (k : ℕ) (m : Mode k) (a b : Segment k) (i j : Fin 15) : Result k :=
  if 3 ≤ i.val ∧ i.val < 6 ∧ 6 ≤ j.val ∧ j.val < 9 then
    matrixEntry k m (a.first+(a.length-6+i.val : ℕ)) (b.first+(j.val-6 : ℕ))
  else if 6 ≤ i.val ∧ i.val < 9 ∧ 3 ≤ j.val ∧ j.val < 6 then
    matrixEntry k m (b.first+(i.val-6 : ℕ)) (a.first+(a.length-6+j.val : ℕ))
  else skip k

theorem seamCell_bounded (k : ℕ) (m : Mode k) (a b : Segment k) (i j : Fin 15) :
    (seamCell k m a b i j).work ≤ 18*operationBound (width k)+32 := by
  unfold seamCell
  split
  · exact matrixEntry_bounded _ _ _ _
  · split
    · exact matrixEntry_bounded _ _ _ _
    · dsimp only [skip]
      omega

def connect (k : ℕ) (m : Mode k) (a b : Segment k) : Build k :=
  chain (fill (seamCell k m a b) (cells 15) (blank (width k) 15)) fun seam =>
    let out := merge a.table b.table seam
    ⟨out.value.map (fun table => ⟨a.first,a.length+b.length,table⟩),out.work+16⟩

def connectBound (k : ℕ) : ℕ :=
  2+225*(18*operationBound (width k)+100)+mergeBound (width k)+16

theorem connect_bounded (k : ℕ) (m : Mode k) (a b : Segment k) :
    (connect k m a b).work ≤ connectBound k := by
  have h := fill_bounded _ (seamCell_bounded k m a b) (cells 15) (blank (width k) 15)
  rw [cells_length] at h
  have hs (seam : Table (width k) 15) := Nat.add_le_add_right
    (merge_bounded a.table b.table seam) 16
  have ha := bind_le (fill (seamCell k m a b) (cells 15) (blank (width k) 15))
    (fun seam =>
      let out := merge a.table b.table seam
      (⟨out.value.map (fun table => ⟨a.first,a.length+b.length,table⟩),out.work+16⟩ : Build k)) h hs
  exact ha.trans (by unfold connectBound; omega)

def translate (k : ℕ) (m : Mode k) (a : Segment k) : Build k :=
  if m.j=0 then
    chain (phase k m.global (a.length : ZMod (2^k))) fun rot =>
      let out := SegmentBasisRotation.rotate k rot a.table
      ⟨out.value.map (fun table => ⟨a.first+(a.length : ℕ),a.length,table⟩),out.work+16⟩
  else ⟨some {a with first := a.first+(a.length : ℕ)},16⟩

def translateBound (k : ℕ) : ℕ := phaseBound k+SegmentBasisRotation.rotateBound k+17

theorem translate_bounded (k : ℕ) (m : Mode k) (a : Segment k) :
    (translate k m a).work ≤ translateBound k := by
  unfold translate translateBound
  split
  · have h := bind_le (phase k m.global (a.length : ZMod (2^k)))
      (fun rot =>
        let out := SegmentBasisRotation.rotate k rot a.table
        (⟨out.value.map (fun table => ⟨a.first+(a.length : ℕ),a.length,table⟩),out.work+16⟩ : Build k))
      (phase_bounded k m.global (a.length : ZMod (2^k))) (fun r =>
        Nat.add_le_add_right (SegmentBasisRotation.rotate_bounded k r a.table) 16)
    exact h.trans (by omega)
  · dsimp only []
    omega

def double (k : ℕ) (m : Mode k) (a : Segment k) : Build k :=
  chain (translate k m a) (connect k m a)

theorem double_bounded (k : ℕ) (m : Mode k) (a : Segment k) :
    (double k m a).work ≤ translateBound k+connectBound k+1 :=
  bind_le _ _ (translate_bounded k m a) (connect_bounded k m a)

/-- One recursion on half of the number of blocks. The even part uses
    the translated record; an odd last block is initialized at its own
    absolute position. The fuel enforces the public depth. -/
def uniform (k : ℕ) (m : Mode k) (first : ZMod (2^k)) :
    ℕ → ℕ → Build k
  | 0, b => if b=1 then leafSegment k m first else ⟨none,1⟩
  | fuel+1, b =>
    if b ≤ 1 then
      if b=1 then leafSegment k m first else ⟨none,1⟩
    else
      chain (uniform k m first fuel (b/2)) fun a =>
      chain (double k m a) fun grown =>
      if b%2=0 then ⟨some grown,16⟩ else
        chain (leafSegment k m (grown.first+(grown.length : ℕ))) (connect k m grown)

def uniformStep (k : ℕ) : ℕ :=
  translateBound k+2*connectBound k+leafBound k+24

theorem uniform_bounded (k : ℕ) (m : Mode k) (first : ZMod (2^k)) (fuel b : ℕ) :
    (uniform k m first fuel b).work ≤ leafBound k+2+fuel*uniformStep k := by
  induction fuel generalizing b with
  | zero =>
    have h := leafSegment_bounded k m first
    simp only [uniform,Nat.zero_mul,add_zero]
    split
    · exact h
    · dsimp only []
      omega
  | succ fuel ih =>
    dsimp only [uniform]
    rw [Nat.succ_mul]
    split
    · have h := leafSegment_bounded k m first
      split
      · omega
      · dsimp only []
        omega
    · have h₀ (a : Segment k) : ((if b%2=0 then
          (⟨some a,16⟩ : Build k) else
          chain (leafSegment k m (a.first+(a.length : ℕ))) (connect k m a))).work ≤
        connectBound k+leafBound k+19 := by
        split
        · dsimp only []
          omega
        · have hi := bind_le _ _ (leafSegment_bounded k m (a.first+(a.length : ℕ)))
            (connect_bounded k m a)
          exact hi.trans (by omega)
      have h₁ (a : Segment k) := bind_le (double k m a) _ (double_bounded k m a) h₀
      have h₂ := bind_le (uniform k m first fuel (b/2)) _ (ih (b/2)) h₁
      exact h₂.trans (by unfold uniformStep; omega)

/-- A quadrant consists of its two boundary leaves and the homogeneous
    eight-column blocks strictly between them. -/
def quadrant (k : ℕ) (m : Mode k) (first : ZMod (2^k)) : Build k :=
  let l := 2^(k-2)
  chain (leafSegment k m first) fun start =>
  chain (leafSegment k m (first+(l-8 : ℕ))) fun last =>
    if 2^(k-5) ≤ 2 then connect k m start last
    else
      chain (uniform k m (first+8) k (2^(k-5)-2)) fun middle =>
      chain (connect k m start middle) (fun a => connect k m a last)

def quadrantBound (k : ℕ) : ℕ :=
  3*(leafBound k+2)+2*connectBound k+k*uniformStep k+4

theorem quadrant_bounded (k : ℕ) (m : Mode k) (first : ZMod (2^k)) :
    (quadrant k m first).work ≤ quadrantBound k := by
  have h₀ (start last : Segment k) :
      ((if 2^(k-5) ≤ 2 then connect k m start last else
       chain (uniform k m (first+8) k (2^(k-5)-2))
         (fun middle => chain (connect k m start middle) (fun a => connect k m a last)))).work ≤
      leafBound k+2+k*uniformStep k+2*connectBound k+2 := by
    split
    · have h := connect_bounded k m start last
      omega
    · have h (mid : Segment k) := bind_le _ _ (connect_bounded k m start mid)
          (fun a => connect_bounded k m a last)
      have h' := bind_le _ _ (uniform_bounded k m (first+8) k (2^(k-5)-2)) h
      exact h'.trans (by omega)
  have h₁ (a : Segment k) := bind_le _ _ (leafSegment_bounded k m (first+(2^(k-2)-8 : ℕ))) (h₀ a)
  have h₂ := bind_le (leafSegment k m first) _ (leafSegment_bounded k m first) h₁
  exact h₂.trans (by unfold quadrantBound; omega)

def wrapCell (k : ℕ) (m : Mode k) (a : Segment k) (i j : Fin 15) : Result k :=
  if i.val<3 ∧ 3 ≤ j.val ∧ j.val<6 then
    matrixEntry k m (a.first+(i.val : ℕ)) (a.first+(a.length-6+j.val : ℕ))
  else if j.val<3 ∧ 3 ≤ i.val ∧ i.val<6 then
    matrixEntry k m (a.first+(a.length-6+i.val : ℕ)) (a.first+(j.val : ℕ))
  else skip k

theorem wrapCell_bounded (k : ℕ) (m : Mode k) (a : Segment k) (i j : Fin 15) :
    (wrapCell k m a i j).work ≤ 18*operationBound (width k)+32 := by
  unfold wrapCell
  split
  · exact matrixEntry_bounded _ _ _ _
  · split
    · exact matrixEntry_bounded _ _ _ _
    · dsimp only [skip]
      omega

/-- The consumer expects the mixed column tested against B b. At zero
    frequency this multiplies the sine observation by beta. -/
def finishSegment (k : ℕ) (m : Mode k) (a : Segment k) :
    Run (Option (Table (width k) 15)) :=
  chain (fill (wrapCell k m a) (cells 15) (blank (width k) 15)) fun seam =>
  chain (close a.table seam) fun out =>
    if m.j=0 then
      chain (fixedProduct (precision k) m.beta (look out 12 13)) fun mixed =>
        ⟨some (put out 14 13 mixed),64⟩
    else ⟨some out,1⟩

def finishBound (k : ℕ) : ℕ :=
  3+225*(18*operationBound (width k)+100)+
    mergeBound (width k)+operationBound (width k)+65

theorem finishSegment_bounded (k : ℕ) (m : Mode k) (a : Segment k) :
    (finishSegment k m a).work ≤ finishBound k := by
  have h₀ (out : Table (width k) 15) : ((if m.j=0 then
      chain (fixedProduct (precision k) m.beta (look out 12 13)) (fun mixed =>
        (⟨some (put out 14 13 mixed),64⟩ : Run (Option (Table (width k) 15))))
      else ⟨some out,1⟩)).work ≤ operationBound (width k)+65 := by
    split
    · exact bind_le _ _ (product_bounded _ _ _ (precision_fits k)) (fun _ => le_rfl)
    · dsimp only []
      omega
  have h₁ (s : Table (width k) 15) := bind_le _ _ (close_bounded a.table s) h₀
  have h := fill_bounded _ (wrapCell_bounded k m a) (cells 15) (blank (width k) 15)
  rw [cells_length] at h
  have h₂ := bind_le (fill (wrapCell k m a) (cells 15) (blank (width k) 15)) _ h h₁
  exact h₂.trans (by unfold finishBound; omega)

def solveMode (k : ℕ) (m : Mode k) : Run (Option (Table (width k) 15)) :=
  let l := 2^(k-2)
  chain (quadrant k m 0) fun a =>
  chain (quadrant k m (l : ℕ)) fun b =>
  chain (quadrant k m (2*l : ℕ)) fun c =>
  chain (quadrant k m (3*l : ℕ)) fun d =>
  chain (connect k m a b) fun ab =>
  chain (connect k m c d) fun cd =>
  chain (connect k m ab cd) (finishSegment k m)

def solveBound (k : ℕ) : ℕ := 4*quadrantBound k+3*connectBound k+finishBound k+7

theorem solve_bounded (k : ℕ) (m : Mode k) : (solveMode k m).work ≤ solveBound k := by
  let q := quadrantBound k
  let b := connectBound k
  let f := finishBound k
  unfold solveMode solveBound
  calc
    _ ≤ f+(b+1)+(b+1)+(b+1)+(q+1)+(q+1)+(q+1)+(q+1) := by
      have hs {A B : Type} (x : Run (Option A)) (y : A → Run (Option B)) {u v : ℕ}
          (hx : x.work ≤ u) (hy : ∀ z, (y z).work ≤ v) : (chain x y).work ≤ v+(u+1) :=
        (bind_le _ _ hx hy).trans (by omega)
      refine hs _ _ (quadrant_bounded k m _) (fun a => ?_)
      refine hs _ _ (quadrant_bounded k m _) (fun b' => ?_)
      refine hs _ _ (quadrant_bounded k m _) (fun c => ?_)
      refine hs _ _ (quadrant_bounded k m _) (fun d => ?_)
      refine hs _ _ (connect_bounded k m a b') (fun ab => ?_)
      refine hs _ _ (connect_bounded k m c d) (fun cd => ?_)
      refine hs _ _ (connect_bounded k m ab cd) (finishSegment_bounded k m)
    _ = _ := by omega

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicStripGenerator
