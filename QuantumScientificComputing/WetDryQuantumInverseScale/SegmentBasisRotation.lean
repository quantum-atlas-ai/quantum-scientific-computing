module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicGridCoefficients

/-!

The boundary record carries sine and cosine channels. Translation of
a repeated interval acts on both the load columns and the test rows.
The contact channel and the six physical port indices are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentBasisRotation

open BoundedSchurWord (Slot)
open MeteredBitRuntime (Run)
open PublicFixedPoint
open SegmentGenerator
open PublicSegmentSchedule (width)
open PublicGridCoefficients (precision precision_fits)
open ModalRankReadout (chain chain_bounded)

/-- The first and third observation slots form the sine/cosine pair.
    The middle slot tests the contact load. -/
def rotationCell (k : ℕ) (rotor : PublicRotor.Pair (width k))
    (u v : Slot (width k)) (reverse : Bool) : Run (Option (Slot (width k))) :=
  chain (fixedProduct (precision k) rotor.cosine u) fun a =>
  chain (fixedProduct (precision k) rotor.sine v) fun b =>
  addSlots a (if reverse then negate b else b)

theorem rotationCell_bounded (k : ℕ) (rotor : PublicRotor.Pair (width k))
    (u v : Slot (width k)) (reverse : Bool) :
    (rotationCell k rotor u v reverse).work ≤ 3*operationBound (width k)+2 := by
  have hb (a b : Slot (width k)) : (addSlots a b).work ≤ operationBound (width k) := by
    have h := addSlots_bounded a b
    unfold operationBound
    nlinarith
  have hc (a : Slot (width k)) : (chain (fixedProduct (precision k) rotor.sine v)
    (fun b => addSlots a (if reverse then negate b else b))).work ≤
      2*operationBound (width k)+1 := by
    have h := chain_bounded (fixedProduct (precision k) rotor.sine v) _ _
      (fun b => hb a (if reverse then negate b else b))
    have hh := product_bounded _ rotor.sine v (precision_fits k)
    exact h.trans (by omega)
  have hd := chain_bounded (fixedProduct (precision k) rotor.cosine u) _ _ hc
  have h := product_bounded _ rotor.cosine u (precision_fits k)
  exact hd.trans (by omega)

/-- This is the exact signed integer replay of one rotated entry. -/
theorem rotationCell_replay (k : ℕ) (rotor : PublicRotor.Pair (width k))
    (u v out : Slot (width k)) (reverse : Bool)
    (h : (rotationCell k rotor u v reverse).value = some out) :
    let e := SizedSignedRuntime.evaluate
    let d : ℤ := 2^(precision k+1)
    e out.code = e rotor.cosine.code*e u.code/d+
      (if reverse then -(e rotor.sine.code*e v.code/d) else e rotor.sine.code*e v.code/d) := by
  obtain ⟨a,ha,h⟩ := ModalRankReadout.chain_some _ _ _ h
  obtain ⟨b,hb,h⟩ := ModalRankReadout.chain_some _ _ _ h
  dsimp only
  rw [addSlots_correct _ _ _ h,product_eval _ _ _ _ ha]
  cases reverse
  · simp only [Bool.false_eq_true,ite_false,product_eval _ _ _ _ hb]
  · simp only [ite_true,negate,SizedSignedRuntime.negate_correct,product_eval _ _ _ _ hb]

def rowCell (k : ℕ) (rotor : PublicRotor.Pair (width k)) (a : Table (width k) 9)
    (i j : Fin 9) : Run (Option (Slot (width k))) :=
  if i=6 then rotationCell k rotor (look a 6 j) (look a 8 j) true
  else if i=8 then rotationCell k rotor (look a 8 j) (look a 6 j) false
  else ⟨some (look a i j),2⟩

def columnCell (k : ℕ) (rotor : PublicRotor.Pair (width k)) (a : Table (width k) 9)
    (i j : Fin 9) : Run (Option (Slot (width k))) :=
  if j=6 then rotationCell k rotor (look a i 6) (look a i 8) true
  else if j=8 then rotationCell k rotor (look a i 8) (look a i 6) false
  else ⟨some (look a i j),2⟩

theorem rowCell_bounded (k : ℕ) (rotor : PublicRotor.Pair (width k)) (a : Table (width k) 9)
    (i j : Fin 9) : (rowCell k rotor a i j).work ≤ 3*operationBound (width k)+2 := by
  unfold rowCell
  split
  · exact rotationCell_bounded _ _ _ _ _
  · split
    · exact rotationCell_bounded _ _ _ _ _
    · dsimp only []
      omega

theorem columnCell_bounded (k : ℕ) (rotor : PublicRotor.Pair (width k)) (a : Table (width k) 9)
    (i j : Fin 9) : (columnCell k rotor a i j).work ≤ 3*operationBound (width k)+2 := by
  unfold columnCell
  split
  · exact rotationCell_bounded _ _ _ _ _
  · split
    · exact rotationCell_bounded _ _ _ _ _
    · dsimp only []
      omega

def rotate (k : ℕ) (rotor : PublicRotor.Pair (width k)) (a : Table (width k) 9) :
    Run (Option (Table (width k) 9)) :=
  let rows := fill (rowCell k rotor a) (cells 9) (blank (width k) 9)
  chain rows fun row =>
    fill (columnCell k rotor row) (cells 9) (blank (width k) 9)

def rotateBound (k : ℕ) : ℕ := 3+162*(3*operationBound (width k)+46)

theorem rotate_bounded (k : ℕ) (rotor : PublicRotor.Pair (width k)) (a : Table (width k) 9) :
    (rotate k rotor a).work ≤ rotateBound k := by
  have h (row : Table (width k) 9) := fill_bounded _ (columnCell_bounded k rotor row)
    (cells 9) (blank (width k) 9)
  have hr := fill_bounded _ (rowCell_bounded k rotor a) (cells 9) (blank (width k) 9)
  rw [cells_length] at hr
  have hc := chain_bounded (fill (rowCell k rotor a) (cells 9) (blank (width k) 9))
    _ _ h
  rw [cells_length] at hc
  change _ ≤ rotateBound k
  unfold rotateBound
  exact hc.trans (by omega)

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentBasisRotation
