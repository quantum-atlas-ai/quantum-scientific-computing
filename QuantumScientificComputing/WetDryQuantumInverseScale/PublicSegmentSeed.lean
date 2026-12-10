module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentBasisRotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Generate the actual first and last tables from the public strip geometry.
Eight-column leaves keep three ports at each end. The sine, cosine and
contact columns occupy the other three slots of the record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicSegmentSeed

open BoundedSchurWord (Slot)
open MeteredBitRuntime (Run)
open PublicFixedPoint PublicGridCoefficients
open PublicSegmentSchedule (width)
open SegmentGenerator
open ModalRankReadout (chain chain_bounded)
open GridOracle

abbrev Code (k : ℕ) := Slot (width k)
abbrev Result (k : ℕ) := Run (Option (Code k))

instance lattice_neZero (k : ℕ) : NeZero (2^k : ℕ) := ⟨Nat.two_pow_pos k |>.ne'⟩

def skip (k : ℕ) : Result k := ⟨some (BoundedSchurWord.zero _),1⟩

def fail (k : ℕ) : Run (Option (Table (width k) 9)) := ⟨none,1⟩

theorem plus_bounded {w : ℕ} (a b : Slot w) : (addSlots a b).work ≤ operationBound w := by
  have h := addSlots_bounded a b
  unfold operationBound
  nlinarith

theorem shift_fits (k : ℕ) : 6*k+3 ≤ width k := by
  unfold width
  nlinarith

structure Global (k : ℕ) where
  one : Code k
  basis : PublicRotor.Pair (width k)
  amplitude : Code k

def rootApprox (k : ℕ) : Run (Code k) :=
  let m := 2*(precision k+1-k)+1
  let numerator := MeteredSquareRoot.padLow m SizedBitRuntime.one
  let evaluated := MeteredSquareRoot.sqrt numerator
  let fits : evaluated.value.width ≤ width k := by
    rw [MeteredSquareRoot.sqrt_width,MeteredSquareRoot.padLow_width]
    change 1+m ≤ width k
    have hh : precision k+1-k ≤ precision k+1 := Nat.sub_le _ _
    have hp : 0 < (k+2)^2 := by positivity
    unfold m precision width at *
    omega
  ⟨positive evaluated.value fits,evaluated.work+8*(m+1)⟩

def setup (k : ℕ) : Run (Global k) :=
  let one := positive (DyadicHalfAngle.scale (precision k))
    (by rw [DyadicHalfAngle.scale_width]; exact precision_fits k)
  let rotor := PublicRotor.prepare (precision k) k (precision_fits k)
  let amplitude := rootApprox k
  ⟨⟨one,rotor.value,amplitude.value⟩,rotor.work+amplitude.work+8*(precision k+2)⟩

def phaseBound (k : ℕ) : ℕ :=
  1+k*(2*PublicRotor.pairBound (width k)+8*(width k+1)+2)

def phase (k : ℕ) (g : Global k) (j : ZMod (2^k)) :
    Run (Option (PublicRotor.Pair (width k))) :=
  PublicRotor.power (precision k) g.one g.basis k j.val

theorem phase_bounded (k : ℕ) (g : Global k) (j : ZMod (2^k)) :
    (phase k g j).work ≤ phaseBound k :=
  PublicRotor.power_bounded _ _ _ _ _ (precision_fits k)

/-- Public vertical symbol 2-2 cos, with the zero mode represented exactly. -/
def symbol (k : ℕ) (g : Global k) (j : ZMod (2^k)) : Result k :=
  if j=0 then skip k
  else
    chain (phase k g j) fun u =>
    chain (shiftRun 1 u.cosine) fun c =>
    chain (literalRun k 2) fun two =>
    addSlots two (negate c)

def symbolBound (k : ℕ) : ℕ := phaseBound k+3*operationBound (width k)+3

theorem symbol_bounded (k : ℕ) (g : Global k) (j : ZMod (2^k)) :
    (symbol k g j).work ≤ symbolBound k := by
  let b := operationBound (width k)
  have h₁ (c : Code k) :
      (chain (literalRun k 2) (fun two => addSlots two (negate c))).work ≤ 2*b+1 :=
    (chain_bounded _ _ b (fun two => plus_bounded two (negate c))).trans (by
      change b+b+1 ≤ 2*b+1
      omega)
  have h₂ (u : PublicRotor.Pair (width k)) :
      (chain (shiftRun 1 u.cosine) (fun c => chain (literalRun k 2)
        (fun two => addSlots two (negate c)))).work ≤ 3*b+2 := by
    have hs := shift_bounded 1 u.cosine ((by omega : 1 ≤ 6*k+3).trans (shift_fits k))
    exact (chain_bounded _ _ _ h₁).trans (by omega)
  unfold symbol symbolBound
  split
  · dsimp only [skip]
    unfold phaseBound
    omega
  · have h := chain_bounded (phase k g j) _ _ h₂
    have ht := phase_bounded k g j
    exact h.trans (by omega)

structure Mode (k : ℕ) where
  global : Global k
  j : ZMod (2^k)
  symbol : Code k
  beta : Code k

def makeMode (k : ℕ) (g : Global k) (beta : Code k) (j : ZMod (2^k)) :
    Run (Option (Mode k)) :=
  let out := symbol k g j
  ⟨out.value.map (fun v => ⟨g,j,v,beta⟩),out.work+2⟩

def evalLinear (k : ℕ) (v : Code k) (p : Linear) : Result k :=
  chain (literalRun k p.symbol) fun a => horner k v a p.constant

theorem evalLinear_bounded (k : ℕ) (v : Code k) (p : Linear) :
    (evalLinear k v p).work ≤ 4*operationBound (width k)+3 := by
  have h := chain_bounded (literalRun k p.symbol) _ _ (fun a => horner_bounded k v a p.constant)
  have hh : (literalRun k p.symbol).work = operationBound (width k) := rfl
  rw [hh] at h
  exact h.trans (by omega)

def matrixEntry (k : ℕ) (m : Mode k) (x y : ZMod (2^k)) : Result k :=
  if m.j=0 ∧ (x=0 ∨ y=0) then
    ⟨some (if x=y then m.global.one else BoundedSchurWord.zero _),8⟩
  else
    chain (evalLinear k m.symbol (bandCoeff x y)) fun a =>
    chain (shiftRun (2*k) a) fun b =>
    chain (evalCubic k m.symbol (cubicCoeff x y)) fun c =>
    chain (shiftRun (6*k+3) c) fun d =>
    addSlots b d

theorem matrixEntry_bounded (k : ℕ) (m : Mode k) (x y : ZMod (2^k)) :
    (matrixEntry k m x y).work ≤ 18*operationBound (width k)+32 := by
  let b := operationBound (width k)
  have h₀ (u c : Code k) : (chain (shiftRun (6*k+3) c) (addSlots u)).work ≤ 2*b+1 :=
    (chain_bounded _ _ b (plus_bounded u)).trans (by
      have h := shift_bounded (6*k+3) c (shift_fits k)
      change _ ≤ _
      omega)
  have h₁ (u : Code k) : (chain (evalCubic k m.symbol (cubicCoeff x y))
      (fun c => chain (shiftRun (6*k+3) c) (addSlots u))).work ≤ 12*b+11 :=
    (chain_bounded _ _ _ (h₀ u)).trans (by
      have h := evalCubic_bounded k m.symbol (cubicCoeff x y)
      change _ ≤ _
      omega)
  have h₂ (a : Code k) : (chain (shiftRun (2*k) a) (fun u =>
      chain (evalCubic k m.symbol (cubicCoeff x y))
      (fun c => chain (shiftRun (6*k+3) c) (addSlots u)))).work ≤ 13*b+12 :=
    (chain_bounded _ _ _ h₁).trans (by
      have h := shift_bounded (2*k) a ((by omega : 2*k ≤ 6*k+3).trans (shift_fits k))
      change _ ≤ _
      omega)
  unfold matrixEntry
  split
  · change 8 ≤ 18*operationBound (width k)+32
    omega
  · have h := chain_bounded (evalLinear k m.symbol (bandCoeff x y)) _ _ h₂
    have ht := evalLinear_bounded k m.symbol (bandCoeff x y)
    exact h.trans (by omega)

/-- Apply the unweighted contact stencil to n(delta(-1)-delta(1)). -/
def contactColumn (k : ℕ) (m : Mode k) (x : ZMod (2^k)) : Result k :=
  let l := bandCoeff x (-1)
  let r := bandCoeff x 1
  chain (evalLinear k m.symbol ⟨l.constant-r.constant,l.symbol-r.symbol⟩)
    (fun a => shiftRun (3*k) a)

theorem contactColumn_bounded (k : ℕ) (m : Mode k) (x : ZMod (2^k)) :
    (contactColumn k m x).work ≤ 5*operationBound (width k)+4 := by
  unfold contactColumn
  have hf (a : Code k) := shift_bounded (3*k) a
    ((by omega : 3*k ≤ 6*k+3).trans (shift_fits k))
  let coeff : Linear := ⟨(bandCoeff x (-1)).constant-(bandCoeff x 1).constant,
    (bandCoeff x (-1)).symbol-(bandCoeff x 1).symbol⟩
  have h := chain_bounded (evalLinear k m.symbol coeff) _ _ hf
  have hl := evalLinear_bounded k m.symbol coeff
  exact h.trans (by omega)

/-- The horizontal record rotates the pair (negative sine, cosine). -/
def observation (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (tag : Fin 3) : Result k :=
  if m.j=0 ∧ x=0 then skip k
  else if tag=1 then contactColumn k m x
  else if m.j=0 then
    chain (phase k m.global x) fun a =>
    fixedProduct (precision k) m.global.amplitude (if tag=0 then negate a.sine else a.cosine)
  else skip k

def observationBound (k : ℕ) : ℕ := phaseBound k+6*operationBound (width k)+8

theorem observation_bounded (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (tag : Fin 3) :
    (observation k m x tag).work ≤ observationBound k := by
  unfold observation observationBound
  split
  · dsimp only [skip]
    unfold phaseBound
    omega
  · split
    · have h := contactColumn_bounded k m x
      omega
    · split
      · have h := chain_bounded (phase k m.global x) _ _ (fun a =>
          product_bounded _ m.global.amplitude (if tag=0 then negate a.sine else a.cosine)
            (precision_fits k))
        have hp := phase_bounded k m.global x
        exact h.trans (by omega)
      · dsimp only [skip]
        unfold phaseBound
        omega

/-- The drive's Fourier coefficient is n times its horizontal sample.
    Applying B to the sine or cosine multiplies by the same eigenvalue. -/
def loadColumn (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (tag : Fin 3) : Result k :=
  chain (observation k m x tag) fun a =>
  if tag=1 then ⟨some (negate a),2⟩ else
    chain (fixedProduct (precision k) m.beta a) fun b =>
    let s := shiftRun k (negate b)
    ⟨s.value,s.work+2⟩

def cellBound (k : ℕ) : ℕ := observationBound k+24*operationBound (width k)+64

theorem load_bounded (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (tag : Fin 3) :
    (loadColumn k m x tag).work ≤ cellBound k := by
  let b := operationBound (width k)
  have hb (a : Code k) : ((if tag=1 then (⟨some (negate a),2⟩ : Result k) else
      chain (fixedProduct (precision k) m.beta a) fun c =>
      let s := shiftRun k (negate c)
      ⟨s.value,s.work+2⟩)).work ≤ 2*b+3 := by
    split
    · dsimp only []
      omega
    · have h := chain_bounded (fixedProduct (precision k) m.beta a)
        (fun c => let out := shiftRun k (negate c); ⟨out.value,out.work+2⟩) (b+2) (fun c => by
          have hs := shift_bounded k (negate c) ((by omega : k ≤ 6*k+3).trans (shift_fits k))
          change (shiftRun k (negate c)).work+2 ≤ operationBound (width k)+2
          exact Nat.add_le_add_right hs 2)
      have ht := product_bounded _ m.beta a (precision_fits k)
      exact h.trans (by omega)
  have h := chain_bounded (observation k m x tag) _ _ hb
  have hh := observation_bounded k m x tag
  exact h.trans (by unfold cellBound; omega)

def leafCell (k : ℕ) (m : Mode k) (atColumn : ZMod (2^k)) (i j : Fin 15) : Result k :=
  if hi : i.val < 8 then
    if hj : j.val < 8 then matrixEntry k m (atColumn+i.val) (atColumn+j.val)
    else if ht : 12 ≤ j.val then loadColumn k m (atColumn+i.val) ⟨j.val-12,by omega⟩
    else skip k
  else if ht : 12 ≤ i.val then
    if hj : j.val < 8 then observation k m (atColumn+j.val) ⟨i.val-12,by omega⟩
    else skip k
  else skip k

theorem leafCell_bounded (k : ℕ) (m : Mode k) (atColumn : ZMod (2^k)) (i j : Fin 15) :
    (leafCell k m atColumn i j).work ≤ cellBound k := by
  have hs : (skip k).work ≤ cellBound k := by dsimp only [skip,cellBound]; omega
  unfold leafCell
  split
  · split
    · have h := matrixEntry_bounded k m (atColumn+i.val) (atColumn+j.val)
      unfold cellBound
      omega
    · split
      · exact load_bounded _ _ _ _
      · exact hs
  · split
    · split
      · have h := observation_bounded k m (atColumn+j.val) ⟨i.val-12,by omega⟩
        unfold cellBound
        omega
      · exact hs
    · exact hs

def leafPort (i : Fin 9) : Fin 15 :=
  ⟨if i.val<3 then i.val else if i.val<6 then i.val+2 else i.val+6,by
    split
    · omega
    · split <;> omega⟩

def leaf (k : ℕ) (m : Mode k) (atColumn : ZMod (2^k)) : Run (Option (Table (width k) 9)) :=
  chain (fill (leafCell k m atColumn) (cells 15) (blank (width k) 15)) fun a =>
    let eliminated := eliminate [3,4] a
    let out := eliminated.value.map (fun tab =>
      Vector.ofFn fun i => Vector.ofFn fun j => look tab (leafPort i) (leafPort j))
    ⟨out,eliminated.work+512⟩

def leafBound (k : ℕ) : ℕ := 2+225*(cellBound k+68)+mergeBound (width k)+512

theorem leaf_bounded (k : ℕ) (m : Mode k) (atColumn : ZMod (2^k)) :
    (leaf k m atColumn).work ≤ leafBound k := by
  have h (a : Table (width k) 15) :
      (eliminate [3,4] a).work ≤ mergeBound (width k) := by
    have h := eliminate_bounded [3,4] a
    change _ ≤ 1+2*_ at h
    unfold mergeBound
    omega
  have hr := fill_bounded _ (leafCell_bounded k m atColumn) (cells 15) (blank (width k) 15)
  rw [cells_length] at hr
  have he := chain_bounded (fill (leafCell k m atColumn) (cells 15) (blank (width k) 15))
    (fun a =>
      let eliminated := eliminate [3,4] a
      let out := eliminated.value.map (fun tab =>
        Vector.ofFn fun i => Vector.ofFn fun j => look tab (leafPort i) (leafPort j))
      ⟨out,eliminated.work+512⟩)
    (mergeBound (width k)+512) (fun a => Nat.add_le_add_right (h a) _)
  exact he.trans (by unfold leafBound; omega)

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicSegmentSeed
