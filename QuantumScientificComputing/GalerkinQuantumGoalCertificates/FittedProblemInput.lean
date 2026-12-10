module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedSobolevError
public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinRawJointCounter

/-!
# One original oracle for fitted material and loads


Both ordinary and paired loads share the material mesh. The ordinary
spacing is four times the original material spacing, and each paired
address supplies two opposite amplitudes. Material and load lookups are
tagged calls to the same raw XOR oracle.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

inductive GalLoadMode where
  | ordinary
  | paired

/-- Number of original material addresses per raw load. -/
@[expose] def GalLoadMode.materials : GalLoadMode → ℕ
  | .ordinary => 4
  | .paired => 8

abbrev GalProblemAddress (mode : GalLoadMode) (L : ℕ) := Fin (L*mode.materials) ⊕ Fin L
abbrev GalProblemBit (B : ℕ) := GalMaterialBit B ⊕ GalLoadBit B

instance galProblemSpaceDecidableEq (I : Type) [DecidableEq I] (mode : GalLoadMode) (L B : ℕ) :
    DecidableEq (RoutedWordSpace I (GalProblemAddress mode L) (GalProblemBit B)) := by
  letI : DecidableEq (GalProblemBit B → Bool) := Fintype.decidablePiFintype
  infer_instance

@[expose] def galProblemMaterial {mode : GalLoadMode} {L B : ℕ}
    (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (i : Fin (L*mode.materials)) (b : GalMaterialBit B) : Bool := table (.inl i) (.inl b)

@[expose] def galProblemLoads {mode : GalLoadMode} {L B : ℕ}
    (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (i : Fin L) (b : GalLoadBit B) : Bool := table (.inr i) (.inr b)

@[expose] def galProblemLoadBits {B : ℕ} (w : GalProblemBit B → Bool) :
    GalLoadBit B → Bool := fun b => w (.inr b)

@[expose] def galElementToLoadCell (mode : GalLoadMode) (L r : ℕ)
    (i : Fin ((L*mode.materials)*r)) : Fin ((L*(match mode with
      | .ordinary => 1
      | .paired => 2))*(4*r)) := by
  cases mode
  · exact i.cast (by simp [GalLoadMode.materials, Nat.mul_assoc])
  · exact i.cast (by
      change L*8*r = L*2*(4*r)
      rw [Nat.mul_assoc L 8, Nat.mul_assoc L 2, ← Nat.mul_assoc 2 4])

@[expose] def galProblemLoadAddress (mode : GalLoadMode) (L r : ℕ) (hr : 0 < r)
    (i : Fin ((L*mode.materials)*r)) : Fin L :=
  match mode with
  | .ordinary => materialAddress L (4*r) (by omega)
      ((galElementToLoadCell .ordinary L r i).cast (by simp))
  | .paired => galPairLoadAddress L (4*r) (by omega) (galElementToLoadCell .paired L r i)

@[expose] def galProblemLoadNegative (mode : GalLoadMode) (L r : ℕ) (hr : 0 < r)
    (i : Fin ((L*mode.materials)*r)) : Bool :=
  match mode with
  | .ordinary => false
  | .paired =>
    let coarse := materialAddress (L*2) (4*r) (by omega) (galElementToLoadCell .paired L r i)
    decide (coarse.val % 2 ≠ 0)

@[expose] noncomputable def galProblemLoadDecode (mode : GalLoadMode) (L r B : ℕ)
    (hr : 0 < r) (field : Bool) (i : Fin ((L*mode.materials)*r))
    (w : GalProblemBit B → Bool) : ℝ :=
  let v := galLoadAmplitude B field (galProblemLoadBits w)
  if galProblemLoadNegative mode L r hr i then -v else v

/-- The physical source uses the same raw word and sign as the lookup. -/
@[expose] noncomputable def galProblemSource (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (field : Bool) (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (i : Fin ((L*mode.materials)*r)) : ℝ :=
  galProblemLoadDecode mode L r B hr field i (table (.inr (galProblemLoadAddress mode L r hr i)))

@[expose] def GalFittedProblemPromise {mode : GalLoadMode} {L B : ℕ}
    (table : GalProblemAddress mode L → GalProblemBit B → Bool) : Prop :=
  GalRawMaterialPromise (galProblemMaterial table) ∧
    (∀ i, 2*i.val < L*mode.materials → galMaterialField B (galProblemMaterial table i) 1 = 0) ∧
    (∀ i, 3*(L*mode.materials) ≤ 4*i.val → 8*i.val < 7*(L*mode.materials) →
      galMaterialField B (galProblemMaterial table i) 1 = 1) ∧
    ∀ i field, |galLoadAmplitude B field (galProblemLoads table i)| ≤ 1

/-- Address routing, querying and unquerying the original load word,
and rotating by the decoded signed amplitude. -/
@[expose] noncomputable def galProblemLoadWord (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : GalProblemAddress mode L) (field : Bool) :
    List (AdjointStep (RoutedWordSpace (Fin ((L*mode.materials)*r))
      (GalProblemAddress mode L) (GalProblemBit B))) :=
  galWordLookup seed (fun i => .inr (galProblemLoadAddress mode L r hr i))
    (galProblemLoadDecode mode L r B hr field)

theorem gal_problem_load_word (mode : GalLoadMode) (L r B : ℕ) (hr : 0 < r)
    (seed : GalProblemAddress mode L) (field : Bool)
    (table : GalProblemAddress mode L → GalProblemBit B → Bool)
    (promised : GalFittedProblemPromise table) (i j : Fin ((L*mode.materials)*r)) :
    let w := galProblemLoadWord mode L r B hr seed field
    WellFormedAdjointCircuit w ∧ adjointQueryCount w = 2 ∧ adjointGateCount w = 3 ∧
    (evaluate (galWordOracle table) w *ᵥ Ket (galWordSeed seed i)) (galWordSeed seed j) =
      if j = i then (galProblemSource mode L r B hr field table i : ℂ) else 0 := by
  have h := gal_word_lookup_resources seed (fun i => .inr (galProblemLoadAddress mode L r hr i))
    (galProblemLoadDecode mode L r B hr field)
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  apply gal_word_lookup_corner
  unfold galProblemLoadDecode
  have bounded : |galLoadAmplitude B field
      (galProblemLoadBits (table (.inr (galProblemLoadAddress mode L r hr i))))| ≤ 1 :=
    promised.2.2.2 (galProblemLoadAddress mode L r hr i) field
  split_ifs <;> simpa only [abs_neg] using bounded

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
