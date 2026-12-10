module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedElements
public import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownQubitEuler
public import Qatlib.Concepts.BlockEncoding.LinearCombination
public import Qatlib.Concepts.QspSimulation.WordModel.CPPAdjointDefs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Routed signed-word lookups on the fitted grid


The unknown input is an XOR oracle for words on the original material
blocks. The public circuit computes the coarse address from the fine cell,
reads one word, rotates a flag, uncomputes the word and restores the address.
The gate count treats the public routing and controlled rotation as matrix
macros.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- The work address, word register, and success flag are separate from
the public label selecting the fine cell and derivative. -/
abbrev RoutedWordSpace (I A D : Type) := (I × (A × (D → Bool))) × Bool

/-- Exact reversible toggling of the word register at the loaded address. -/
@[expose] def galWordToggle {I A D : Type} (table : A → D → Bool)
    (p : RoutedWordSpace I A D) : RoutedWordSpace I A D :=
  ((p.1.1,p.1.2.1,fun j => p.1.2.2 j ^^ table p.1.2.1 j),p.2)

/-- An exact word XOR is its own inverse on every work-register state. -/
theorem galWordToggle_involutive {I A D : Type} (table : A → D → Bool) :
    Function.Involutive (galWordToggle (I := I) table) := by
  intro p
  rcases p with ⟨⟨i,a,w⟩,f⟩
  change ((i,a,fun j => (w j ^^ table a j) ^^ table a j),f) = ((i,a,w),f)
  have h : (fun j => (w j ^^ table a j) ^^ table a j) = w := by
    funext j
    cases w j <;> cases table a j <;> rfl
  rw [h]

/-- Public routing swaps the known empty address with the material block
address. The inverse restores even a superposition of coarse addresses. -/
@[expose] def galAddressRoute {I A D : Type} [DecidableEq A] (empty : A) (address : I → A)
    (p : RoutedWordSpace I A D) : RoutedWordSpace I A D :=
  ((p.1.1,Equiv.swap empty (address p.1.1) p.1.2.1,p.1.2.2),p.2)

/-- Routing is an involution, including on registers that are nonempty. -/
theorem galAddressRoute_involutive {I A D : Type} [DecidableEq A] (empty : A) (address : I → A) :
    Function.Involutive (galAddressRoute (D := D) empty address) := by
  intro p
  rcases p with ⟨⟨i,a,w⟩,f⟩
  change ((i,Equiv.swap empty (address i) (Equiv.swap empty (address i) a),w),f) = _
  rw [Equiv.swap_apply_self]

/-- The only input-dependent operation is a word XOR at the address register. -/
@[expose] noncomputable def galWordOracle {I A D : Type}
    [DecidableEq I] [DecidableEq A] [Fintype D] (table : A → D → Bool) :
    Matrix (RoutedWordSpace I A D) (RoutedWordSpace I A D) ℂ :=
  permMatrix (galWordToggle table)

/-- Rotate the flag using a public function of the label and the returned word. -/
@[expose] noncomputable def galWordRotation {I A D : Type} [DecidableEq I] [DecidableEq A]
    [Fintype D] (decode : I → (D → Bool) → ℝ) :
    Matrix (RoutedWordSpace I A D) (RoutedWordSpace I A D) ℂ :=
  Select (fun p => qubitEulerRotation (2*Real.arccos (decode p.1 p.2.2)))

/-- The executed word in product order. Route and unroute use the same
public gate. The two raw queries occur around the signed rotation. -/
@[expose] noncomputable def galWordLookup {I A D : Type} [DecidableEq I] [DecidableEq A]
    [Fintype D]
    (empty : A) (address : I → A) (decode : I → (D → Bool) → ℝ) :
    List (AdjointStep (RoutedWordSpace I A D)) :=
  let route := permMatrix (galAddressRoute (D := D) empty address);
  [AdjointStep.gate route, AdjointStep.backward, AdjointStep.gate (galWordRotation (A := A) decode),
    AdjointStep.forward, AdjointStep.gate route]

/-- All public gates are unitary for all possible input word values,
and the circuit uses exactly two raw lookups and three public macros. -/
theorem gal_word_lookup_resources {I A D : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (empty : A) (address : I → A) (decode : I → (D → Bool) → ℝ) :
    WellFormedAdjointCircuit (galWordLookup empty address decode) ∧
      adjointQueryCount (galWordLookup empty address decode) = 2 ∧
      adjointGateCount (galWordLookup empty address decode) = 3 := by
  refine ⟨?_,rfl,rfl⟩
  have route := permMatrix_unitary (galAddressRoute_involutive (D := D) empty address)
  have rot : galWordRotation (A := A) decode ∈ Matrix.unitaryGroup _ ℂ :=
    select_unitary _ (fun _ => qubitEulerRotation_unitary _)
  intro V hV
  simp only [galWordLookup, List.mem_cons, List.mem_nil_iff, or_false] at hV
  rcases hV with e | e | e | e | e
  · cases e
    exact route
  · cases e
  · cases e
    exact rot
  · cases e
  · cases e
    exact route

/-- A clean input basis state carries the empty address and zero answer
word and starts the success flag on false. -/
@[expose] def galWordSeed {I A D : Type} (empty : A) (i : I) : RoutedWordSpace I A D :=
  ((i,empty,fun _ => false),false)

/-- The success corner after the actual lookup word is the diagonal of
the decoded coefficient at the original addressed block. -/
theorem gal_word_lookup_corner {I A D : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (table : A → D → Bool) (empty : A) (address : I → A) (decode : I → (D → Bool) → ℝ)
    (i j : I) (bounded : |decode i (table (address i))| ≤ 1) :
    (evaluate (galWordOracle (I := I) table) (galWordLookup empty address decode) *ᵥ
      Ket (galWordSeed empty i)) (galWordSeed empty j) =
        if j = i then (decode i (table (address i)) : ℂ) else 0 := by
  let σ := galAddressRoute (D := D) empty address
  let τ := galWordToggle (I := I) table
  have hσ := galAddressRoute_involutive (D := D) empty address
  have hτ := galWordToggle_involutive (I := I) table
  let R := galWordRotation (A := A) decode
  have e : σ (galWordSeed empty i) = ((i,address i,fun _ => false),false) := by
    simp [σ, galAddressRoute, galWordSeed]
  have f : τ (σ (galWordSeed empty i)) = ((i,address i,table (address i)),false) := by
    rw [e]
    simp [τ,galWordToggle]
  have g : τ (σ (galWordSeed empty j)) = ((j,address j,table (address j)),false) := by
    simp [τ,σ,galWordToggle,galAddressRoute,galWordSeed]
  have expanded : evaluate (galWordOracle (I := I) table) (galWordLookup empty address decode) =
      permMatrix σ * (permMatrix τ * (R * (permMatrix τ * permMatrix σ))) := by
    simp only [galWordLookup, evaluate, instructionMatrix, galWordOracle, Matrix.mul_one,
      permMatrix_conjTranspose hτ, σ, τ, R]
  rw [expanded]
  change ApplyGate (permMatrix σ * (permMatrix τ * (R * (permMatrix τ * permMatrix σ))))
    (Ket (galWordSeed empty i)) (galWordSeed empty j) = _
  simp only [ApplyGate, ← Matrix.mulVec_mulVec]
  change ApplyGate (permMatrix σ) (ApplyGate (permMatrix τ)
    (ApplyGate R (ApplyGate (permMatrix τ) (ApplyGate (permMatrix σ) (Ket (galWordSeed empty i))))))
      (galWordSeed empty j) = _
  rw [applyGate_permMatrix_ket hσ, applyGate_permMatrix_ket hτ, applyGate_permMatrix hσ,
    applyGate_permMatrix hτ]
  change ApplyGate R (Ket (τ (σ (galWordSeed empty i)))) (τ (σ (galWordSeed empty j))) = _
  rw [f, g]
  rw [show ApplyGate R (Ket ((i,address i,table (address i)),false))
      ((j,address j,table (address j)),false) =
      R ((j,address j,table (address j)),false) ((i,address i,table (address i)),false) by
        exact mulVec_ket_apply _ _ _]
  by_cases he : j = i
  · subst j
    simp only [R, galWordRotation, Select, Matrix.of_apply, ite_true,
      qubitEulerRotation_apply]
    rw [show (2 : ℝ)*Real.arccos (decode i (table (address i)))/2 =
      Real.arccos (decode i (table (address i))) by ring,
      Real.cos_arccos (abs_le.mp bounded).1 (abs_le.mp bounded).2]
  · have hlabel : (j,address j,table (address j)) ≠ (i,address i,table (address i)) :=
      fun h => he (congrArg Prod.fst h)
    simp [R, galWordRotation, Select, he, hlabel]

abbrev GalControlledLabel (I D : Type) := Bool × (I × (D → Bool))

instance galControlledLabelDecidableEq (I D : Type) [DecidableEq I] [Fintype D] :
    DecidableEq (GalControlledLabel I D) :=
  @instDecidableEqProd _ _ inferInstance
    (@instDecidableEqProd _ _ inferInstance Fintype.decidablePiFintype)

/-- The raw query addresses its own scratch word. A separate register
stores the control bit and the logical answer. -/
abbrev ControlledRoutedWordSpace (I A D : Type) :=
  RoutedWordSpace (GalControlledLabel I D) A D

instance galControlledSpaceDecidableEq (I A D : Type) [DecidableEq I] [DecidableEq A] [Fintype D] :
    DecidableEq (ControlledRoutedWordSpace I A D) :=
  @instDecidableEqProd _ _ (@instDecidableEqProd _ _ (galControlledLabelDecidableEq I D)
    (@instDecidableEqProd _ _ inferInstance Fintype.decidablePiFintype)) inferInstance

/-- Public controlled XOR from the raw answer into the logical register. -/
@[expose] def galWordControlledCopy {I A D : Type} (v : ControlledRoutedWordSpace I A D) :
    ControlledRoutedWordSpace I A D :=
  let c := v.1.1.1
  let i := v.1.1.2.1
  let w := v.1.1.2.2
  let a := v.1.2.1
  let scratch := v.1.2.2
  (((c,i,fun j => w j ^^ (c && scratch j)),a,scratch),v.2)

theorem gal_word_controlled_copy_involutive {I A D : Type} :
    Function.Involutive (@galWordControlledCopy I A D) := by
  intro v
  rcases v with ⟨⟨⟨ctrl,i,w⟩,a,scratch⟩,f⟩
  change (((ctrl,i,fun j => (w j ^^ (ctrl && scratch j)) ^^ (ctrl && scratch j)),a,scratch),f) = _
  have same : (fun j => (w j ^^ (ctrl && scratch j)) ^^ (ctrl && scratch j)) = w := by
    funext j
    cases w j <;> cases (ctrl && scratch j) <;> rfl
  rw [same]

/-- A controlled query is compiled from two ordinary queries and a
public copy. No controlled input-dependent matrix is a gate macro. -/
@[expose] noncomputable def galControlledWord {I A D : Type} [DecidableEq I] [DecidableEq A]
    [Fintype D] : List (AdjointStep (ControlledRoutedWordSpace I A D)) :=
  [.backward,.gate (permMatrix galWordControlledCopy),.forward]

theorem gal_controlled_word_resources {I A D : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] :
    let word := galControlledWord (I := I) (A := A) (D := D)
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 ∧ adjointGateCount word = 1 := by
  refine ⟨?_,rfl,rfl⟩
  intro V hV
  simp only [galControlledWord,List.mem_cons,List.mem_nil_iff,or_false] at hV
  rcases hV with h | h | h
  · cases h
  · cases h
    exact permMatrix_unitary gal_word_controlled_copy_involutive
  · cases h

/-- On the entire clean-scratch subspace the synthesized word acts as
the desired controlled raw oracle, and restores the scratch exactly. -/
theorem gal_controlled_word_ket {I A D : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (table : A → D → Bool) (c : Bool) (i : I) (a : A) (w : D → Bool) (f : Bool) :
    let word := galControlledWord (I := I) (A := A) (D := D)
    let oracle := galWordOracle (I := GalControlledLabel I D) table
    ApplyGate (evaluate oracle word) (Qatlib.Foundations.PureStateMath.Ket
      ((((c,i,w),a,fun _ => false),f) : ControlledRoutedWordSpace I A D)) =
      Qatlib.Foundations.PureStateMath.Ket
        ((((c,i,fun j => w j ^^ (c && table a j)),a,fun _ => false),f) : ControlledRoutedWordSpace I A D) := by
  dsimp only
  let τ : ControlledRoutedWordSpace I A D → ControlledRoutedWordSpace I A D := galWordToggle table
  have hτ := galWordToggle_involutive (I := GalControlledLabel I D) table
  have expanded : evaluate (galWordOracle (I := GalControlledLabel I D) table) galControlledWord =
      permMatrix τ * (permMatrix galWordControlledCopy * permMatrix τ) := by
    simp only [galControlledWord,evaluate,instructionMatrix,galWordOracle,Matrix.mul_one,
      permMatrix_conjTranspose hτ,τ]
  rw [expanded]
  simp only [ApplyGate, ← Matrix.mulVec_mulVec]
  change ApplyGate (permMatrix τ) (ApplyGate (permMatrix galWordControlledCopy)
    (ApplyGate (permMatrix τ) (Qatlib.Foundations.PureStateMath.Ket
      ((((c,i,w),a,fun _ => false),f) : ControlledRoutedWordSpace I A D)))) = _
  rw [applyGate_permMatrix_ket hτ, applyGate_permMatrix_ket gal_word_controlled_copy_involutive,
    applyGate_permMatrix_ket hτ]
  congr 1
  simp [galWordToggle,galWordControlledCopy]

/-- Four signed fixed-point quantities at one material address.
The word contains one sign and B+2 magnitude bits for each field. -/
abbrev GalMaterialBit (B : ℕ) := Fin 4 × Fin (B+3)

/-- Decode a signed word in units of 2 to the minus B. Its magnitude slots
can represent both 1 and 2 exactly. -/
@[expose] noncomputable def galSignedDyadic (B : ℕ) (w : Fin (B+3) → Bool) : ℝ :=
  (if w (Fin.last (B+2)) then -1 else 1) *
    (∑ j : Fin (B+2), if w j.castSucc then (2 : ℝ)^j.val else 0) / (2 : ℝ)^B

/-- Decode an individual field from the single physical material word. -/
@[expose] noncomputable def galMaterialField (B : ℕ) (w : GalMaterialBit B → Bool)
    (field : Fin 4) : ℝ := galSignedDyadic B (fun j => w (field,j))

/-- The flag selects the negative directional perturbation or the base
defect, with the same fixed normalization on the whole family. -/
@[expose] noncomputable def galMaterialDecoder (B : ℕ) {M : ℕ}
    (label : Bool × (Fin M × Fin M)) (w : GalMaterialBit B → Bool) : ℝ :=
  let γ : ℝ := ((2 : ℝ)^26)⁻¹
  let χ : ℝ := if 2*label.2.2.val < M then 1 else 0
  let g := galMaterialField B w
  (if label.1 then -(g 2 + γ*χ*g 3) else 2-g 0-γ*χ*g 1)/(2*(17/32 : ℝ))

/-- Both normalized signed coefficients lie in the rotation domain, on
every word consistent with the physical coefficient ranges. -/
theorem gal_material_decoder_bounded (B : ℕ) {M : ℕ} (label : Bool × (Fin M × Fin M))
    (w : GalMaterialBit B → Bool)
    (a : galMaterialField B w 0 ∈ Set.Icc 1 2)
    (b : |galMaterialField B w 1| ≤ 1)
    (d : |galMaterialField B w 2| ≤ 1)
    (c : |galMaterialField B w 3| ≤ 1) : |galMaterialDecoder B label w| ≤ 1 := by
  rcases label with ⟨side,cell⟩
  have a₀ := a.1
  have a₁ := a.2
  have b₀ := (abs_le.mp b).1
  have b₁ := (abs_le.mp b).2
  have d₀ := (abs_le.mp d).1
  have d₁ := (abs_le.mp d).2
  have c₀ := (abs_le.mp c).1
  have c₁ := (abs_le.mp c).2
  apply abs_le.mpr
  cases side <;> by_cases cut : 2*cell.2.val < M <;>
    norm_num [galMaterialDecoder, cut] <;> constructor <;>
    linarith [a₀,a₁,b₀,b₁,d₀,d₁,c₀,c₁]

/-- The paid lookup at fine cells reads only the original coarse material
block, for both perturbations and all promised material tables. -/
theorem gal_material_lookup_corner (N r B : ℕ) (hN : 0 < N) (hr : 0 < r)
    (table : Fin N → GalMaterialBit B → Bool)
    (promise : ∀ j,
      galMaterialField B (table j) 0 ∈ Set.Icc 1 2 ∧
      |galMaterialField B (table j) 1| ≤ 1 ∧ |galMaterialField B (table j) 2| ≤ 1 ∧
      |galMaterialField B (table j) 3| ≤ 1)
    (i j : Bool × (Fin (N*r) × Fin (N*r))) :
    let empty : Fin N := ⟨0,hN⟩
    let address := fun l : Bool × (Fin (N*r) × Fin (N*r)) => materialAddress N r hr l.2.1
    let circuit := galWordLookup empty address (galMaterialDecoder B)
    WellFormedAdjointCircuit circuit ∧ adjointQueryCount circuit = 2 ∧ adjointGateCount circuit = 3 ∧
      (evaluate (galWordOracle table) circuit *ᵥ Ket (galWordSeed empty i)) (galWordSeed empty j) =
        if j = i then (galMaterialDecoder B i (table (address i)) : ℂ) else 0 := by
  dsimp only
  let empty : Fin N := ⟨0,hN⟩
  let address := fun l : Bool × (Fin (N*r) × Fin (N*r)) => materialAddress N r hr l.2.1
  obtain ⟨hw,hq,hg⟩ := gal_word_lookup_resources empty address (galMaterialDecoder B)
  obtain ⟨ha,hb,hd,hc⟩ := promise (address i)
  exact ⟨hw,hq,hg,gal_word_lookup_corner table empty address (galMaterialDecoder B) i j
    (gal_material_decoder_bounded B i (table (address i)) ha hb hd hc)⟩

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
