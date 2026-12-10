module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.RawGalerkinOracle
public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!
# Elementary controlled copy of a Galerkin material word


The emitted word contains only Hadamard, T, inverse T, and CNOT. Both
generation and delivery traverse their respective input once.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- A literal instruction for an elementary gate on specified wires. -/
inductive GalCopyGate (n : ℕ) where
  | hadamard (w : Fin n)
  | phase (w : Fin n)
  | invPhase (w : Fin n)
  | cnot (control target : Fin n)
  deriving DecidableEq, Repr

/-- The registers for the controlled copy are disjoint. The two
embeddings specify the exact wires carrying each bit of the word. -/
structure GalCopyWires (n width : ℕ) where
  control : Fin n
  source : Fin width ↪ Fin n
  target : Fin width ↪ Fin n
  controlSource : ∀ i, control ≠ source i
  controlTarget : ∀ i, control ≠ target i
  sourceTarget : ∀ i j, source i ≠ target j

/-- Prepend the literal fifteen-gate expansion. No list scan is used. -/
@[expose] def galPrependToffoli {n : ℕ} (a b t : Fin n) (tail : List (GalCopyGate n)) :
    List (GalCopyGate n) :=
  .hadamard t :: .cnot b t :: .invPhase t :: .cnot a t :: .phase t ::
    .cnot b t :: .invPhase t :: .cnot a t :: .phase b :: .phase t ::
    .hadamard t :: .cnot a b :: .phase a :: .invPhase b :: .cnot a b :: tail

/-- Count down the word width and emit each constant-size gate group. -/
@[expose] def galNativeCopyPrefix {n width : ℕ} (wires : GalCopyWires n width) :
    (k : ℕ) → k ≤ width → List (GalCopyGate n)
  | 0, _ => []
  | k+1, hk =>
    let i : Fin width := ⟨k, Nat.lt_of_succ_le hk⟩
    galPrependToffoli wires.control (wires.source i) (wires.target i)
      (galNativeCopyPrefix wires k (Nat.le_of_succ_le hk))

/-- All word bits are included in the elementary stream. -/
@[expose] def galNativeCopy {n width : ℕ} (wires : GalCopyWires n width) : List (GalCopyGate n) :=
  galNativeCopyPrefix wires width le_rfl

/-- Execute the stream through a supplied backend. The runner consumes
each cons cell once and calls the backend once on that instruction. -/
@[expose] def galDeliverGates {m : Type → Type} [Monad m] {n : ℕ}
    (execute : GalCopyGate n → m Unit) : List (GalCopyGate n) → m Unit
  | [] => pure ()
  | g :: gs => execute g >>= fun _ => galDeliverGates execute gs

/-- Interpret the transported elementary instructions as Qatlib local gates. -/
@[expose] noncomputable def galCopyGateMatrix {n : ℕ} : GalCopyGate n → ReflectionGate n
  | .hadamard w => .inl (w,Hadamard)
  | .phase w => .inl (w,tGate)
  | .invPhase w => .inl (w,tGateAdj)
  | .cnot c t => .inr (c,t)

private theorem gal_prepend_toffoli_mat {n : ℕ} (a b t : Fin n) (rest : List (GalCopyGate n)) :
    (galPrependToffoli a b t rest).map galCopyGateMatrix =
      toffoliLocalSteps a b t ++ rest.map galCopyGateMatrix := rfl

private theorem gal_native_copy_prefix_length {n width : ℕ} (wires : GalCopyWires n width)
    (k : ℕ) (hk : k ≤ width) : (galNativeCopyPrefix wires k hk).length = 15*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [galNativeCopyPrefix, galPrependToffoli, List.length_cons, ih]
    omega

private theorem gal_native_copy_prefix_legal {n width : ℕ} (wires : GalCopyWires n width)
    (k : ℕ) (hk : k ≤ width) :
    reflectionLegal ((galNativeCopyPrefix wires k hk).map galCopyGateMatrix) := by
  induction k with
  | zero => simp [galNativeCopyPrefix,reflectionLegal]
  | succ k ih =>
    let i : Fin width := ⟨k,Nat.lt_of_succ_le hk⟩
    simp only [galNativeCopyPrefix, gal_prepend_toffoli_mat]
    intro g hg
    rcases List.mem_append.mp hg with front | back
    · exact toffoliLocalSteps_legal _ _ _ (wires.controlSource i) (wires.controlTarget i)
        (wires.sourceTarget i i) g front
    · exact ih _ g back

/-- This word has an exact elementary gate count and contains no queried
data. All gate matrices in the literal stream are unitary. -/
theorem gal_native_copy_resources {n width : ℕ} (wires : GalCopyWires n width) :
    let C := reflectionCompile ((galNativeCopy wires).map galCopyGateMatrix)
    IsUnitaryCircuit C ∧ QueryCount C = 0 ∧ GateCount C = 15*width := by
  have legal := gal_native_copy_prefix_legal wires width le_rfl
  obtain ⟨u,q,g⟩ := local_reflection_gate_support_unitarity_counts _ _ legal
  exact ⟨u,q,g.trans (by rw [List.length_map,gal_native_copy_prefix_length])⟩

private def galCopyBitsPrefix {n width : ℕ} (wires : GalCopyWires n width) :
    (k : ℕ) → k ≤ width → Reg n → Reg n
  | 0, _, x => x
  | k+1, hk, x =>
    let i : Fin width := ⟨k,Nat.lt_of_succ_le hk⟩
    galCopyBitsPrefix wires k (Nat.le_of_succ_le hk)
      (Function.update x (wires.target i)
        (x (wires.target i) ^^ (x wires.control && x (wires.source i))))

private theorem gal_native_copy_prefix_ket {n width : ℕ} (wires : GalCopyWires n width)
    (k : ℕ) (hk : k ≤ width) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (reflectionCompile ((galNativeCopyPrefix wires k hk).map galCopyGateMatrix))
      (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (galCopyBitsPrefix wires k hk x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    let i : Fin width := ⟨k,Nat.lt_of_succ_le hk⟩
    rw [galNativeCopyPrefix,gal_prepend_toffoli_mat,reflectionCompile_append,run_append]
    rw [(local_toffoli_fifteen_exact n _ _ _ (wires.controlSource i) (wires.controlTarget i)
      (wires.sourceTarget i i)).2.2]
    exact ih _ _

private theorem galCopyBitsPrefix_off_targets {n width : ℕ} (wires : GalCopyWires n width)
    (k : ℕ) (hk : k ≤ width) (x : Reg n) (v : Fin n) (h : ∀ j, v ≠ wires.target j) :
    galCopyBitsPrefix wires k hk x v = x v := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [galCopyBitsPrefix,ih,Function.update_of_ne (h _)]

private theorem galCopyBitsPrefix_target {n width : ℕ} (wires : GalCopyWires n width)
    (k : ℕ) (hk : k ≤ width) (x : Reg n) (j : Fin width) :
    galCopyBitsPrefix wires k hk x (wires.target j) =
      if j.val < k then x (wires.target j) ^^ (x wires.control && x (wires.source j))
      else x (wires.target j) := by
  induction k generalizing x with
  | zero => simp [galCopyBitsPrefix]
  | succ k ih =>
    let i : Fin width := ⟨k,Nat.lt_of_succ_le hk⟩
    rw [galCopyBitsPrefix,ih]
    change (if j.val < k then
        Function.update x (wires.target i) _ (wires.target j) ^^
          (Function.update x (wires.target i) _ wires.control &&
            Function.update x (wires.target i) _ (wires.source j))
        else Function.update x (wires.target i) _ (wires.target j)) = _
    rw [Function.update_of_ne (wires.controlTarget i), Function.update_of_ne (wires.sourceTarget j i)]
    by_cases eq : j = i
    · subst j
      simp [i]
    · have jne := fun h => eq (wires.target.injective h)
      have boundary : (j.val < k+1) ↔ (j.val < k) := by
        have no : j.val ≠ k := fun h => eq (Fin.ext h)
        omega
      simp only [Function.update_of_ne jne,boundary]

/-- Running the elementary copy on an arbitrary basis state performs
the original logical copy on all answer bits and preserves the other wires. -/
theorem gal_native_copy_ket {n width : ℕ} (wires : GalCopyWires n width) (x : Reg n) :
    let C := reflectionCompile ((galNativeCopy wires).map galCopyGateMatrix)
    ∃ z : Reg n, Run (1 : Matrix (Reg n) (Reg n) ℂ) C (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket z ∧
      (∀ j, z (wires.target j) = (x (wires.target j) ^^ (x wires.control && x (wires.source j)))) ∧
      (∀ v, (∀ j, v ≠ wires.target j) → z v = x v) := by
  refine ⟨galCopyBitsPrefix wires width le_rfl x,
    gal_native_copy_prefix_ket wires width le_rfl x, ?_,
    galCopyBitsPrefix_off_targets wires width le_rfl x⟩
  intro j
  rw [galCopyBitsPrefix_target, ite_eq_left j.isLt]

/-- Extract the logical registers from the bit layout. The remaining
registers are observed only on wires disjoint from the logical answer. -/
@[expose] def galNativeCopyView {n width : ℕ} {I A : Type} (wires : GalCopyWires n width)
    (label : Reg n → I) (address : Reg n → A) (flag : Reg n → Bool)
    (x : Reg n) : ControlledRoutedWordSpace I A (Fin width) :=
  (((x wires.control,label x,fun j => x (wires.target j)),address x,fun j => x (wires.source j)),flag x)

/-- The elementary bit cost applies to the actual controlled-copy macro
in the raw oracle simulator. The view can read any untouched registers. -/
theorem gal_native_copy_raw_macro {n width : ℕ} {I A : Type} (wires : GalCopyWires n width)
    (label : Reg n → I) (address : Reg n → A) (flag : Reg n → Bool)
    (other : ∀ x z : Reg n, (∀ v, (∀ j, v ≠ wires.target j) → z v = x v) →
      label z = label x ∧ address z = address x ∧ flag z = flag x)
    (x : Reg n) :
    let C := reflectionCompile ((galNativeCopy wires).map galCopyGateMatrix)
    GateCount C = 15*width ∧ ∃ z : Reg n,
      Run (1 : Matrix (Reg n) (Reg n) ℂ) C (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket z ∧
      galNativeCopyView wires label address flag z =
        galWordControlledCopy (galNativeCopyView wires label address flag x) := by
  obtain ⟨z,run,target,off⟩ := gal_native_copy_ket wires x
  obtain ⟨l,a,f⟩ := other x z off
  refine ⟨(gal_native_copy_resources wires).2.2,z,run,?_⟩
  have source : (fun j => z (wires.source j)) = fun j => x (wires.source j) :=
    funext fun j => off _ (wires.sourceTarget j)
  simp only [galNativeCopyView,galWordControlledCopy,l,a,f,
    off wires.control wires.controlTarget,source,funext target]

/-- The original block quotient in a dyadic refinement is exactly the
high-bit slice of the physical fine-cell index. -/
theorem gal_dyadic_material_address_bit (bits refinements : ℕ)
    (i : Fin ((2^bits)*(2^refinements))) (j : Fin bits) :
    (materialAddress (2^bits) (2^refinements) (by positivity) i).val.testBit j.val =
      i.val.testBit (j.val+refinements) := by
  change (i.val / 2^refinements).testBit j.val = _
  exact Nat.testBit_div_two_pow _ _

/-- The same elementary stream routes and unroutes the actual dyadic
block address by XOR. The routing seed sets the public control to true. -/
theorem gal_dyadic_address_word {n : ℕ} (bits refinements : ℕ)
    (wires : GalCopyWires n bits) (i : Fin ((2^bits)*(2^refinements))) (x : Reg n)
    (enable : x wires.control = true)
    (source : ∀ j : Fin bits, x (wires.source j) = i.val.testBit (j.val+refinements)) :
    let C := reflectionCompile ((galNativeCopy wires).map galCopyGateMatrix)
    GateCount C = 15*bits ∧
      ∃ z : Reg n, Run (1 : Matrix (Reg n) (Reg n) ℂ) C (Qatlib.Foundations.PureStateMath.Ket x) =
        Qatlib.Foundations.PureStateMath.Ket z ∧
      (∀ j, z (wires.target j) = (x (wires.target j) ^^
        (materialAddress (2^bits) (2^refinements) (by positivity) i).val.testBit j.val)) ∧
      (∀ v, (∀ j, v ≠ wires.target j) → z v = x v) := by
  obtain ⟨z,execute,target,off⟩ := gal_native_copy_ket wires x
  refine ⟨(gal_native_copy_resources wires).2.2,z,execute,?_,off⟩
  intro j
  rw [target j,enable,source j,gal_dyadic_material_address_bit]
  rfl

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
