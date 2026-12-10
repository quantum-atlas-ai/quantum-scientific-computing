module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinFourier
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalUniformH

/-!
# Native comparator for a binary counter threshold


The cutoff is public. Carry the comparator's processed prefix in
reverse order and materialize it only when a prefix test is emitted.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits
open Qatlib.Foundations.PureStateMath hiding Ket
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

local notation "qket" => Qatlib.Foundations.PureStateMath.Ket

/-- Keep both lists in reverse order so a zero cutoff bit needs
only two constant-time updates of the processed prefix. -/
@[expose] def galNativeLess {n : ℕ} (target : Fin n) (work : List (Fin n)) :
    List (Fin n × Bool) → List (Fin n) → List (Fin n) → List FiniteGateCode
  | [], _, _ => []
  | (w,b)::rest, pre, zeroes =>
    if b then
      thermalMaskedX (w::pre).reverse (w::zeroes).reverse target work ++
        galNativeLess target work rest (w::pre) zeroes
    else galNativeLess target work rest (w::pre) (w::zeroes)

private theorem gal_native_less_eq {n : ℕ} (target : Fin n) (work : List (Fin n))
    (bits : List (Fin n × Bool)) (pre zeroes : List (Fin n)) :
    galNativeLess target work bits pre zeroes =
      thermalLessWord pre.reverse zeroes.reverse target work bits := by
  induction bits generalizing pre zeroes with
  | nil => rfl
  | cons bit bits ih =>
    rcases bit with ⟨w,b⟩
    cases b <;> simp [galNativeLess,thermalLessWord,List.reverse_cons,ih]

/-- Put the most significant cutoff bit on the first listed wire. -/
@[expose] def galThresholdBits {width n : ℕ} (wire : Fin width ↪ Fin n)
    (threshold : Fin (2^width)) : List (Fin n × Bool) :=
  List.ofFn (fun i => (wire i,(bitVecEquiv width).symm threshold i))

/-- Read a native binary counter with the same bit order as its
public cutoff. -/
@[expose] def galThresholdValue {width n : ℕ} (wire : Fin width ↪ Fin n)
    (x : Reg n) : Fin (2^width) :=
  bitVecEquiv width (fun i => x (wire i))

/-- Toggle the flag when the counter is strictly greater than `k`.
The flag flip followed by comparison with `k+1` complements the
strict-less-than event. Out-of-range thresholds emit the empty word. -/
@[expose] def galNativeThreshold {width n : ℕ} (wire : Fin width ↪ Fin n)
    (target : Fin n) (work : List (Fin n)) (k : ℕ) : List FiniteGateCode :=
  if h : k+1 < 2^width then
    FiniteGateCode.x target.val ::
      galNativeLess target work (galThresholdBits wire ⟨k+1,h⟩) [] []
  else []

private theorem gal_threshold_cutoff {width n : ℕ} (wire : Fin width ↪ Fin n)
    (threshold : Fin (2^width)) :
    thermalBitValue ((galThresholdBits wire threshold).map Prod.snd) = threshold.val := by
  simp [galThresholdBits,List.map_ofFn,Function.comp_def,thermalBitValue_ofFn]

private theorem gal_threshold_input {width n : ℕ} (wire : Fin width ↪ Fin n)
    (threshold : Fin (2^width)) (x : Reg n) :
    thermalBitValue ((galThresholdBits wire threshold).map (fun p => x p.1)) =
      (galThresholdValue wire x).val := by
  simp [galThresholdBits,galThresholdValue,List.map_ofFn,Function.comp_def,thermalBitValue_ofFn]

private theorem gal_threshold_flip_bit {n : ℕ} (target : Fin n) (x : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (finiteCodeCircuit n [FiniteGateCode.x target.val]) (qket x) =
      qket (Function.update x target (!(x target))) := by
  simpa [thermalComparatorWord,thermalBitValue] using
    (thermalComparatorWord_numeric true [] target [] (by simp) (by simp) x (by simp))

/-- The native gates implement the same flag and preserve the entire
rest of the input register. The logical counter value and the physical
binary word are compared in exactly the same order. -/
theorem gal_native_threshold_basis {width n : ℕ} (wire : Fin width ↪ Fin n)
    (target : Fin n) (work : List (Fin n)) (k : ℕ) (x : Reg n)
    (disjoint : (List.ofFn wire ++ target::work).Nodup) (enough : width ≤ work.length+2)
    (clean : ∀ w ∈ work, x w = false) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (finiteCodeCircuit n (galNativeThreshold wire target work k)) (qket x) =
      qket (Function.update x target
        (phaseThresholdFlip (2^width) k (galThresholdValue wire x,(x target,()))).2.1) := by
  by_cases hk : k+1 < 2^width
  · let ps := galThresholdBits wire ⟨k+1,hk⟩
    let x' := Function.update x target (!(x target))
    have disj : (ps.map Prod.fst ++ target::work).Nodup := by
      simpa [ps,galThresholdBits,List.map_ofFn,Function.comp_def] using disjoint
    have size : ps.length ≤ work.length+2 := by simpa [ps,galThresholdBits] using enough
    have clean' : ∀ w ∈ work, x' w = false := by
      intro w h
      have distinct : w ≠ target := fun eq => (List.nodup_cons.mp (List.nodup_append.mp disjoint).2.1).1
        (eq ▸ h)
      exact (Function.update_of_ne distinct _ _).trans (clean w h)
    have digits : galThresholdValue wire x' = galThresholdValue wire x := by
      unfold galThresholdValue
      congr 1
      funext i
      have distinct : wire i ≠ target := by
        intro eq
        have member : wire i ∈ List.ofFn wire := List.mem_ofFn.mpr ⟨i,rfl⟩
        exact List.disjoint_of_nodup_append disjoint (eq ▸ member) (List.mem_cons_self ..)
      exact Function.update_of_ne distinct _ _
    rw [galNativeThreshold, dite_eq_left hk, gal_native_less_eq]
    change Run _ (finiteCodeCircuit n ([FiniteGateCode.x target.val] ++
      thermalComparatorWord false ps target work)) _ = _
    rw [finiteCodeCircuit,List.map_append,run_append]
    change Run _ (finiteCodeCircuit n (thermalComparatorWord false ps target work))
      (Run _ (finiteCodeCircuit n [FiniteGateCode.x target.val]) (qket x)) = _
    rw [gal_threshold_flip_bit, thermalComparatorWord_numeric false ps target work disj size x' clean']
    rw [ite_eq_right (by decide : ¬(false : Bool) = true), gal_threshold_input, gal_threshold_cutoff, digits]
    simp only [phaseThresholdFlip]
    have flip : x' target = !(x target) := Function.update_self ..
    rw [flip]
    dsimp only [x']
    rw [Function.update_idem]
    by_cases above : k < (galThresholdValue wire x).val
    · have below : ¬(galThresholdValue wire x).val < k+1 := by omega
      cases x target <;> simp [above,below]
    · have below : (galThresholdValue wire x).val < k+1 := by omega
      cases x target <;> simp [above,below]
  · have notAbove : ¬ k < (galThresholdValue wire x).val := by
      have := (galThresholdValue wire x).isLt
      omega
    simp [galNativeThreshold,hk,phaseThresholdFlip,notAbove,finiteCodeCircuit,Function.update_eq_self]

/-- A threshold opcode expands to legal one- and two-wire gates with no
queries and at most `1 + 32 * width^2` gates. -/
theorem gal_native_threshold_resources {width n : ℕ} (wire : Fin width ↪ Fin n)
    (target : Fin n) (work : List (Fin n)) (k : ℕ)
    (disjoint : (List.ofFn wire ++ target::work).Nodup) (enough : width ≤ work.length+2) :
    let code := galNativeThreshold wire target work k
    let C := finiteCodeCircuit n code
    IsUnitaryCircuit C ∧ QueryCount C = 0 ∧ GateCount C ≤ 1+32*width^2 := by
  dsimp only
  by_cases hk : k+1 < 2^width
  · let ps := galThresholdBits wire ⟨k+1,hk⟩
    have disj : (ps.map Prod.fst ++ target::work).Nodup := by
      simpa [ps,galThresholdBits,List.map_ofFn,Function.comp_def] using disjoint
    have size : ps.length ≤ work.length+2 := by simpa [ps,galThresholdBits] using enough
    have ok := thermalComparatorWord_legal false ps target work disj size
    have bound := (thermalComparatorWord_cost false ps target work size).2.2
    rw [galNativeThreshold,dite_eq_left hk,gal_native_less_eq]
    let whole := FiniteGateCode.x target.val :: thermalComparatorWord false ps target work
    change IsUnitaryCircuit (finiteCodeCircuit n whole) ∧
      QueryCount (finiteCodeCircuit n whole) = 0 ∧ GateCount (finiteCodeCircuit n whole) ≤ 1+32*width^2
    obtain ⟨legal,queries,gates⟩ := (finite_gate_description_rejection_unitarity_and_counts n whole).2
      (by simpa [whole,finiteWordLegal,finiteCodeLegal,target.isLt] using ok)
    have sizeEq : ps.length = width := by simp [ps,galThresholdBits]
    rw [(finiteCodeCircuit_counts n _).2] at bound
    refine ⟨legal,queries,?_⟩
    rw [gates]
    change (thermalComparatorWord false ps target work).length+1 ≤ _
    simp only [ite_false, Bool.false_eq_true, sizeEq] at bound
    omega
  · simp [galNativeThreshold,hk,finiteCodeCircuit,IsUnitaryCircuit]

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
