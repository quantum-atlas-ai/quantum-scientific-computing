module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNativeCopy
public import Qatlib.Foundations.MatrixAlgebra.TupleMatrices.FiniteProduct
public import Qatlib.Foundations.BornMetrics.EventProbability

/-!
# Elementary gate tape and exact macro replacement


The tape contains only local wire operations and original queries. A
public macro is represented by its literal elementary gate sequence.
The semantic replacement theorem uses exactly the emitted tape, and
the interpreter records each operation as it executes it.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.MatrixAlgebra.TupleMatrices
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

/-- Run one of the four elementary gate types or an actual oracle call. -/
inductive GalElementaryInstruction (n : ℕ) where
  | gate (g : GalCopyGate n)
  | forward
  | backward
  deriving DecidableEq, Repr

/-- A macro carries a literal gate word. The two query cases have no
matrix payload and call the original oracle. -/
inductive GalElementaryMacro (n : ℕ) where
  | publicGates (operations : List (GalCopyGate n))
  | forward
  | backward

@[expose] def galPrependElementary {n : ℕ} (body : List (GalCopyGate n))
    (tail : List (GalElementaryInstruction n)) : List (GalElementaryInstruction n) :=
  match body with
  | [] => tail
  | g :: gs => .gate g :: galPrependElementary gs tail

/-- Emit each gate exactly once, with no length or array conversion
on the incoming tape. -/
@[expose] def galEmitElementary {n : ℕ} :
    List (GalElementaryMacro n) → List (GalElementaryInstruction n)
  | [] => []
  | .publicGates gs :: ms => galPrependElementary gs (galEmitElementary ms)
  | .forward :: ms => .forward :: galEmitElementary ms
  | .backward :: ms => .backward :: galEmitElementary ms

/-- Deliver the emitted gate or query exactly once, charging at the
point of delivery. -/
@[expose] def galDeliverElementary {m : Type → Type} [Monad m] {n : ℕ}
    (execute : GalElementaryInstruction n → m Unit) :
    List (GalElementaryInstruction n) → Nat → Nat → m (Nat × Nat)
  | [], q, g => pure (q,g)
  | ins :: rest, q, g => do
    execute ins
    match ins with
    | .gate _ => galDeliverElementary execute rest q (g+1)
    | .forward | .backward => galDeliverElementary execute rest (q+1) g

@[expose] noncomputable def galProjectElementary {n : ℕ} :
    GalElementaryInstruction n → AdjointStep (Reg n)
  | .gate g => .gate (reflectionGateMatrix (galCopyGateMatrix g))
  | .forward => .forward
  | .backward => .backward

@[expose] noncomputable def galProjectMacro {n : ℕ} :
    GalElementaryMacro n → AdjointStep (Reg n)
  | .publicGates gs => .gate (reflectionProgramMatrix (gs.map galCopyGateMatrix))
  | .forward => .forward
  | .backward => .backward

private theorem gal_eval_prepend {n : ℕ} (oracle : Matrix (Reg n) (Reg n) ℂ)
    (body : List (GalCopyGate n)) (tail : List (GalElementaryInstruction n)) :
    evaluate oracle (((galPrependElementary body tail).map galProjectElementary).reverse) =
      evaluate oracle ((tail.map galProjectElementary).reverse) *
        reflectionProgramMatrix (body.map galCopyGateMatrix) := by
  induction body with
  | nil => simp [galPrependElementary, reflectionProgramMatrix]
  | cons g gs ih =>
    simp only [galPrependElementary, List.map_cons, galProjectElementary, List.reverse_cons,
      evaluate_append, ih, reflectionProgramMatrix, evaluate, instructionMatrix, Matrix.mul_one,
      Matrix.mul_assoc]

/-- The exact same matrix acts on the initial state before and after
substituting literal elementary words for their public macros. -/
theorem gal_elementary_tape_semantics {n : ℕ} (oracle : Matrix (Reg n) (Reg n) ℂ)
    (code : List (GalElementaryMacro n)) :
    evaluate oracle (((galEmitElementary code).map galProjectElementary).reverse) =
      evaluate oracle ((code.map galProjectMacro).reverse) := by
  induction code with
  | nil => rfl
  | cons m ms ih =>
    cases m
    · simp only [galEmitElementary, gal_eval_prepend, ih, List.map_cons, List.reverse_cons,
        galProjectMacro, evaluate_append, evaluate, instructionMatrix, Matrix.mul_one]
    · simp only [galEmitElementary, List.map_cons, galProjectElementary, galProjectMacro,
        List.reverse_cons, evaluate_append, ih]
    · simp only [galEmitElementary, List.map_cons, galProjectElementary, galProjectMacro,
        List.reverse_cons, evaluate_append, ih]

theorem gal_elementary_tape_measure {n : ℕ} (oracle : Matrix (Reg n) (Reg n) ℂ)
    (code : List (GalElementaryMacro n)) (input : QState (Reg n)) (event : Finset (Reg n)) :
    MeasureProb (evaluate oracle (((galEmitElementary code).map galProjectElementary).reverse) *ᵥ
      input) event =
      MeasureProb (evaluate oracle ((code.map galProjectMacro).reverse) *ᵥ input) event := by
  rw [gal_elementary_tape_semantics]

@[expose] noncomputable def galElementaryCounts {n : ℕ}
    (code : List (GalElementaryInstruction n)) : ℕ × ℕ :=
  (adjointQueryCount (code.map galProjectElementary), adjointGateCount (code.map galProjectElementary))

theorem gal_elementary_delivery_counts {n : ℕ} (code : List (GalElementaryInstruction n)) (q g : ℕ) :
    (galDeliverElementary (m := Id) (fun _ => pure ()) code q g : ℕ × ℕ) =
      (q+(galElementaryCounts code).1, g+(galElementaryCounts code).2) := by
  induction code generalizing q g with
  | nil => simp [galDeliverElementary, galElementaryCounts, adjointQueryCount, adjointGateCount, pure]
  | cons i rest ih =>
    cases i <;> simp [galDeliverElementary, galElementaryCounts, galProjectElementary,
      adjointQueryCount, adjointGateCount, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Gate cost is the sum of the actual expanded words, and query cost
is unchanged by replacing public macros. -/
theorem gal_elementary_expansion_resources {n : ℕ} (code : List (GalElementaryMacro n)) :
    galElementaryCounts (galEmitElementary code) =
      (adjointQueryCount (code.map galProjectMacro),
        (code.map fun
          | .publicGates gs => gs.length
          | .forward | .backward => 0).sum) := by
  have prepend (gs : List (GalCopyGate n)) (tail : List (GalElementaryInstruction n)) :
      galElementaryCounts (galPrependElementary gs tail) =
        ((galElementaryCounts tail).1, gs.length + (galElementaryCounts tail).2) := by
    induction gs with
    | nil => simp [galPrependElementary]
    | cons g gs ih =>
      rw [galPrependElementary]
      change ((galElementaryCounts (galPrependElementary gs tail)).1,
        (galElementaryCounts (galPrependElementary gs tail)).2+1) = _
      rw [ih, List.length_cons]
      congr 1
      omega
  induction code with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | publicGates gs =>
      rw [galEmitElementary, prepend, ih]
      rfl
    | forward =>
      rw [galEmitElementary]
      change ((galElementaryCounts (galEmitElementary ms)).1+1,
        (galElementaryCounts (galEmitElementary ms)).2) = _
      rw [ih]
      simp only [List.map_cons, galProjectMacro, adjointQueryCount, List.sum_cons, zero_add]
    | backward =>
      rw [galEmitElementary]
      change ((galElementaryCounts (galEmitElementary ms)).1+1,
        (galElementaryCounts (galEmitElementary ms)).2) = _
      rw [ih]
      simp only [List.map_cons, galProjectMacro, adjointQueryCount, List.sum_cons, zero_add]

/-- Emit one Hadamard on each specified wire. -/
@[expose] def galEmitHadamards {n width : ℕ} (wire : Fin width ↪ Fin n) :
    (k : ℕ) → k ≤ width → List (GalCopyGate n)
  | 0, _ => []
  | k+1, h => .hadamard (wire ⟨k,Nat.lt_of_succ_le h⟩) ::
      galEmitHadamards wire k (Nat.le_of_succ_le h)

private theorem gal_emit_hadamards_length {n width : ℕ} (wire : Fin width ↪ Fin n)
    (k : ℕ) (h : k ≤ width) : (galEmitHadamards wire k h).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [galEmitHadamards, List.length_cons, ih]

private theorem gal_wire_tensor {n : ℕ} (w : Fin n) :
    wireGate n w Hadamard = tupleMatrix (fun j : Fin n =>
      if j = w then Hadamard else (1 : Matrix Bool Bool ℂ)) := by
  ext x y
  rw [wireGate_apply]
  unfold tupleMatrix
  let entry (j : Fin n) : ℂ :=
    (if j = w then Hadamard else (1 : Matrix Bool Bool ℂ)) (x j) (y j)
  change _ = ∏ j, entry j
  rw [Finset.prod_eq_mul_prod_sdiff_singleton w entry (by simp)]
  unfold entry
  have outside : (∏ j ∈ Finset.univ \ {w},
      (if j = w then Hadamard else (1 : Matrix Bool Bool ℂ)) (x j) (y j)) =
        if ∀ j, j ≠ w → x j = y j then 1 else 0 := by
    split_ifs with same
    · exact Finset.prod_eq_one (fun j hj => by
        have hj' := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2
        simp [hj', Matrix.one_apply, same j hj'])
    · push Not at same
      obtain ⟨j,hj,hd⟩ := same
      apply Finset.prod_eq_zero (i := j)
      · simp [hj]
      · simp [hj, hd]
  rw [outside]
  by_cases h : ∀ j, j ≠ w → x j = y j <;> simp [h]

set_option maxHeartbeats 1200000 in
private theorem gal_hadamards_tensor_prefix {n width : ℕ} (wire : Fin width ↪ Fin n)
    (k : ℕ) (h : k ≤ width) :
    reflectionProgramMatrix ((galEmitHadamards wire k h).map galCopyGateMatrix) =
      tupleMatrix (fun j : Fin n => if ∃ i : Fin width, i.val < k ∧ wire i = j then
        Hadamard else (1 : Matrix Bool Bool ℂ)) := by
  induction k with
  | zero =>
    simp [galEmitHadamards, reflectionProgramMatrix]
    ext u v
    simp only [Matrix.one_apply, tupleMatrix]
    by_cases e : u = v
    · simp [e]
    · rw [ite_eq_right e]
      have differ : ∃ j, u j ≠ v j := by
        by_contra! h
        exact e (funext h)
      obtain ⟨j,hj⟩ := differ
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
  | succ k ih =>
    let i : Fin width := ⟨k,Nat.lt_of_succ_le h⟩
    change reflectionProgramMatrix ((galEmitHadamards wire k (Nat.le_of_succ_le h)).map
      galCopyGateMatrix) * wireGate n (wire i) Hadamard = _
    rw [ih (Nat.le_of_succ_le h), gal_wire_tensor]
    let A (j : Fin n) : Matrix Bool Bool ℂ :=
      if ∃ l : Fin width, l.val < k ∧ wire l = j then Hadamard else 1
    let B (j : Fin n) : Matrix Bool Bool ℂ := if j = wire i then Hadamard else 1
    change tupleMatrix A * tupleMatrix B = _
    have hmul : tupleMatrix A * tupleMatrix B = tupleMatrix (fun j => A j * B j) := by
      convert tupleMatrix_mul (X := Fin n) (I := fun _ => Bool) (J := fun _ => Bool)
        (K := fun _ => Bool) A B using 1
      ext x y
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
    rw [hmul]
    apply congrArg (tupleMatrix (X := Fin n) (I := fun _ => Bool) (J := fun _ => Bool))
    funext j
    change (if ∃ l : Fin width, l.val < k ∧ wire l = j then Hadamard else 1) *
      (if j = wire i then Hadamard else 1) =
        if ∃ l : Fin width, l.val < k+1 ∧ wire l = j then Hadamard else 1
    by_cases eq : j = wire i
    · subst j
      have no : ¬∃ l : Fin width, l.val < k ∧ wire l = wire i := by
        rintro ⟨l,lt,e⟩
        have eq := congrArg Fin.val (wire.injective e)
        change l.val = k at eq
        omega
      have yes : ∃ l : Fin width, l.val < k+1 ∧ wire l = wire i := ⟨i,Nat.lt_succ_self k,rfl⟩
      rw [ite_eq_right no, ite_eq_left yes, ite_eq_left rfl, one_mul]
    · have e : (∃ l : Fin width, l.val < k + 1 ∧ wire l = j) ↔
          ∃ l : Fin width, l.val < k ∧ wire l = j := by
        constructor
        · rintro ⟨l,lt,same⟩
          refine ⟨l, ?_, same⟩
          by_contra hn
          have kl : l.val = k := by omega
          have li : l = i := Fin.ext kl
          exact eq (same.symm.trans (congrArg wire li))
        · rintro ⟨l,lt,same⟩
          exact ⟨l,lt.trans (Nat.lt_succ_self k),same⟩
      simp only [ite_eq_right eq, mul_one, e]

/-- The bitwise uniform preparation has one elementary gate per
allocated wire. It implements the public tensor Hadamard exactly. -/
theorem gal_elementary_uniform_macro {n width : ℕ} (wire : Fin width ↪ Fin n) :
    let m := GalElementaryMacro.publicGates (galEmitHadamards wire width le_rfl)
    galProjectMacro m = .gate (tupleMatrix (fun j : Fin n =>
      if j ∈ Set.range wire then Hadamard else 1)) ∧
      adjointGateCount ((galEmitElementary [m]).map galProjectElementary) = width := by
  dsimp only
  refine ⟨?_,?_⟩
  · simp only [galProjectMacro, gal_hadamards_tensor_prefix, AdjointStep.gate.injEq]
    congr 1
    funext j
    simp [Set.mem_range]
  · have count (body : List (GalCopyGate n)) :
        adjointGateCount ((galPrependElementary body []).map galProjectElementary) = body.length := by
      induction body with
      | nil => rfl
      | cons g gs ih =>
        simp only [galPrependElementary, List.map_cons, galProjectElementary, adjointGateCount, ih,
          List.length_cons, Nat.add_comm]
    exact (count _).trans (gal_emit_hadamards_length wire width le_rfl)

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
