module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripRawDefect

/-!
# Deferred-measurement product of strip defect steps


All branches keep their first rejection label. A fresh unused label at step
`j` receives the rejected part of label zero by a reversible swap.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

section Counter

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- Lift each literal instruction while leaving the rejection label unchanged. -/
@[expose] noncomputable def stripTagTape (L : Type*) [DecidableEq L] :
    Circuit I → Circuit (L × I)
  | [] => []
  | .gate U :: tail => .gate (TensorGate 1 U) :: stripTagTape L tail
  | .query :: tail => .query :: stripTagTape L tail

omit [Fintype I] [DecidableEq I] [Fintype L] in
theorem strip_tag_queries (C : Circuit I) :
    QueryCount (stripTagTape L C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [stripTagTape, QueryCount, ih]

omit [Fintype I] [DecidableEq I] [Fintype L] in
theorem strip_tag_gates (C : Circuit I) :
    GateCount (stripTagTape L C) = GateCount C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [stripTagTape, GateCount, ih]

theorem strip_tag_unitary (C : Circuit I) (unitary : IsUnitaryCircuit C) :
    IsUnitaryCircuit (stripTagTape L C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s with
    | gate U =>
      obtain ⟨hU,hC⟩ := (isUnitaryCircuit_gate U C).mp unitary
      exact (isUnitaryCircuit_gate _ _).mpr
        ⟨tensorGate_unitary (Submonoid.one_mem _) hU, ih hC⟩
    | query =>
      exact (isUnitaryCircuit_query _).mpr (ih ((isUnitaryCircuit_query _).mp unitary))

omit [DecidableEq I] in
private theorem tagged_gate_slice (U : Matrix I I ℂ) (ψ : QState (L × I)) (k : L) :
    (fun i => ApplyGate (TensorGate (1 : Matrix L L ℂ) U) ψ (k,i)) =
      ApplyGate U (fun i => ψ (k,i)) := by
  funext i
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [TensorGate, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq I] in
theorem strip_tag_run_slice (Q : Matrix I I ℂ) (C : Circuit I)
    (ψ : QState (L × I)) (k : L) :
    (fun i => Run (TensorGate (1 : Matrix L L ℂ) Q) (stripTagTape L C) ψ (k,i)) =
      Run Q C (fun i => ψ (k,i)) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s <;> simp only [stripTagTape, Run] <;> rw [ih, tagged_gate_slice]

omit [Fintype I] [Fintype L] in
/-- Putting the rejection label beside the logical index leaves the physical
address and XOR reply registers of the original query unchanged. -/
theorem strip_tag_raw_oracle {Address : Type*} [DecidableEq Address] {b : ℕ}
    (raw : Address → Fin b → Bool) :
    let layout := stripResponseLayout (J := L) (I := I) (Address := Address) (b := b)
    (TensorGate (1 : Matrix L L ℂ) (permMatrix (stripRawFlip (I := I) raw))).submatrix layout layout =
      permMatrix (stripRawFlip (I := L × I) raw) := by
  dsimp only
  apply Matrix.ext
  intro ⟨⟨k,i⟩,a,w⟩ ⟨⟨l,j⟩,a',w'⟩
  by_cases h : k = l <;> simp [TensorGate, stripResponseLayout,
    permMatrix, stripRawFlip, h]

/-- Preserve the data and swap the neutral and fresh labels only on rejection. -/
@[expose] def stripRejectFlip {d : ℕ} (fresh : Fin (d+1)) (accept : I → Bool)
    (i : Fin (d+1) × I) : Fin (d+1) × I :=
  (if accept i.2 then i.1 else Equiv.swap 0 fresh i.1, i.2)

omit [Fintype I] [DecidableEq I] in
theorem strip_reject_involutive {d : ℕ} (fresh : Fin (d+1)) (accept : I → Bool) :
    Function.Involutive (stripRejectFlip fresh accept) := by
  intro i
  rcases i with ⟨k,i⟩
  cases h : accept i <;> simp [stripRejectFlip, h]

/-- Execute the same circuit at each step and record rejection on a fresh label. -/
@[expose] noncomputable def stripTaggedProduct (d : ℕ) (accept : I → Bool) (C : Circuit I) :
    (r : ℕ) → r ≤ d → Circuit (Fin (d+1) × I)
  | 0, _ => []
  | r+1, hr => stripTaggedProduct d accept C r (by omega) ++ stripTagTape _ C ++
      [.gate (permMatrix (stripRejectFlip ⟨r+1, by omega⟩ accept))]

omit [Fintype I] in
theorem strip_tagged_product_queries (d : ℕ) (accept : I → Bool) (C : Circuit I)
    (r : ℕ) (hr : r ≤ d) :
    QueryCount (stripTaggedProduct d accept C r hr) = r * QueryCount C := by
  induction r with
  | zero => simp [stripTaggedProduct]
  | succ r ih =>
    simp [stripTaggedProduct, queryCount_append, strip_tag_queries, ih, Nat.succ_mul]

omit [Fintype I] in
theorem strip_tagged_product_gates (d : ℕ) (accept : I → Bool) (C : Circuit I)
    (r : ℕ) (hr : r ≤ d) :
    GateCount (stripTaggedProduct d accept C r hr) = r * (GateCount C + 1) := by
  induction r with
  | zero => simp [stripTaggedProduct]
  | succ r ih =>
    simp only [stripTaggedProduct, gateCount_append, strip_tag_gates, ih, Nat.succ_mul]
    rfl

theorem strip_tagged_product_unitary (d : ℕ) (accept : I → Bool) (C : Circuit I)
    (unitary : IsUnitaryCircuit C) (r : ℕ) (hr : r ≤ d) :
    IsUnitaryCircuit (stripTaggedProduct d accept C r hr) := by
  induction r with
  | zero => exact isUnitaryCircuit_nil
  | succ r ih =>
    simp only [stripTaggedProduct, isUnitaryCircuit_append, isUnitaryCircuit_gate]
    exact ⟨⟨ih (by omega), strip_tag_unitary C unitary⟩,
      permMatrix_unitary (strip_reject_involutive _ _), isUnitaryCircuit_nil⟩

/-- Mathematical projection onto the surviving branch. -/
@[expose] noncomputable def stripProjectedProduct (accept : I → Bool) (Q : Matrix I I ℂ)
    (C : Circuit I) (ψ : QState I) : ℕ → QState I
  | 0 => ψ
  | r+1 => fun i => if accept i then Run Q C (stripProjectedProduct accept Q C ψ r) i else 0

omit [DecidableEq I] in
private theorem strip_run_zero (Q : Matrix I I ℂ) (C : Circuit I) : Run Q C 0 = 0 := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s <;> simp only [Run, ApplyGate, Matrix.mulVec_zero, ih]

/-- The actual neutral slice is the projected product. Unused labels have zero
amplitude independent of the oracle and of the contents of rejected slices. -/
theorem strip_tagged_product_run (d : ℕ) (accept : I → Bool) (Q : Matrix I I ℂ)
    (C : Circuit I) (ψ : QState I) (r : ℕ) (hr : r ≤ d) :
    let W := Run (TensorGate (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) Q)
      (stripTaggedProduct d accept C r hr) (TensorState (Ket (0 : Fin (d+1))) ψ)
    (fun i => W (0,i)) = stripProjectedProduct accept Q C ψ r ∧
      ∀ k : Fin (d+1), r < k.val → (fun i => W (k,i)) = 0 := by
  dsimp only
  induction r with
  | zero =>
    constructor
    · funext i
      simp [stripTaggedProduct, stripProjectedProduct, tensorState_apply, Ket]
    · intro k hk
      have h : k ≠ 0 := by intro e; subst k; exact (Nat.lt_irrefl 0 hk)
      funext i
      simp [stripTaggedProduct, tensorState_apply, Ket, h]
  | succ r ih =>
    let mid : Fin (d+1) := ⟨r+1, by omega⟩
    let old := Run (TensorGate (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) Q)
      (stripTaggedProduct d accept C r (by omega)) (TensorState (Ket (0 : Fin (d+1))) ψ)
    let next := Run (TensorGate (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) Q)
      (stripTagTape (Fin (d+1)) C) old
    obtain ⟨h0, hEmpty⟩ := ih (by omega)
    have known : ∀ k : Fin (d+1), (fun i => next (k,i)) = Run Q C (fun i => old (k,i)) := by
      intro k
      exact strip_tag_run_slice Q C old k
    have zero (k : Fin (d+1)) (hk : r < k.val) : ∀ i, next (k,i) = 0 := by
      intro i
      exact congrFun ((known k).trans (by rw [hEmpty k hk, strip_run_zero])) i
    simp only [stripTaggedProduct, run_append, Run]
    constructor
    · funext i
      rw [applyGate_permMatrix (strip_reject_involutive mid accept)]
      cases h : accept i
      · simp only [stripRejectFlip, h, Bool.false_eq_true, ite_false, Equiv.swap_apply_left,
          stripProjectedProduct]
        exact zero mid (by change r < r+1; omega) i
      · simp only [stripRejectFlip, h, ite_true, stripProjectedProduct]
        exact congrFun ((known 0).trans (by rw [h0])) i
    · intro k hk
      have hkn : k ≠ mid := by intro e; subst k; exact (Nat.lt_irrefl (r+1) hk)
      have hk0 : k ≠ 0 := by intro e; subst k; exact Nat.not_lt_zero _ hk
      funext i
      rw [applyGate_permMatrix (strip_reject_involutive mid accept)]
      simp only [stripRejectFlip, Equiv.swap_apply_of_ne_of_ne hk0 hkn, ite_self]
      exact zero k (by omega) i

end Counter

section Strip

variable {m b : ℕ}

local instance (n : ℕ) : DecidableEq (StripEdge n) :=
  inferInstanceAs (DecidableEq ((Bool × Bool) ⊕ (StripCrossing n ⊕ Fin (n+1))))

local instance (n : ℕ) : DecidableEq (StripDefectIndex n) :=
  inferInstanceAs (DecidableEq (StripCoordinate n ⊕ StripEdge n))

local instance (n width : ℕ) : DecidableEq
    (StripRawWorkspace (Bool × StripDefectIndex n) (StripCrossing n) width) :=
  inferInstanceAs (DecidableEq ((Bool × StripDefectIndex n) ×
    (StripCrossing n × (Fin width → Bool))))

/-- The live label uses a coordinate, a clean flag, and clean oracle scratch. -/
@[expose] def stripDefectAccept (idle : StripCrossing m) :
    StripRawWorkspace (Bool × StripDefectIndex m) (StripCrossing m) b → Bool
  | ((false, .inl _), addr, reply) => decide ((addr,reply) = (idle, fun _ => false))
  | _ => false

/-- Embed a coordinate state with both the flag and original query scratch clean. -/
@[expose] noncomputable def stripDefectSeed (idle : StripCrossing m) (b : ℕ)
    (x : StripCoordinate m → ℝ) :
    QState (StripRawWorkspace (Bool × StripDefectIndex m) (StripCrossing m) b) :=
  TensorState (TensorState (Ket false) (Sum.elim (fun i => (x i : ℂ)) (0 : StripEdge m → ℂ)))
    (Ket (idle, fun _ => false))

/-- The surviving slice of the paid product agrees with the physical defect power.
Rejected branches are handled coherently by the reversible rejection counter. -/
theorem strip_raw_power_surviving_slice (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ stripWordWeight D (raw e))
    (hi : ∀ e, stripWordWeight D (raw e) ≤ a e.1)
    (pw : ∀ e, 0 < stripWordWeight D (raw e))
    (x : StripCoordinate m → ℝ) (r d : ℕ) (hr : r ≤ d) :
    let Q := permMatrix (stripRawFlip (I := Bool × StripDefectIndex m) raw)
    let C := stripNormalizedDefectTape (b := b) idle D a pa false
    let live := stripDefectAccept (b := b) idle
    let state := Run (TensorGate (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) Q)
      (stripTaggedProduct d live C r hr) (TensorState (Ket (0 : Fin (d+1))) (stripDefectSeed idle b x))
    (fun i => state (0,i)) = stripDefectSeed idle b
      ((stripInverseDefect a pa (fun e => stripWordWeight D (raw e)) pw ^ r) x) := by
  dsimp only
  let Q := permMatrix (stripRawFlip (I := Bool × StripDefectIndex m) raw)
  let C := stripNormalizedDefectTape (b := b) idle D a pa false
  let live := stripDefectAccept (b := b) idle
  let K := stripInverseDefect a pa (fun e => stripWordWeight D (raw e)) pw
  rw [(strip_tagged_product_run d live Q C (stripDefectSeed idle b x) r hr).1]
  show stripProjectedProduct live Q C (stripDefectSeed idle b x) r =
    stripDefectSeed idle b ((K^r) x)
  induction r with
  | zero => simp [stripProjectedProduct]
  | succ r ih =>
    rw [stripProjectedProduct, ih (by omega), pow_succ', Module.End.mul_apply]
    funext ⟨⟨flag,data⟩,addr,reply⟩
    cases flag with
    | false =>
      cases data with
      | inr e => simp [live, stripDefectAccept, stripDefectSeed, tensorState_apply]
      | inl j =>
        by_cases clean : (addr,reply) = (idle, fun _ : Fin b => false)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj clean
          simp [live, stripDefectAccept, stripDefectSeed, tensorState_apply, Ket]
          exact strip_normalized_defect_tape_corner _ D a pa raw lo hi pw ((K^r) x) j
        · simp [live, stripDefectAccept, stripDefectSeed, tensorState_apply, Ket, clean]
    | true =>
      cases data <;> simp [live, stripDefectAccept, stripDefectSeed, tensorState_apply, Ket]

private theorem tagged_term_block {J : Type*} [Fintype J] [DecidableEq J]
    (U : J → Matrix Bool Bool ℂ) (state : QState J) (j : J) :
    ApplyGate (Matrix.blockDiagonal U) (TensorState (Ket false) state) (false,j) =
      U j false false * state j := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.blockDiagonal_apply, tensorState_apply, Ket, reduceCtorEq, ite_false, ite_true,
    one_mul, zero_mul, mul_zero, ite_mul, Finset.sum_const_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ]

private theorem normalized_terminal_edge (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (x : StripCoordinate m → ℝ) (e : StripEdge m) :
    let clean := Ket (idle, fun _ : Fin b => false)
    Run (permMatrix (stripRawFlip raw)) (stripNormalizedDefectTape idle D a pa true)
        (stripDefectSeed idle b x)
        ((false, Sum.inr e), idle, fun _ => false) =
      Run (permMatrix (stripRawFlip raw)) (stripDefectTape idle D a true)
        (TensorState (TensorState (Ket false) (fun e => (stripReferenceLift a pa x e : ℂ))) clean)
        ((false, e), idle, fun _ => false) := by
  dsimp only
  have prepare :
      ApplyGate (stripReferenceSwap a pa)
        (Sum.elim (fun j => (x j : ℂ)) (0 : StripEdge m → ℂ)) =
          Sum.elim (0 : StripCoordinate m → ℂ) (fun e => (stripReferenceLift a pa x e : ℂ)) := by
    rw [ApplyGate, stripReferenceSwap, Matrix.fromBlocks_mulVec]
    have zero : (Sum.elim (fun j => (x j : ℂ)) (0 : StripEdge m → ℂ)) ∘ Sum.inr = 0 := rfl
    rw [zero]
    simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]
    rw [show (Sum.elim (fun j => (x j : ℂ)) (0 : StripEdge m → ℂ)) ∘ Sum.inl =
        (fun j => (x j : ℂ)) by rfl, strip_reference_matrix_apply]
  simp only [stripNormalizedDefectTape, ite_true, List.append_nil, Run, stripDefectSeed,
    applyGate_tensorGate, applyGate_one, prepare]
  rw [strip_raw_response_run, stripDefectTape, strip_raw_response_run]
  simp only [tensorState_apply]
  rw [tagged_term_block, tagged_term_block]
  rfl

/-- A complete level uses the accepted branch from the first `r` raw
defect steps and the terminal gate on the same oracle and scratch registers. -/
@[expose] noncomputable def stripRawLevelTape (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (r : ℕ) :
    Circuit (Fin (r+1) × StripRawWorkspace (Bool × StripDefectIndex m) (StripCrossing m) b) :=
  stripTaggedProduct r (stripDefectAccept idle) (stripNormalizedDefectTape idle D a pa false) r le_rfl
    ++ stripTagTape _ (stripNormalizedDefectTape idle D a pa true)

theorem strip_raw_level_cost (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (r : ℕ) :
    let C := stripRawLevelTape (b := b) idle D a pa r
    QueryCount C = 2 * (r+1) ∧ GateCount C = 6*r+4 := by
  have init := strip_normalized_defect_cost (b := b) idle D a pa false
  have readout := strip_normalized_defect_cost (b := b) idle D a pa true
  constructor
  · rw [stripRawLevelTape, queryCount_append, strip_tagged_product_queries, strip_tag_queries,
      init.1, readout.1]
    omega
  · rw [stripRawLevelTape, gateCount_append, strip_tagged_product_gates, strip_tag_gates,
      init.2, readout.2]
    change r * (5+1) + 4 = 6*r+4
    omega

theorem strip_raw_level_unitary (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (r : ℕ) :
    IsUnitaryCircuit (stripRawLevelTape (b := b) idle D a pa r) := by
  rw [stripRawLevelTape, isUnitaryCircuit_append]
  exact ⟨strip_tagged_product_unitary _ _ _ (strip_normalized_defect_unitary idle D a pa false) _ _,
    strip_tag_unitary _ (strip_normalized_defect_unitary idle D a pa true)⟩

/-- Dimension of the actual level register before the outer estimation counter. -/
theorem strip_raw_level_space (m b r : ℕ) :
    Fintype.card (Fin (r+1) × StripRawWorkspace
      (Bool × StripDefectIndex m) (StripCrossing m) b) =
      (r+1)*2*(7*m+8)*(4*m)*2^b := by
  simp [StripRawWorkspace, StripDefectIndex, StripCoordinate, StripSection, StripEdge, StripCrossing]
  ring

/-- State produced by the actual raw level tape. -/
@[expose] noncomputable def stripRawLevelState (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (x : StripCoordinate m → ℝ) (r : ℕ) :
    QState (Fin (r+1) × StripRawWorkspace (Bool × StripDefectIndex m) (StripCrossing m) b) :=
  let Q := permMatrix (stripRawFlip (I := Bool × StripDefectIndex m) raw)
  Run (TensorGate (1 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) Q)
    (stripRawLevelTape idle D a pa r) (TensorState (Ket (0 : Fin (r+1))) (stripDefectSeed idle b x))

theorem strip_raw_level_state_normalized (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (x : StripCoordinate m → ℝ) (unit : ∑ j, (x j)^2 = 1) (r : ℕ) :
    Normalized (stripRawLevelState idle D a pa raw x r) := by
  have hcoord : Normalized (Sum.elim (fun j => (x j : ℂ)) (0 : StripEdge m → ℂ)) := by
    simpa only [Normalized, BornProb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero] using unit
  unfold stripRawLevelState stripDefectSeed
  exact (strip_raw_level_unitary (b := b) idle D a pa r).normalized_run
    (tensorGate_unitary (Submonoid.one_mem _) (permMatrix_unitary (strip_raw_flip_involutive raw)))
    (normalized_tensorState (normalized_ket _)
      (normalized_tensorState (normalized_tensorState (normalized_ket _) hcoord) (normalized_ket _)))

/-- The live label and clean flag on the edge summand define the terminal
Born mass. For a unit input this is the probability of that event. -/
@[expose] noncomputable def stripRawLevelMeasuredMass (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (x : StripCoordinate m → ℝ) (r : ℕ) : ℝ :=
  ∑ e, ‖stripRawLevelState idle D a pa raw x r (0, (false, Sum.inr e), idle, fun _ => false)‖^2

/-- The terminal weight of a complete paid level agrees with the paired
Neumann moment on every promised asymmetric edge word. -/
theorem strip_raw_level_measured_mass (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ stripWordWeight D (raw e))
    (hi : ∀ e, stripWordWeight D (raw e) ≤ a e.1)
    (pw : ∀ e, 0 < stripWordWeight D (raw e))
    (x : StripCoordinate m → ℝ) (r : ℕ) :
    stripRawLevelMeasuredMass idle D a pa raw x r =
      stripPairedLevel a pa (fun e => stripWordWeight D (raw e)) pw x r := by
  let K := stripInverseDefect a pa (fun e => stripWordWeight D (raw e)) pw
  rw [← strip_terminal_tape_mass idle D a pa raw lo hi pw x r]
  simp only [stripRawLevelMeasuredMass, stripRawLevelState, stripRawLevelTape, run_append, stripTerminalMeasuredMass]
  have surviving := strip_raw_power_surviving_slice idle D a pa raw lo hi pw x r r le_rfl
  dsimp only at surviving
  apply Finset.sum_congr rfl
  intro e _
  let Q := permMatrix (stripRawFlip (I := Bool × StripDefectIndex m) raw)
  let old := Run (TensorGate (1 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) Q)
    (stripTaggedProduct r (stripDefectAccept idle) (stripNormalizedDefectTape idle D a pa false) r le_rfl)
    (TensorState (Ket (0 : Fin (r+1))) (stripDefectSeed idle b x))
  have step := strip_tag_run_slice Q (stripNormalizedDefectTape (b := b) idle D a pa true)
    old (0 : Fin (r+1))
  rw [congrFun step ((false, Sum.inr e), idle, fun _ => false), surviving]
  rw [normalized_terminal_edge idle D a pa raw ((K^r) x) e]

/-- Finite inverse readout from the observable probabilities of the actual
raw level tapes, with no assumed preparation of the intermediate powers. -/
theorem strip_raw_level_inverse_tail (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ stripWordWeight D (raw e))
    (hi : ∀ e, stripWordWeight D (raw e) ≤ a e.1)
    (pw : ∀ e, 0 < stripWordWeight D (raw e)) (d : ℕ) :
    let e := stripDiagonalEquiv a pa (stripPortSource m)
    let I := stripPortDrop (asymmetricStripSolve (fun j => stripWordWeight D (raw j)) pw)
    |2 * (∑ r ∈ Finset.range d, stripRawLevelMeasuredMass idle D a pa raw e r) - I| ≤
      (4/3 : ℝ)*(1/4 : ℝ)^(2*d) * I := by
  dsimp only
  simp only [strip_raw_level_measured_mass idle D a pa raw lo hi pw]
  exact strip_paired_inverse_tail a pa (fun e => stripWordWeight D (raw e)) pw lo hi d

end Strip

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
