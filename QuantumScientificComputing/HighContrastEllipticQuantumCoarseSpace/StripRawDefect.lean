module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripCoherentQueries
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# Raw edge responses for the asymmetric strip


The tape below loads the original edge word, acts on a payload while retaining the
address and answer, and then erases the answer and address. The payload can carry
amplitudes, so the same construction supports the strip's normalized edge defect.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

open scoped Matrix

open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

section Response

variable {J I Address : Type*} [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I] [Fintype Address] [DecidableEq Address] {b : ℕ}

@[expose] def stripResponseLayout :
    StripRawWorkspace (J × I) Address b ≃ J × StripRawWorkspace I Address b :=
  Equiv.prodAssoc J I (Address × (Fin b → Bool))

/-- A public payload operation controlled by the actual logical address and reply bits. -/
@[expose] noncomputable def stripRawResponseGate
    (U : I → (Fin b → Bool) → Matrix J J ℂ) :
    Matrix (StripRawWorkspace (J × I) Address b) (StripRawWorkspace (J × I) Address b) ℂ :=
  (Matrix.blockDiagonal fun x : StripRawWorkspace I Address b => U x.1 x.2.2).submatrix
    stripResponseLayout stripResponseLayout

private theorem response_block_unitary {W : Type*} [Fintype W] [DecidableEq W]
    (U : W → Matrix J J ℂ) (unitary : ∀ i, U i ∈ Matrix.unitaryGroup J ℂ) :
    Matrix.blockDiagonal U ∈ Matrix.unitaryGroup (J × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one]
  congr 1
  funext i
  change (U i)ᴴ * U i = 1
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (unitary i)

/-- A unitary operation on each payload fiber gives a unitary controlled response. -/
theorem strip_raw_response_gate_unitary (U : I → (Fin b → Bool) → Matrix J J ℂ)
    (unitary : ∀ i w, U i w ∈ Matrix.unitaryGroup J ℂ) :
    stripRawResponseGate (Address := Address) U ∈
      Matrix.unitaryGroup (StripRawWorkspace (J × I) Address b) ℂ := by
  unfold stripRawResponseGate
  apply Matrix.submatrix_equiv_mem_unitary.mpr
  exact response_block_unitary _ (fun x => unitary x.1 x.2.2)

/-- The tape uses two calls to the original word oracle on the same raw interface
as the precision lower bound. The public middle gate sees only the loaded reply. -/
@[expose] noncomputable def stripRawResponseTape (idle : Address) (address : I → Address)
    (U : I → (Fin b → Bool) → Matrix J J ℂ) :
    Circuit (StripRawWorkspace (J × I) Address b) :=
  let select := permMatrix (stripRawSelect (b := b) idle (address ∘ Prod.snd))
  [.gate select, .query, .gate (stripRawResponseGate U), .query, .gate select]

omit [Fintype J] [Fintype I] [Fintype Address] in
/-- Counts obtained from the same tape that executes. -/
theorem strip_raw_response_cost (idle : Address) (address : I → Address)
    (U : I → (Fin b → Bool) → Matrix J J ℂ) :
    QueryCount (stripRawResponseTape idle address U) = 2 ∧
      GateCount (stripRawResponseTape idle address U) = 3 := ⟨rfl, rfl⟩

/-- All explicit instructions preserve norm. -/
theorem strip_raw_response_tape_unitary (idle : Address) (address : I → Address)
    (U : I → (Fin b → Bool) → Matrix J J ℂ)
    (unitary : ∀ i w, U i w ∈ Matrix.unitaryGroup J ℂ) :
    IsUnitaryCircuit (stripRawResponseTape idle address U) := by
  have hs := permMatrix_unitary (strip_raw_select_involutive (b := b) idle (address ∘ Prod.snd)
    (I := J × I))
  simp only [stripRawResponseTape, isUnitaryCircuit_gate, isUnitaryCircuit_query]
  exact ⟨hs, strip_raw_response_gate_unitary U unitary, hs, isUnitaryCircuit_nil⟩

omit [DecidableEq J] in
private theorem block_response_apply {W : Type*} [Fintype W] [DecidableEq W]
    (U : W → Matrix J J ℂ) (ψ : QState (J × W)) (j : J) (w : W) :
    ApplyGate (Matrix.blockDiagonal U) ψ (j,w) =
      ∑ k : J, U w j k * ψ (k,w) := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

omit [DecidableEq J] in
private theorem response_gate_apply (U : I → (Fin b → Bool) → Matrix J J ℂ)
    (ψ : QState (StripRawWorkspace (J × I) Address b)) (j : J) (i : I)
    (a : Address) (w : Fin b → Bool) :
    ApplyGate (stripRawResponseGate U) ψ ((j,i),a,w) =
      ∑ k : J, U i w j k * ψ ((k,i),a,w) := by
  unfold stripRawResponseGate ApplyGate
  rw [Matrix.submatrix_mulVec_equiv]
  exact block_response_apply (fun x : StripRawWorkspace I Address b => U x.1 x.2.2)
    (ψ ∘ stripResponseLayout.symm) j (i,a,w)

/-- Exact clean-scratch action on arbitrary superpositions of logical addresses and payloads. -/
theorem strip_raw_response_run (idle : Address) (address : I → Address)
    (raw : Address → Fin b → Bool) (U : I → (Fin b → Bool) → Matrix J J ℂ)
    (ψ : QState (J × I)) :
    let clean := Ket (idle, fun _ : Fin b => false)
    Run (permMatrix (stripRawFlip raw)) (stripRawResponseTape idle address U)
        (TensorState ψ clean) =
      TensorState (ApplyGate (Matrix.blockDiagonal fun i => U i (raw (address i))) ψ) clean := by
  dsimp only
  funext ⟨⟨j,i⟩,a,w⟩
  simp only [stripRawResponseTape, Run]
  have hs := strip_raw_select_involutive (b := b) idle (address ∘ Prod.snd) (I := J × I)
  have hf := strip_raw_flip_involutive (I := J × I) raw
  rw [applyGate_permMatrix hs, applyGate_permMatrix hf]
  simp only [stripRawSelect, stripRawFlip, Function.comp_apply]
  rw [response_gate_apply]
  simp only [applyGate_permMatrix hf, applyGate_permMatrix hs]
  simp only [stripRawSelect, stripRawFlip, Function.comp_apply, Equiv.swap_apply_self]
  simp only [Equiv.swap_apply_def]
  by_cases h : (a,w) = (idle, fun _ : Fin b => false)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [tensorState_apply, block_response_apply]
    simp [tensorState_apply, Ket]
  · simp [tensorState_apply, Ket, h]

end Response


section Defect

variable {m b : ℕ}

local instance (n : ℕ) : DecidableEq (StripEdge n) :=
  inferInstanceAs (DecidableEq ((Bool × Bool) ⊕ (StripCrossing n ⊕ Fin (n+1))))

/-- Rows of the normalized reference incidence map. Its coefficients are fixed
by the geometry and the reference, which requires only the weak-section location. -/
@[expose] noncomputable def stripReferenceLift (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (x : StripCoordinate m → ℝ) (e : StripEdge m) : ℝ :=
  Real.sqrt (crossingConductance (fun i => a i.1) e) *
    crossingDrop m (stripDiagonalEquiv a pa x) e

private theorem strip_reference_weight_pos (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (e : StripEdge m) : 0 < crossingConductance (fun i => a i.1) e := by
  rcases e with e | e | e
  · simp [crossingConductance]
  · exact pa e.1
  · simp [crossingConductance]

/-- The public normalized incidence map is an isometry in the coordinate norm. -/
theorem strip_reference_lift_norm (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (x : StripCoordinate m → ℝ) :
    (∑ e, (stripReferenceLift a pa x e)^2) = ∑ j, (x j)^2 := by
  simp only [stripReferenceLift, mul_pow,
    Real.sq_sqrt (strip_reference_weight_pos a pa _).le]
  change asymmetricStripEnergy (fun i => a i.1) (stripDiagonalEquiv a pa x) = _
  rw [strip_reference_diagonal_form]
  apply Finset.sum_congr rfl
  intro j _
  change stripReferenceDiagonal a j * (x j / Real.sqrt (stripReferenceDiagonal a j))^2 = _
  rw [div_pow, Real.sq_sqrt (strip_reference_diagonal_pos a pa j).le]
  exact mul_div_cancel₀ _ (strip_reference_diagonal_pos a pa j).ne'

/-- The normalized residual of each crossing, with zero residual on public edges. -/
@[expose] noncomputable def stripRelativeDefect (a : Fin m → ℝ) (w : StripCrossing m → ℝ) :
    StripEdge m → ℝ
  | .inl _ => 0
  | .inr (.inl e) => (a e.1 - w e) / a e.1
  | .inr (.inr _) => 0

/-- Pairing through the edge diagonal gives the original stiffness defect. -/
theorem strip_relative_defect_pair (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (x y : StripCoordinate m → ℝ) :
    (∑ e, stripRelativeDefect a w e *
      (stripReferenceLift a pa x e * stripReferenceLift a pa y e)) =
      ∑ j, x j * stripInverseDefect a pa w pw y j := by
  rw [strip_inverse_defect_pair]
  apply Finset.sum_congr rfl
  intro e _
  rcases e with e | e | e
  · simp [stripRelativeDefect, crossingConductance]
  · simp only [stripRelativeDefect, stripReferenceLift, crossingConductance]
    rw [show
      (Real.sqrt (a e.1) * crossingDrop m (stripDiagonalEquiv a pa x) (.inr (.inl e))) *
        (Real.sqrt (a e.1) * crossingDrop m (stripDiagonalEquiv a pa y) (.inr (.inl e))) =
      (Real.sqrt (a e.1))^2 *
        (crossingDrop m (stripDiagonalEquiv a pa x) (.inr (.inl e)) *
          crossingDrop m (stripDiagonalEquiv a pa y) (.inr (.inl e))) by ring,
      Real.sq_sqrt (pa e.1).le]
    rw [← mul_assoc, div_mul_cancel₀ _ (pa e.1).ne']
  · simp [stripRelativeDefect, crossingConductance]

/-- Clamping off-promise replies makes the circuit unitary on the whole register space. -/
@[expose] noncomputable def stripDefectFlag (t : ℝ) : Matrix Bool Bool ℂ :=
  let c := max 0 (min t 1)
  Matrix.of fun i j => if i = j then (if i then -(c : ℂ) else (c : ℂ))
    else (Real.sqrt (1-c^2) : ℂ)

theorem strip_defect_flag_unitary (t : ℝ) : stripDefectFlag t ∈ Matrix.unitaryGroup Bool ℂ := by
  let c := max 0 (min t 1)
  have c0 : 0 ≤ c := le_max_left _ _
  have c1 : c ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have hs : (Real.sqrt (1-c^2))^2 = 1-c^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith only [mul_nonneg c0 (sub_nonneg.mpr c1), c1]))
  have hc : ((Real.sqrt (1-c^2) : ℝ) : ℂ)^2 = 1 - (c : ℂ)^2 := by exact_mod_cast hs
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  cases i <;> cases j <;>
    simp [stripDefectFlag,
      ← show c = max 0 (min t 1) by rfl]
  · linear_combination hc
  · ring
  · ring
  · linear_combination hc

theorem strip_defect_flag_corner (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    stripDefectFlag t false false = (t : ℂ) := by
  simp [stripDefectFlag, min_eq_left h1, max_eq_right h0]

/-- Public addresses use a dummy physical crossing. The response action at
a contact or rung ignores the dummy word. -/
@[expose] def stripDefectAddress (idle : StripCrossing m) : StripEdge m → StripCrossing m
  | .inl _ => idle
  | .inr (.inl e) => e
  | .inr (.inr _) => idle

/-- The original answer word supplies the coefficient of the flag on each edge.
The terminal flag measures the paired even and odd powers together. -/
@[expose] noncomputable def stripDefectResponse (D : ℕ) (a : Fin m → ℝ) (terminal : Bool)
    (e : StripEdge m) (reply : Fin b → Bool) : Matrix Bool Bool ℂ :=
  let defect := match e with
    | .inr (.inl e) => (a e.1 - stripWordWeight D reply) / a e.1
    | _ => 0
  stripDefectFlag (if terminal then Real.sqrt ((1+defect)/2) else defect)

/-- The elementary payload of a defect or terminal block uses the same raw XOR call. -/
@[expose] noncomputable def stripDefectTape (idle : StripCrossing m) (D : ℕ) (a : Fin m → ℝ)
    (terminal : Bool) :
    Circuit (StripRawWorkspace (Bool × StripEdge m) (StripCrossing m) b) :=
  stripRawResponseTape idle (stripDefectAddress idle) (stripDefectResponse D a terminal)

theorem strip_defect_tape_ledger (idle : StripCrossing m) (D : ℕ) (a : Fin m → ℝ)
    (terminal : Bool) :
    let C := stripDefectTape (b := b) idle D a terminal
    QueryCount C = 2 ∧ GateCount C = 3 ∧ IsUnitaryCircuit C := by
  obtain ⟨hQ,hG⟩ := strip_raw_response_cost idle (stripDefectAddress idle)
    (stripDefectResponse (b := b) D a terminal)
  exact ⟨hQ, hG, strip_raw_response_tape_unitary _ _ _ fun _ _ => strip_defect_flag_unitary _⟩

private theorem strip_relative_defect_bounds (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1) (e : StripEdge m) :
    0 ≤ stripRelativeDefect a w e ∧ stripRelativeDefect a w e ≤ 1/4 := by
  rcases e with e | e | e
  · norm_num [stripRelativeDefect]
  · simp only [stripRelativeDefect, div_nonneg_iff, div_le_iff₀ (pa e.1)]
    exact ⟨Or.inl ⟨sub_nonneg.mpr (hi e), (pa e.1).le⟩, by linarith only [lo e]⟩
  · norm_num [stripRelativeDefect]

/-- The clean-zero flag of the actual tape has precisely the amplitude needed
on each physical edge. It depends on the reply delivered by that tape. -/
theorem strip_defect_tape_corner (idle : StripCrossing m) (D : ℕ) (a : Fin m → ℝ)
    (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ stripWordWeight D (raw e))
    (hi : ∀ e, stripWordWeight D (raw e) ≤ a e.1) (terminal : Bool)
    (ψ : QState (StripEdge m)) (e : StripEdge m) :
    let clean := Ket (idle, fun _ : Fin b => false)
    let d := stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e
    let amplitude := if terminal then Real.sqrt ((1+d)/2) else d
    Run (permMatrix (stripRawFlip raw)) (stripDefectTape idle D a terminal)
        (TensorState (TensorState (Ket false) ψ) clean)
        ((false,e), idle, fun _ => false) = (amplitude : ℂ) * ψ e := by
  dsimp only
  rw [stripDefectTape, strip_raw_response_run]
  simp only [tensorState_apply, show Ket (idle, fun _ : Fin b => false)
    (idle, fun _ : Fin b => false) = 1 by simp [Ket], mul_one]
  rw [show ApplyGate (Matrix.blockDiagonal fun i =>
      stripDefectResponse D a terminal i (raw (stripDefectAddress idle i)))
      (TensorState (Ket false) ψ) (false,e) =
      stripDefectResponse D a terminal e (raw (stripDefectAddress idle e)) false false * ψ e by
    rw [block_response_apply]
    simp [tensorState_apply, Ket]]
  congr 1
  have eq :
    stripDefectResponse D a terminal e (raw (stripDefectAddress idle e)) =
      stripDefectFlag (if terminal then
        Real.sqrt ((1+stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e)/2)
        else stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e) := by
    rcases e with e | e | e <;> rfl
  rw [eq]
  obtain ⟨h0,h1⟩ := strip_relative_defect_bounds a pa _ lo hi e
  cases terminal
  · exact strip_defect_flag_corner _ h0 (h1.trans (by norm_num))
  · apply strip_defect_flag_corner
    · exact Real.sqrt_nonneg _
    · change Real.sqrt ((1 + stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e)/2) ≤ 1
      rw [Real.sqrt_le_iff]
      constructor <;> linarith


/-- The mass obtained by applying the actual terminal-flag corner to the
public reference lift after the prescribed number of defect steps. -/
@[expose] noncomputable def stripPairedLevel (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (x : StripCoordinate m → ℝ) (r : ℕ) : ℝ :=
  let y := ((stripInverseDefect a pa w pw)^r) x
  ∑ e, ((1 + stripRelativeDefect a w e)/2) * (stripReferenceLift a pa y e)^2

theorem strip_paired_level_pair (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (x : StripCoordinate m → ℝ) (r : ℕ) :
    let K := stripInverseDefect a pa w pw
    let y := (K^r) x
    2 * stripPairedLevel a pa w pw x r = ∑ j, y j * (y j + K y j) := by
  dsimp only
  rw [stripPairedLevel, Finset.mul_sum]
  have expand (d z : ℝ) : 2*((1+d)/2*z^2) = z^2+d*(z*z) := by ring
  simp only [expand, Finset.sum_add_distrib]
  rw [strip_reference_lift_norm, strip_relative_defect_pair a pa w pw]
  simp only [mul_add, Finset.sum_add_distrib, pow_two]

/-- The small-probability scale is uniform in the input and contrast. -/
theorem strip_paired_level_bound (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1)
    (x : StripCoordinate m → ℝ) (r : ℕ) :
    0 ≤ stripPairedLevel a pa w pw x r ∧
      stripPairedLevel a pa w pw x r ≤ (1/16 : ℝ)^r * ∑ j, (x j)^2 := by
  let K := stripInverseDefect a pa w pw
  have power : ∀ k : ℕ, (∑ j, ((K^k) x j)^2) ≤ (1/16 : ℝ)^k * ∑ j, (x j)^2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ' (1/16 : ℝ)]
      have contract := strip_inverse_defect_contraction a pa w pw lo hi ((K^k) x)
      change (∑ j, (K ((K^k) x) j)^2) ≤ (1/4 : ℝ)^2 * ∑ j, ((K^k) x j)^2 at contract
      rw [show (1/4 : ℝ)^2 = 1/16 by norm_num] at contract
      exact contract.trans (by rw [mul_assoc]; gcongr)
  refine ⟨Finset.sum_nonneg (fun e _ => ?_), ?_⟩
  · have d := (strip_relative_defect_bounds a pa w lo hi e).1
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · refine le_trans ?_ (power r)
    rw [← strip_reference_lift_norm a pa ((K^r) x)]
    refine Finset.sum_le_sum (fun e _ => ?_)
    have d := (strip_relative_defect_bounds a pa w lo hi e).2
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)

private theorem strip_defect_powers_pair (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (r : ℕ) (x z : StripCoordinate m → ℝ) :
    let K := stripInverseDefect a pa w pw
    (∑ j, (K^r) x j * z j) = ∑ j, x j * (K^r) z j := by
  dsimp only
  let K := stripInverseDefect a pa w pw
  have self (u v : StripCoordinate m → ℝ) :
      (∑ j, K u j * v j) = ∑ j, u j * K v j := by
    simp only [mul_comm (K u _)]
    -- The kernel expression is symmetric in the two reference lifts.
    calc
      (∑ j, v j * K u j) =
          ∑ e, stripRelativeDefect a w e *
            (stripReferenceLift a pa v e * stripReferenceLift a pa u e) :=
        (strip_relative_defect_pair a pa w pw v u).symm
      _ = ∑ e, stripRelativeDefect a w e *
            (stripReferenceLift a pa u e * stripReferenceLift a pa v e) := by
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = ∑ j, u j * K v j := strip_relative_defect_pair a pa w pw u v
  change (∑ j, (K^r) x j * z j) = ∑ j, x j * (K^r) z j
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    conv_lhs => simp only [pow_succ' K r, Module.End.mul_apply]
    rw [self, ih, pow_succ K r, Module.End.mul_apply]

private theorem strip_neumann_step {ι : Type*} (K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (x : ι → ℝ) (n : ℕ) :
    stripNeumannIterate K x (n+1) = stripNeumannIterate K x n + (K^n) x := by
  induction n with
  | zero => simp [stripNeumannIterate]
  | succ n ih =>
    rw [stripNeumannIterate, ih, map_add, pow_succ', Module.End.mul_apply]
    rw [← add_assoc, ← stripNeumannIterate, ih]

/-- Pairing powers halves the number of levels. Both powers in a pair are
obtained from a single terminal probability. -/
theorem strip_paired_level_sum (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (x : StripCoordinate m → ℝ) (d : ℕ) :
    let K := stripInverseDefect a pa w pw
    2 * ∑ r ∈ Finset.range d, stripPairedLevel a pa w pw x r =
      ∑ j, x j * stripNeumannIterate K x (2*d) j := by
  dsimp only
  let K := stripInverseDefect a pa w pw
  have single (r : ℕ) :
      2 * stripPairedLevel a pa w pw x r =
        (∑ j, x j * (K^(2*r)) x j) + ∑ j, x j * (K^(2*r+1)) x j := by
    rw [strip_paired_level_pair]
    change (∑ j, (K^r) x j * ((K^r) x j + K ((K^r) x) j)) = _
    simp only [mul_add, Finset.sum_add_distrib]
    rw [strip_defect_powers_pair a pa w pw r x ((K^r) x),
      strip_defect_powers_pair a pa w pw r x (K ((K^r) x))]
    rw [← Module.End.mul_apply (K^r) (K^r), ← pow_add,
      ← Module.End.mul_apply K (K^r), ← pow_succ',
      ← Module.End.mul_apply (K^r) (K^(r+1)), ← pow_add]
    rw [show r+r=2*r by omega, show r+(r+1)=2*r+1 by omega]
  change 2 * ∑ r ∈ Finset.range d, stripPairedLevel a pa w pw x r =
    ∑ j, x j * stripNeumannIterate K x (2*d) j
  induction d with
  | zero => simp [stripNeumannIterate]
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, single]
    rw [show 2*(d+1) = (2*d+1)+1 by omega, strip_neumann_step, strip_neumann_step K x (2*d)]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring


private noncomputable def referenceLiftLinear (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) :
    (StripCoordinate m → ℝ) →ₗ[ℝ] (StripEdge m → ℝ) where
  toFun := stripReferenceLift a pa
  map_add' x y := by
    funext e
    simp only [stripReferenceLift, map_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    funext e
    simp only [stripReferenceLift, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The incidence isometry has only public geometric coefficients. -/
@[expose] noncomputable def stripReferenceMatrix (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) :
    Matrix (StripEdge m) (StripCoordinate m) ℂ :=
  Matrix.of fun e j => stripReferenceLift a pa (Pi.single j 1) e

theorem strip_reference_matrix_apply (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (x : StripCoordinate m → ℝ) :
    (stripReferenceMatrix a pa).mulVec (fun j => (x j : ℂ)) =
      fun e => (stripReferenceLift a pa x e : ℂ) := by
  have eq : (∑ j, x j • Pi.single j (1 : ℝ)) = x := by
    funext j
    simp [Pi.single_apply, mul_ite]
  have h := congrFun (congrArg (referenceLiftLinear a pa) eq)
  funext e
  simp only [Matrix.mulVec, dotProduct, stripReferenceMatrix, Matrix.of_apply]
  have h' := h e
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
  change (∑ j, x j * stripReferenceLift a pa (Pi.single j 1) e) = _ at h'
  simp_rw [mul_comm _ ((x _) : ℂ)]
  exact_mod_cast h'

private theorem reference_lift_pair (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (x y : StripCoordinate m → ℝ) :
    (∑ e, stripReferenceLift a pa x e * stripReferenceLift a pa y e) = ∑ j, x j * y j := by
  have h := strip_reference_lift_norm a pa (x+y)
  have hadd := congrFun ((referenceLiftLinear a pa).map_add x y)
  change ∀ e, stripReferenceLift a pa (x+y) e =
    stripReferenceLift a pa x e + stripReferenceLift a pa y e at hadd
  simp only [hadd, Pi.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, strip_reference_lift_norm] at h
  linarith

theorem strip_reference_matrix_isometry (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) :
    (stripReferenceMatrix a pa)ᴴ * stripReferenceMatrix a pa = 1 := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, stripReferenceMatrix, Matrix.of_apply, ← starRingEnd_apply, Complex.conj_ofReal]
  have pair := reference_lift_pair a pa (Pi.single i 1) (Pi.single j 1)
  have scalar :
      (∑ k, (Pi.single i 1 : StripCoordinate m → ℝ) k *
        (Pi.single j 1 : StripCoordinate m → ℝ) k) = if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply]
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · simp
  rw [scalar] at pair
  have cast := congrArg (fun v : ℝ => (v : ℂ)) pair
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite, Complex.ofReal_one,
    Complex.ofReal_zero] using cast

/-- Swap the coordinate summand with the image of the reference incidence.
The orthogonal complement is fixed. -/
@[expose] noncomputable def stripReferenceSwap (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) :
    Matrix (StripCoordinate m ⊕ StripEdge m) (StripCoordinate m ⊕ StripEdge m) ℂ :=
  let F := stripReferenceMatrix a pa
  Matrix.fromBlocks 0 Fᴴ F (1-F*Fᴴ)

theorem strip_reference_swap_unitary (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) :
    stripReferenceSwap a pa ∈ Matrix.unitaryGroup (StripCoordinate m ⊕ StripEdge m) ℂ := by
  let F := stripReferenceMatrix a pa
  have hF : Fᴴ * F = 1 := strip_reference_matrix_isometry a pa
  have FFF : F * Fᴴ * F = F := by rw [Matrix.mul_assoc, hF, Matrix.mul_one]
  have FFFF : (F * Fᴴ) * (F * Fᴴ) = F * Fᴴ := by rw [← Matrix.mul_assoc, FFF]
  have FtFFt : Fᴴ * (F * Fᴴ) = Fᴴ := by rw [← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hB : (1-F*Fᴴ) * (1-F*Fᴴ) = 1-F*Fᴴ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, FFFF]
    simp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (Matrix.fromBlocks 0 Fᴴ F (1-F*Fᴴ))ᴴ * Matrix.fromBlocks 0 Fᴴ F (1-F*Fᴴ) = 1
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hF, hB,
    Matrix.mul_sub, Matrix.sub_mul, FFF, FtFFt, Matrix.fromBlocks_one]

/-- The physical stiffness defect is recovered by compressing the edge
diagonal between the reference incidence and its adjoint. -/
theorem strip_defect_compression (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (x : StripCoordinate m → ℝ) :
    let F := stripReferenceMatrix a pa
    Fᴴ.mulVec (fun e => ((stripRelativeDefect a w e * stripReferenceLift a pa x e : ℝ) : ℂ)) =
      fun j => (stripInverseDefect a pa w pw x j : ℂ) := by
  dsimp only
  funext j
  have h := strip_relative_defect_pair a pa w pw (Pi.single j 1) x
  have pick : (∑ i, (Pi.single j 1 : StripCoordinate m → ℝ) i *
        (stripInverseDefect a pa w pw) x i) = (stripInverseDefect a pa w pw) x j := by
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [pick] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, stripReferenceMatrix,
    Matrix.of_apply, ← starRingEnd_apply, Complex.conj_ofReal]
  exact_mod_cast (show
    (∑ e, stripReferenceLift a pa (Pi.single j 1) e *
      (stripRelativeDefect a w e * stripReferenceLift a pa x e)) =
        stripInverseDefect a pa w pw x j by
    rw [← h]
    apply Finset.sum_congr rfl
    intro e _
    ring)


/-- A block can use either the coordinate or edge summand without changing the
original oracle address and reply format. -/
abbrev StripDefectIndex (m : ℕ) := StripCoordinate m ⊕ StripEdge m

local instance (n : ℕ) : DecidableEq (StripDefectIndex n) :=
  inferInstanceAs (DecidableEq (StripCoordinate n ⊕ StripEdge n))

/-- The two-stage coherent word uses the public incidence swap, a raw
edge-controlled operation, and the inverse swap for a nonterminal step. -/
@[expose] noncomputable def stripNormalizedDefectTape (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (terminal : Bool) :
    Circuit (StripRawWorkspace (Bool × StripDefectIndex m) (StripCrossing m) b) :=
  let changeBasis := TensorGate (TensorGate (1 : Matrix Bool Bool ℂ) (stripReferenceSwap a pa)) 1
  .gate changeBasis ::
    (stripRawResponseTape idle
      (Sum.elim (fun _ : StripCoordinate m => idle) (stripDefectAddress idle))
      (Sum.elim (fun _ _ => 1) (stripDefectResponse D a terminal)) ++
      (if terminal then [] else [.gate changeBasis]))

theorem strip_normalized_defect_cost (idle : StripCrossing m) (D : ℕ) (a : Fin m → ℝ)
    (pa : ∀ i, 0 < a i) (terminal : Bool) :
    let C := stripNormalizedDefectTape (b := b) idle D a pa terminal
    QueryCount C = 2 ∧ GateCount C = if terminal then 4 else 5 := by
  cases terminal <;> exact ⟨rfl,rfl⟩

theorem strip_normalized_defect_unitary (idle : StripCrossing m) (D : ℕ) (a : Fin m → ℝ)
    (pa : ∀ i, 0 < a i) (terminal : Bool) :
    IsUnitaryCircuit (stripNormalizedDefectTape (b := b) idle D a pa terminal) := by
  have hSwap := tensorGate_unitary
    (tensorGate_unitary (Submonoid.one_mem (Matrix.unitaryGroup Bool ℂ))
      (strip_reference_swap_unitary a pa))
    (Submonoid.one_mem (Matrix.unitaryGroup (StripCrossing m × (Fin b → Bool)) ℂ))
  have payload (e : StripDefectIndex m) (w : Fin b → Bool) :
      Sum.elim (fun _ _ => (1 : Matrix Bool Bool ℂ)) (stripDefectResponse D a terminal) e w ∈
        Matrix.unitaryGroup Bool ℂ := by
    rcases e with _ | _
    · exact Submonoid.one_mem _
    · exact strip_defect_flag_unitary _
  have hResponse := strip_raw_response_tape_unitary idle
    (Sum.elim (fun _ : StripCoordinate m => idle) (stripDefectAddress idle)) _ payload
  rw [stripNormalizedDefectTape, isUnitaryCircuit_gate, isUnitaryCircuit_append]
  refine ⟨hSwap, hResponse, ?_⟩
  cases terminal
  · exact (isUnitaryCircuit_gate _ _).mpr ⟨hSwap, isUnitaryCircuit_nil⟩
  · exact isUnitaryCircuit_nil

private theorem apply_flag_independent {I : Type*} [Fintype I]
    (V : Matrix I I ℂ) (ψ : QState (Bool × I)) (c : Bool) (i : I) :
    ApplyGate (TensorGate (1 : Matrix Bool Bool ℂ) V) ψ (c,i) =
      ApplyGate V (fun j => ψ (c,j)) i := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  cases c <;> simp [TensorGate, Matrix.one_apply]

private theorem strip_swap_in (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (x : StripCoordinate m → ℝ) :
    ApplyGate (stripReferenceSwap a pa)
      (Sum.elim (fun j => (x j : ℂ)) 0) =
        Sum.elim (0 : StripCoordinate m → ℂ) (fun e => (stripReferenceLift a pa x e : ℂ)) := by
  rw [ApplyGate, stripReferenceSwap, Matrix.fromBlocks_mulVec]
  have zero : (Sum.elim (fun j => (x j : ℂ)) (0 : StripEdge m → ℂ)) ∘ Sum.inr = 0 := rfl
  rw [zero]
  simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]
  rw [show (Sum.elim (fun j => (x j : ℂ)) (0 : StripEdge m → ℂ)) ∘ Sum.inl =
      (fun j => (x j : ℂ)) by rfl, strip_reference_matrix_apply]

/-- A directly executed defect step has the correct clean-flag corner on
the coordinate summand for every real input vector. -/
theorem strip_normalized_defect_tape_corner (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ stripWordWeight D (raw e))
    (hi : ∀ e, stripWordWeight D (raw e) ≤ a e.1)
    (pw : ∀ e, 0 < stripWordWeight D (raw e))
    (x : StripCoordinate m → ℝ) (j : StripCoordinate m) :
    let clean := Ket (idle, fun _ : Fin b => false)
    let coord := Sum.elim (fun i => (x i : ℂ)) (0 : StripEdge m → ℂ)
    Run (permMatrix (stripRawFlip raw)) (stripNormalizedDefectTape idle D a pa false)
        (TensorState (TensorState (Ket false) coord) clean)
        ((false, Sum.inl j), idle, fun _ => false) =
      (stripInverseDefect a pa (fun e => stripWordWeight D (raw e)) pw x j : ℂ) := by
  dsimp only
  simp only [stripNormalizedDefectTape, Bool.false_eq_true, ite_false, Run,
    applyGate_tensorGate, applyGate_one, strip_swap_in]
  rw [run_append, strip_raw_response_run]
  simp only [Run, applyGate_tensorGate, applyGate_one, tensorState_apply,
    show Ket (idle, fun _ : Fin b => false) (idle, fun _ : Fin b => false) = 1 by simp [Ket],
    mul_one]
  rw [apply_flag_independent]
  let mid := fun e : StripDefectIndex m => Sum.elim (fun _ _ => (1 : Matrix Bool Bool ℂ))
    (stripDefectResponse D a false) e
      (raw (Sum.elim (fun _ : StripCoordinate m => idle) (stripDefectAddress idle) e))
  let edge := Sum.elim (0 : StripCoordinate m → ℂ)
    (fun e => (stripReferenceLift a pa x e : ℂ))
  have mid_eq : (fun e => ApplyGate (Matrix.blockDiagonal mid) (TensorState (Ket false) edge)
      (false,e)) =
        Sum.elim (0 : StripCoordinate m → ℂ)
          (fun e => ((stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e *
            stripReferenceLift a pa x e : ℝ) : ℂ)) := by
    funext i
    rw [block_response_apply]
    simp only [Fintype.sum_bool, tensorState_apply, Ket, reduceCtorEq, ite_false, ite_true,
      one_mul, zero_mul, mul_zero, zero_add]
    rcases i with j | e
    · simp [edge, mid]
    · have response : mid (.inr e) false false =
          (stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e : ℂ) := by
        have h : mid (.inr e) = stripDefectFlag
            (stripRelativeDefect a (fun c => stripWordWeight D (raw c)) e) := by
          rcases e with e | e | e <;> rfl
        rw [h]
        obtain ⟨h0,h1⟩ := strip_relative_defect_bounds a pa _ lo hi e
        exact strip_defect_flag_corner _ h0 (h1.trans (by norm_num))
      simp only [response, edge, Sum.elim_inr, Complex.ofReal_mul]
  change ApplyGate (stripReferenceSwap a pa)
    (fun e => ApplyGate (Matrix.blockDiagonal mid) (TensorState (Ket false) edge) (false,e))
      (Sum.inl j) = _
  rw [mid_eq, ApplyGate, stripReferenceSwap, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Matrix.zero_mulVec, zero_add, Function.comp_def]
  exact congrFun (strip_defect_compression a pa _ pw x) j


/-- Born mass of the actual clean-zero terminal flag for a supplied
coordinate branch. -/
@[expose] noncomputable def stripTerminalMeasuredMass (idle : StripCrossing m) (D : ℕ)
    (a : Fin m → ℝ) (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (y : StripCoordinate m → ℝ) : ℝ :=
  let clean := Ket (idle, fun _ : Fin b => false)
  let seed := TensorState (TensorState (Ket false)
    (fun e => (stripReferenceLift a pa y e : ℂ))) clean
  let output := Run (permMatrix (stripRawFlip raw)) (stripDefectTape idle D a true) seed
  ∑ e, ‖output ((false,e), idle, fun _ => false)‖^2

/-- On the coordinate branch of depth `r`, the measured terminal flag gives
the paired moment used by the finite inverse readout. -/
theorem strip_terminal_tape_mass (idle : StripCrossing m) (D : ℕ) (a : Fin m → ℝ)
    (pa : ∀ i, 0 < a i) (raw : StripCrossing m → Fin b → Bool)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ stripWordWeight D (raw e))
    (hi : ∀ e, stripWordWeight D (raw e) ≤ a e.1)
    (pw : ∀ e, 0 < stripWordWeight D (raw e))
    (x : StripCoordinate m → ℝ) (r : ℕ) :
    let w := fun e => stripWordWeight D (raw e)
    let y := ((stripInverseDefect a pa w pw)^r) x
    stripTerminalMeasuredMass idle D a pa raw y = stripPairedLevel a pa w pw x r := by
  dsimp only [stripTerminalMeasuredMass]
  unfold stripPairedLevel
  apply Finset.sum_congr rfl
  intro e _
  rw [strip_defect_tape_corner idle D a pa raw lo hi]
  simp only [ite_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have positive := (strip_relative_defect_bounds a pa _ lo hi e).1
  rw [Real.sq_sqrt (by positivity)]

/-- The sum of terminal branch masses approximates the physical inverse
moment with an explicit relative error at every finite cutoff. -/
theorem strip_paired_inverse_tail (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1) (d : ℕ) :
    let e := stripDiagonalEquiv a pa (stripPortSource m)
    let I := stripPortDrop (asymmetricStripSolve w pw)
    |2 * (∑ r ∈ Finset.range d, stripPairedLevel a pa w pw e r) - I| ≤
      (4/3 : ℝ)*(1/4 : ℝ)^(2*d) * I := by
  dsimp only
  rw [strip_paired_level_sum]
  exact strip_neumann_relative_tail a pa w pw lo hi (2*d)

end Defect

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
