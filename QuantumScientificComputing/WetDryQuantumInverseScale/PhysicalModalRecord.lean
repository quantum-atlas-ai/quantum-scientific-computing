module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalLoads
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The two zero-frequency columns and the contact columns at every other
frequency initialize the actual augmented Schur records. A zero-frequency
gauge removes one coordinate without changing any of the three readouts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalRecord

open scoped BigOperators
open Real GridOracle GridGreen SegmentInitialization SchurTrace PhysicalModalLoads
noncomputable section

/-- Only the constant horizontal mode needs a gauge. Its pinned coordinate
    is the central dry column, which is zero in the odd subspace. -/
def interior {n : ℕ} [NeZero n] (j : ZMod n) : Finset (ZMod n) :=
  if j = 0 then Finset.univ.erase 0 else Finset.univ

def gauge {n : ℕ} (j : ZMod n) (u : ZMod n → ℝ) (x : ZMod n) : ℝ :=
  if j = 0 then u x-u 0 else u x

theorem gauge_zero {n : ℕ} (u : ZMod n → ℝ) (x : ZMod n) :
    gauge 0 u x = u x-u 0 := by unfold gauge; rw [ite_eq_left rfl]

theorem gauge_ne {n : ℕ} (j : ZMod n) (h : j ≠ 0) (u : ZMod n → ℝ) :
    gauge j u = u := by funext x; unfold gauge; rw [ite_eq_right h]

theorem unweighted_zero_constant {n : ℕ} [NeZero n] (c : ℝ) :
    (unweighted (0 : ZMod n)).mulVec (fun _ => c) = 0 := by
  funext x
  rw [unweighted_apply, zero_symbol]
  change (n : ℝ)^2*((2+0)*c-c-c) = 0
  ring

theorem modal_zero_constant {n : ℕ} [NeZero n] (τ c : ℝ) :
    (modalMatrix τ (0 : ZMod n)).mulVec (fun _ => c) = 0 := by
  funext x
  rw [modalMatrix_apply, unweighted_zero_constant]
  simp only [Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero]

theorem gauge_mulVec {n : ℕ} [NeZero n] (τ : ℝ) (j : ZMod n) (u : ZMod n → ℝ) :
    (modalMatrix τ j).mulVec (gauge j u) = (modalMatrix τ j).mulVec u := by
  by_cases h : j = 0
  · subst j
    have hg : gauge 0 u = u-(fun _ => u 0) := by funext x; simp [gauge]
    rw [hg, Matrix.mulVec_sub, modal_zero_constant, sub_zero]
  · rw [gauge_ne j h]

theorem sum_mulVec_on_interior {n : ℕ} [NeZero n] (j : ZMod n)
    (f : ZMod n → ℝ) (u : ZMod n → ℝ) :
    ∑ x ∈ interior j, f x*gauge j u x = ∑ x, f x*gauge j u x := by
  by_cases h : j = 0
  · subst j
    have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod n)))
      (fun x => f x*gauge 0 u x) (Finset.mem_univ (0 : ZMod n))
    have hz : f 0*gauge 0 u 0 = 0 := by rw [gauge_zero, sub_self, mul_zero]
    rw [hz,add_zero] at hs
    have hi : interior (0 : ZMod n) = Finset.univ.erase 0 := by unfold interior; rw [ite_eq_left rfl]
    rw [hi]
    exact hs
  · simp [interior,h]

theorem driveEigenvalue_pos {n : ℕ} (hn : 1 < n) : 0 < driveEigenvalue n := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < π/(n : ℝ) := by positivity
  have hlt : π/(n : ℝ) < π := (div_lt_iff₀ (by linarith)).2 (by
    nlinarith only [mul_pos pi_pos (sub_pos.mpr hn')])
  unfold driveEigenvalue
  have hsin := sin_pos_of_pos_of_lt_pi hp hlt
  positivity

theorem drive_pair_gauge {n : ℕ} [NeZero n] (hn : 1 < n) (u : ZMod n → ℝ) :
    realColumnPair (driveColumn (n := n)) (gauge 0 u) = realColumnPair driveColumn u := by
  have h := unweighted_move (0 : ZMod n) (driveColumn (n := n)) (fun _ => u 0)
  rw [unweighted_zero_constant, drive_column_eigen (by omega)] at h
  unfold realColumnPair at h ⊢
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum] at h
  have hz : ∑ x : ZMod n, driveColumn x*u 0 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (driveEigenvalue_pos hn).ne'
  simp only [gauge_zero, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]

theorem stencil_pair_gauge {n : ℕ} [NeZero n] (j : ZMod n) (f u : ZMod n → ℝ) :
    realColumnPair ((unweighted j).mulVec f) (gauge j u) =
      realColumnPair ((unweighted j).mulVec f) u := by
  by_cases h : j = 0
  · subst j
    have h := unweighted_move (0 : ZMod n) f (fun _ => u 0)
    rw [unweighted_zero_constant] at h
    have hz : realColumnPair ((unweighted 0).mulVec f) (fun _ => u 0) = 0 := by
      rw [← h]
      simp [realColumnPair]
    unfold realColumnPair at hz ⊢
    simp only [gauge_zero, mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  · rw [gauge_ne j h]

inductive Channel where
  | drive
  | contact
  | mixed
  deriving DecidableEq

/-- The loads and observation columns come from the concrete horizontal
    stencil. The mixed slot tests the contact solution against the drive. -/
def loadColumn {n : ℕ} [NeZero n] (j : ZMod n) : Channel → ZMod n → ℝ
  | .drive => (n : ℝ) • (unweighted j).mulVec driveColumn
  | .contact | .mixed => (unweighted j).mulVec contactColumn

def testColumn {n : ℕ} [NeZero n] (j : ZMod n) : Channel → ZMod n → ℝ
  | .drive => driveColumn
  | .contact => (unweighted j).mulVec contactColumn
  | .mixed => (unweighted j).mulVec driveColumn

def initial {n : ℕ} [NeZero n] (j : ZMod n) : Entries (ZMod n ⊕ Channel) :=
  augmented (modalMatrix 64 j) (loadColumn j) (testColumn j) (fun _ _ => 0)

/-- A pivot plan for the actual modal matrix, with exactly the physical
    interior removed. These conditions concern the exact Schur trace. -/
structure Pivots {n : ℕ} [NeZero n] (j : ZMod n) where
  address : ℕ → ZMod n ⊕ Channel
  depth : ℕ
  valid : ∀ t < depth, address t ∈ live address (pivotDomain (interior j)) t ∧
    exactTrace address (initial j) t (address t) (address t) ≠ 0
  complete : live address (pivotDomain (interior j)) depth = ∅

def Pivots.read {n : ℕ} [NeZero n] {j : ZMod n} (p : Pivots j)
    (test rhs : Channel) : ℝ :=
  exactTrace p.address (initial j) p.depth (.inr test) (.inr rhs)

theorem read_eq {n : ℕ} [NeZero n] {j : ZMod n} (p : Pivots j) (u : ZMod n → ℝ)
    (test rhs : Channel) (solve : (modalMatrix 64 j).mulVec u = loadColumn j rhs) :
    p.read test rhs = realColumnPair (testColumn j test) (gauge j u) := by
  have h := segmented_exact_readout (modalMatrix 64 j) (loadColumn j) (testColumn j)
    (fun _ _ => 0) (interior j) p.address p.depth test rhs (gauge j u)
    (fun i _ => by
      rw [sum_mulVec_on_interior]
      have he := congrFun ((gauge_mulVec 64 j u).trans solve) i
      exact he) p.valid p.complete
  simpa only [Pivots.read, initial, zero_add, sum_mulVec_on_interior, realColumnPair] using h

theorem real_drive_mode_rhs {n : ℕ} [NeZero n] (y : Vertex n → ℝ)
    (solve : latticeContactOperator 64 (complexify y) = Bgrid (complexify drive)) :
    (modalMatrix 64 (0 : ZMod n)).mulVec (fun x => (modalColumn 0 (complexify y) x).re) =
      (n : ℝ) • (unweighted (0 : ZMod n)).mulVec driveColumn := by
  funext x
  have h := congrArg (fun v : ZMod n → ℂ => (v x).re) (drive_mode_rhs 64 y solve)
  change (((modalMatrix 64 (0 : ZMod n)).map Complex.ofReal).mulVec
    (modalColumn 0 (complexify y)) x).re =
      ((n : ℂ)*(((unweighted (0 : ZMod n)).map Complex.ofReal).mulVec
        (fun i => (driveColumn i : ℂ)) x)).re at h
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    re_mulVec, Complex.ofReal_re, Pi.smul_apply, smul_eq_mul] using h

/-- All three physical observables use exactly the public initialized
    records. There is a single family of records for all marks. -/
theorem assemble {n : ℕ} [NeZero n] (hn : 1 < n) (p : ∀ j : ZMod n, Pivots j)
    (y₀ : Vertex n → ℝ) (yc : ZMod n → Vertex n → ℝ)
    (solve₀ : latticeContactOperator 64 (complexify y₀) = Bgrid (complexify drive))
    (solvec : ∀ m, latticeContactOperator 64 (complexify (yc m)) =
      Bgrid (complexify (pointLoad m))) :
    pairing drive y₀ = (p 0).read .drive .drive ∧
    ∀ m,
      (columnInner (complexify (pointLoad m)) (Bgrid (complexify (yc m)))).re =
        (∑ j, (p j).read .contact .contact)/(n : ℝ) ∧
      (columnInner (complexify drive) (Bgrid (complexify (yc m)))).re/√(driveEigenvalue n) =
        (p 0).read .mixed .contact/√(driveEigenvalue n) := by
  have modal (m j : ZMod n) :=
    real_contact_mode_rhs 64 m j (yc m) (solvec m)
  have ht (m : ZMod n) := real_assembled_readouts m y₀ (yc m)
  constructor
  · rw [(ht 0).1, read_eq (p 0) _ .drive .drive (real_drive_mode_rhs y₀ solve₀)]
    exact (drive_pair_gauge hn _).symm
  · intro m
    refine ⟨?_,?_⟩
    · rw [(ht m).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [read_eq (p j) _ .contact .contact (modal m j)]
      exact (stencil_pair_gauge j _ _).symm
    · rw [(ht m).2.2, read_eq (p 0) _ .mixed .contact (modal m 0)]
      rw [testColumn, stencil_pair_gauge]


/-- Physical potential corresponding to a right-hand side in the
    symmetrized lattice solve. -/
def potential {n : ℕ} (y : Vertex n → ℝ) (p : Vertex n) : ℝ :=
  (Bgrid (complexify y) p).re

theorem real_grid_pairing {n : ℕ} [NeZero n] (f : Vertex n → ℝ) (y : Vertex n → ℂ) :
    (columnInner (complexify f) y).re = pairing f (fun p => (y p).re) :=
  re_columnInner f y

theorem mixed_eq_observation {n : ℕ} [NeZero n] (hn : 1 < n) (y : Vertex n → ℝ) :
    (columnInner (complexify drive) (Bgrid (complexify y))).re/√(driveEigenvalue n) =
      √(driveEigenvalue n)*pairing drive y := by
  have hβ := driveEigenvalue_pos hn
  have h₀ := (real_assembled_readouts (0 : ZMod n) y y).1
  have h₁ := (real_assembled_readouts (0 : ZMod n) y y).2.2
  simp only [publicContactMode,mul_zero,AddChar.map_zero_eq_one,one_smul] at h₁
  rw [h₁,drive_column_eigen (by omega),h₀]
  unfold realColumnPair
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  have hs := Real.sq_sqrt hβ.le
  apply (div_eq_iff (Real.sqrt_pos.2 hβ).ne').2
  rw [mul_right_comm,← pow_two,hs]

/-- These physical observables are the unmarked value, contact Green
    value and normalized overlap used in the rank-one formula. -/
theorem physical_components {n : ℕ} [NeZero n] (hn : 1 < n) (p : ∀ j : ZMod n, Pivots j)
    (y₀ : Vertex n → ℝ) (yc : ZMod n → Vertex n → ℝ)
    (solve₀ : latticeContactOperator 64 (complexify y₀) = Bgrid (complexify drive))
    (solvec : ∀ m, latticeContactOperator 64 (complexify (yc m)) =
      Bgrid (complexify (pointLoad m))) :
    pairing drive y₀ = (p 0).read .drive .drive ∧
    ∀ m,
      contactGradient m (potential (yc m)) = (∑ j, (p j).read .contact .contact)/(n : ℝ) ∧
      √(driveEigenvalue n)*pairing drive (yc m) = (p 0).read .mixed .contact/√(driveEigenvalue n) := by
  have h := assemble hn p y₀ yc solve₀ solvec
  refine ⟨h.1,fun m => ?_⟩
  obtain ⟨ha,hf⟩ := h.2 m
  rw [real_grid_pairing,pointLoad_pairing] at ha
  rw [mixed_eq_observation hn] at hf
  exact ⟨ha,hf⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalModalRecord
