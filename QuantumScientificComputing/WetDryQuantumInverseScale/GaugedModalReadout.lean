module

public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity

/-!

The gauge row introduced by the executable zero-mode initializer
passes through complete elimination without perturbing any tested
physical solve. The result is independent of the exact pivot order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GaugedModalReadout

open scoped BigOperators
open SegmentInitialization
open PhysicalModalRecord (gauge gauge_zero gauge_ne gauge_mulVec Pivots)
open PhysicalModalLoads (realColumnPair)
open SchurTrace (Entries live exactTrace)

noncomputable section

/-- Compatibility of a physical column with the public gauge slot. -/
def pin {n : ℕ} (j : ZMod n) (u : ZMod n → ℝ) (x : ZMod n) : ℝ :=
  if j=0 ∧ x=0 then 0 else u x

/-- The generated matrix solves the original modal system away from the
    gauge row, and solves the unit gauge equation at that row. -/
theorem gauge_solution {n : ℕ} [NeZero n] (j : ZMod n) (u f : ZMod n → ℝ)
    (h : (modalMatrix 64 j).mulVec u=f) :
    Matrix.mulVec (ModalCoercivity.matrix j) (gauge j u) = pin j f := by
  by_cases hj : j=0
  · subst j
    have hz : gauge (0 : ZMod n) u 0 = 0 := by rw [gauge_zero,sub_self]
    funext x
    by_cases hx : x=0
    · subst x
      unfold Matrix.mulVec dotProduct ModalCoercivity.matrix pin
      change (∑ y : ZMod n, (if (0 : ZMod n)=0 ∧ ((0 : ZMod n)=0 ∨ y=0) then
        (if (0 : ZMod n)=y then (1 : ℝ) else 0) else modalMatrix 64 0 0 y) *
          gauge 0 u y) = _
      simp [hz]
    · have hrow (y : ZMod n) :
        ModalCoercivity.matrix 0 x y*gauge 0 u y = modalMatrix 64 0 x y*gauge 0 u y := by
        by_cases hy : y=0
        · subst y
          rw [hz,mul_zero,mul_zero]
        · unfold ModalCoercivity.matrix
          rw [ite_eq_right (by simp [hx,hy])]
      have hh := congrFun ((gauge_mulVec 64 0 u).trans h) x
      change (∑ y : ZMod n, ModalCoercivity.matrix 0 x y*gauge 0 u y) = pin 0 f x
      simp only [hrow,pin,hx,and_false,ite_false]
      exact hh
  · have hm : (ModalCoercivity.matrix j : Matrix (ZMod n) (ZMod n) ℝ) = modalMatrix 64 j := by
      funext x y
      simp [ModalCoercivity.matrix,hj]
    rw [hm,gauge_ne j hj,h]
    funext x
    simp [pin,hj]

/-- Pinning the observation at the gauge slot leaves its value on the
    corresponding physical solution unchanged. -/
theorem pin_test {n : ℕ} [NeZero n] (j : ZMod n) (w u : ZMod n → ℝ) :
    realColumnPair (pin j w) (gauge j u) = realColumnPair w (gauge j u) := by
  unfold realColumnPair
  apply Finset.sum_congr rfl
  intro x _
  unfold pin
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [gauge_zero,sub_self,mul_zero,mul_zero]
  · rfl

/-- Any fully eliminated generated modal record reads the same tested
    solution as the original physical pivot plan. The order and the
    number of gauge slots may differ. -/
theorem read_matches {n : ℕ} [NeZero n] {R : Type*} [DecidableEq R]
    (j : ZMod n) (physical : Pivots j) (u : ZMod n → ℝ)
    (load obs : R → ZMod n → ℝ) (test rhs : R)
    (t₀ r₀ : PhysicalModalRecord.Channel)
    (hsolve : (modalMatrix 64 j).mulVec u=PhysicalModalRecord.loadColumn j r₀)
    (hload : load rhs=pin j (PhysicalModalRecord.loadColumn j r₀))
    (hobs : obs test=pin j (PhysicalModalRecord.testColumn j t₀))
    (p : ℕ → ZMod n ⊕ R) (depth : ℕ)
    (hp : ∀ t < depth, p t ∈ live p (pivotDomain Finset.univ) t ∧
      exactTrace p (augmented (ModalCoercivity.matrix j) load obs 0) t (p t) (p t) ≠ 0)
    (complete : live p (pivotDomain (R := R) Finset.univ) depth = ∅) :
    exactTrace p (augmented (ModalCoercivity.matrix j) load obs 0) depth (.inr test) (.inr rhs) =
      physical.read t₀ r₀ := by
  have h := gauge_solution j u _ hsolve
  rw [← hload] at h
  have he := segmented_exact_readout (ModalCoercivity.matrix j) load obs 0 Finset.univ p depth
    test rhs (gauge j u) (fun t _ => congrFun h t) hp complete
  rw [he,PhysicalModalRecord.read_eq physical u t₀ r₀ hsolve]
  change 0+realColumnPair (obs test) (gauge j u) =
    realColumnPair (PhysicalModalRecord.testColumn j t₀) (gauge j u)
  rw [zero_add,hobs,pin_test]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GaugedModalReadout
