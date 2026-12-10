module

public import Init.Grind
import Lean.Elab.Tactic.Grind

/-! Algebraic cores for multibridge monotonicity and the two-sided wet-net certificate. -/

set_option autoImplicit false
set_option warningAsError true

open Std Lean.Grind

@[expose] public section

namespace QuantumScientificComputing.WetDryQuantumInverseScale.Round3

universe u v
variable {R : Type u} [CommRing R]

/-- The quadratic form slack is the energy of the difference from the solution. -/
theorem response_slack {V : Type v} [Sub V] (E : V → V → R)
    (b : V → R) (u x : V)
    (hLeft : ∀ p q r, E (p - q) r = E p r - E q r)
    (hRight : ∀ p q r, E p (q - r) = E p q - E p r)
    (hSymm : ∀ p q, E p q = E q p) (hu : ∀ p, E u p = b p) :
    b u - (2 * b x - E x x) = E (u - x) (u - x) := by
  rw [hLeft, hRight u, hRight x, hu u, hu x, hSymm x u, hu x]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Adding any positive form decreases the collocated response, regardless of bridge count. -/
theorem response_antitone {V : Type v} [Sub V] (E F : V → V → R)
    (b : V → R) (u v : V)
    (hLeft : ∀ p q r, E (p - q) r = E p r - E q r)
    (hRight : ∀ p q r, E p (q - r) = E p q - E p r)
    (hSymm : ∀ p q, E p q = E q p) (hPos : ∀ p, 0 ≤ E p p)
    (hOrder : ∀ p, E p p ≤ F p p)
    (hu : ∀ p, E u p = b p) (hv : ∀ p, F v p = b p) :
    b v ≤ b u := by
  have h := response_slack E b u v hLeft hRight hSymm hu
  have hp := hPos (u - v)
  have ho := hOrder v
  have hF := hv v
  grind

/-- A common partition limit and single-bridge upper bound give the readout window for every
nonempty bridge set. -/
theorem multibridge_window {lower single response budget : R}
    (hlo : lower ≤ response) (hhi : response ≤ single)
    (hsingle : single - lower ≤ budget) :
    0 ≤ response - lower ∧ response - lower ≤ budget := by
  grind

/-- A positive energy update and a common partition limit place the updated response in the
single-bridge window. -/
theorem response_window_of_positive_update {V : Type v} [Sub V] (E F : V → V → R)
    (b : V → R) (u v : V) (lower budget : R)
    (hLeft : ∀ p q r, E (p - q) r = E p r - E q r)
    (hRight : ∀ p q r, E p (q - r) = E p q - E p r)
    (hSymm : ∀ p q, E p q = E q p) (hPos : ∀ p, 0 ≤ E p p)
    (hOrder : ∀ p, E p p ≤ F p p)
    (hu : ∀ p, E u p = b p) (hv : ∀ p, F v p = b p)
    (hLower : lower ≤ b v) (hSingle : b u - lower ≤ budget) :
    0 ≤ b v - lower ∧ b v - lower ≤ budget :=
  multibridge_window hLower
    (response_antitone E F b u v hLeft hRight hSymm hPos hOrder hu hv) hSingle

/-- Right multiplication by a positive element reflects weak inequalities. -/
private theorem cancel_right_pos {a b c : R} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b < a := by grind
    have hcontra := OrderedRing.mul_lt_mul_of_pos_right hlt hc
    grind

/-- The loss multiplier is in the unit interval if it solves its scalar resolvent equation. -/
theorem loss_weight_bounds {x q : R} (hx : 0 ≤ x) (h : q * (1 + x) = x) :
    0 ≤ q ∧ q ≤ 1 := by
  have hd : 0 < 1 + x := by
    have := OrderedRing.zero_lt_one (R := R)
    grind
  constructor
  · apply cancel_right_pos (c := 1 + x) _ hd
    simpa [Semiring.zero_mul, h] using hx
  · apply cancel_right_pos (c := 1 + x) _ hd
    rw [h, Semiring.one_mul]
    have := OrderedRing.zero_lt_one (R := R)
    grind

/-- A finite sum represented by a list, including repeated values or modes. -/
def sum {α : Type v} (f : α → R) : List α → R
  | [] => 0
  | i :: is => f i + sum f is

/-- Pointwise comparison extends to finite sums. -/
private theorem sum_le {α : Type v} (indices : List α) (f g : α → R)
    (h : ∀ i, i ∈ indices → f i ≤ g i) :
    sum f indices ≤ sum g indices := by
  induction indices with
  | nil => simp [sum]
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    simp only [sum]
    grind

/-- A sum of squares is nonnegative. -/
private theorem sum_sq_nonneg {α : Type v} (indices : List α) (f : α → R) :
    0 ≤ sum (fun i => (f i)^2) indices := by
  induction indices with
  | nil => simp [sum]
  | cons i is ih =>
    have h := OrderedRing.sq_nonneg (a := f i)
    simp only [sum]
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
/-- Expanding a square inside a finite sum gives its quadratic form in the two test scalars. -/
private theorem sum_square_linear {α : Type v} (indices : List α) (f g : α → R) (x y : R) :
    sum (fun i => (x * f i - y * g i)^2) indices =
      x^2 * sum (fun i => (f i)^2) indices + y^2 * sum (fun i => (g i)^2) indices -
        2 * x * y * sum (fun i => f i * g i) indices := by
  induction indices with
  | nil => simp [sum, Semiring.mul_zero, AddCommMonoid.add_zero, AddCommGroup.sub_self]
  | cons i is ih =>
    simp only [sum, ih]
    grind

/-- Squared Cauchy–Schwarz, derived from nonnegativity of sums of squares. -/
theorem cauchy_sq {α : Type v} (indices : List α) (f g : α → R) :
    (sum (fun i => f i * g i) indices)^2 ≤
      sum (fun i => (f i)^2) indices * sum (fun i => (g i)^2) indices := by
  let A := sum (fun i => (f i)^2) indices
  let B := sum (fun i => (g i)^2) indices
  let C := sum (fun i => f i * g i) indices
  change C^2 ≤ A * B
  have ha : 0 ≤ A := sum_sq_nonneg indices f
  have hb : 0 ≤ B := sum_sq_nonneg indices g
  have hp (x y : R) : 0 ≤ x^2 * A + y^2 * B - 2 * x * y * C := by
    rw [← sum_square_linear indices f g x y]
    exact sum_sq_nonneg indices _
  by_cases hA : 0 < A
  · have hq : C^2 * A + A^2 * B - 2 * C * A * C =
        (A * B - C^2) * A := by grind
    have hz := hp C A
    rw [hq] at hz
    have hmul : (0 : R) * A ≤ (A * B - C^2) * A := by
      simpa [Semiring.zero_mul] using hz
    have hbase := cancel_right_pos hmul hA
    grind
  · by_cases hB : 0 < B
    · have hq : B^2 * A + C^2 * B - 2 * B * C * C =
          (A * B - C^2) * B := by grind
      have hz := hp B C
      rw [hq] at hz
      have hmul : (0 : R) * B ≤ (A * B - C^2) * B := by
        simpa [Semiring.zero_mul] using hz
      have hbase := cancel_right_pos hmul hB
      grind
    · have ha0 : A = 0 := by grind
      have hb0 : B = 0 := by grind
      have hc1 := hp 1 1
      have hc2 := hp 1 (-1)
      rw [ha0, hb0] at hc1 hc2 ⊢
      have hc : C = 0 := by grind
      rw [hc]
      grind

/-- The squared two-sided response loss is bounded by the product of the positive-mode energies. -/
theorem projected_loss_sq {α : Type v} (indices : List α) (w a b : α → R)
    (hw : ∀ i, i ∈ indices → 0 ≤ w i ∧ w i ≤ 1) :
    (sum (fun i => (w i * a i) * b i) indices)^2 ≤
      sum (fun i => (a i)^2) indices * sum (fun i => (b i)^2) indices := by
  have hNorm : sum (fun i => (w i * a i)^2) indices ≤
      sum (fun i => (a i)^2) indices := by
    apply sum_le
    intro i hi
    obtain ⟨h0, h1⟩ := hw i hi
    have hμ := OrderedRing.mul_le_mul_of_nonneg_right h1 h0
    have hμsq : (w i)^2 ≤ 1 := by grind
    have h := OrderedRing.mul_le_mul_of_nonneg_right hμsq (OrderedRing.sq_nonneg (a := a i))
    have heq : (w i * a i)^2 = (w i)^2 * (a i)^2 := by grind
    rw [heq]
    simpa only [Semiring.one_mul] using h
  have hC := cauchy_sq indices (fun i => w i * a i) b
  exact IsPreorder.le_trans _ _ _ hC
    (OrderedRing.mul_le_mul_of_nonneg_right hNorm (sum_sq_nonneg indices b))

/-- Nonnegative resolvent modes satisfy the two-sided loss bound for any nonnegative step size. -/
theorem resolvent_loss_sq {α : Type v} (indices : List α) (τ : R)
    (hτ : 0 ≤ τ) (eigenvalue w a b : α → R)
    (hEigenvalue : ∀ i, i ∈ indices → 0 ≤ eigenvalue i)
    (hEquation : ∀ i, i ∈ indices → w i * (1 + τ * eigenvalue i) = τ * eigenvalue i) :
    (sum (fun i => (w i * a i) * b i) indices)^2 ≤
      sum (fun i => (a i)^2) indices * sum (fun i => (b i)^2) indices := by
  apply projected_loss_sq
  intro i hi
  exact loss_weight_bounds (OrderedRing.mul_nonneg hτ (hEigenvalue i hi)) (hEquation i hi)

/-- Bounds on individual Fourier weights give a simultaneous quadratic-form bound because
each frequency contributes a nonnegative square at every test vector. -/
theorem grouped_quadratic_order {α : Type v} (indices : List α) (l w u eval : α → R)
    (hl : ∀ i, i ∈ indices → l i ≤ w i) (hu : ∀ i, i ∈ indices → w i ≤ u i) :
    sum (fun i => l i * (eval i)^2) indices ≤ sum (fun i => w i * (eval i)^2) indices ∧
      sum (fun i => w i * (eval i)^2) indices ≤ sum (fun i => u i * (eval i)^2) indices := by
  exact ⟨sum_le indices _ _ (fun i hi =>
       OrderedRing.mul_le_mul_of_nonneg_right (hl i hi) OrderedRing.sq_nonneg),
    sum_le indices _ _ (fun i hi =>
       OrderedRing.mul_le_mul_of_nonneg_right (hu i hi) OrderedRing.sq_nonneg)⟩

end QuantumScientificComputing.WetDryQuantumInverseScale.Round3
