module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Positivity

/-!
# One-sided contact certificates and exact force intervals

-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.ContactReactionConicCertificates

public section

/-- For a feasible contact vector, a one-sided bound on every slack and the
solution's complementarity bound the displacement energy. -/
theorem contactEnergy_le {ι : Type*} [Fintype ι]
    (p opt w wOpt : ι → ℝ) (δ a : ℝ) (hp : ∀ i, 0 ≤ p i)
    (ho : ∀ i, 0 ≤ opt i) (hw : ∀ i, -δ ≤ w i)
    (hwOpt : ∀ i, 0 ≤ wOpt i) (hcomp : ∀ i, opt i * wOpt i = 0)
    (ha : ∑ i, p i * w i ≤ a) :
    (∑ i, (p i - opt i) * (w i - wOpt i)) ≤ a + δ * (∑ i, opt i) := by
  classical
  have hterm (i : ι) :
      (p i - opt i) * (w i - wOpt i) ≤ p i * w i + δ * opt i := by
    have h1 := mul_nonneg (hp i) (hwOpt i)
    have h2 := mul_le_mul_of_nonneg_left (hw i) (ho i)
    nlinarith [hcomp i]
  calc
    _ ≤ ∑ i, (p i * w i + δ * opt i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith

/-- The two roots give the exact mass interval implied by the scalar contact
energy inequality. -/
theorem reaction_interval (r r₀ cap δ a : ℝ)
    (hcap : 0 ≤ cap) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hr₀ : 0 ≤ r₀) :
    (r - r₀) ^ 2 ≤ cap * (a + δ * r) ↔
      |r - (r₀ + cap * δ / 2)| ≤ Real.sqrt (cap * a + cap * δ * r₀ + (cap * δ / 2) ^ 2) := by
  have hdisc : 0 ≤ cap * a + cap * δ * r₀ + (cap * δ / 2) ^ 2 := by
    positivity
  have hsq := Real.sq_sqrt hdisc
  have hs := Real.sqrt_nonneg (cap * a + cap * δ * r₀ + (cap * δ / 2) ^ 2)
  constructor
  · intro h
    apply abs_le_of_sq_le_sq _ hs
    nlinarith
  · intro h
    have hbound := (sq_le_sq₀ (abs_nonneg _) hs).mpr h
    rw [sq_abs] at hbound
    nlinarith

/-- Uniform slack bounds on the pressure support certify the primal energy
using only the total force and the aggregated stiffness energy. -/
theorem contactObjective_from_support_slack {ι : Type*} [Fintype ι]
    (p w : ι → ℝ) (δ u stiffness : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw₀ : ∀ i, -δ ≤ w i) (hw₁ : ∀ i, 0 < p i → w i ≤ u) :
    -δ * (∑ i, p i) - stiffness / 2 ≤ (∑ i, p i * w i) - stiffness / 2 ∧
    (∑ i, p i * w i) - stiffness / 2 ≤ u * (∑ i, p i) - stiffness / 2 := by
  classical
  have hlow : (∑ i, -δ * p i) ≤ ∑ i, p i * w i := by
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm (p i)]
    exact mul_le_mul_of_nonneg_right (hw₀ i) (hp i)
  have hhigh : (∑ i, p i * w i) ≤ ∑ i, u * p i := by
    apply Finset.sum_le_sum
    intro i _
    rcases (hp i).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · rw [mul_comm (p i)]
      exact mul_le_mul_of_nonneg_right (hw₁ i hpos) (hp i)
  rw [← Finset.mul_sum] at hlow hhigh
  constructor <;> linarith

@[expose] section

/-- The exact slack of one row of the finite contact problem. -/
def matrixSlack {n : ℕ} (S : Fin n → Fin n → ℝ) (g p : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  g i + ∑ j, S i j * p j

/-- The row dot product as an executable list traversal of the public coefficients. -/
def rowDot {n : ℕ} (row p : Fin n → ℚ) : ℚ :=
  ((List.finRange n).map fun j ↦ row j * p j).sum

/-- The executable dot product agrees with the finite matrix expression. -/
theorem rowDot_eq_sum {n : ℕ} (row p : Fin n → ℚ) :
    rowDot row p = ∑ j, row j * p j := by
  rw [rowDot, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

/-- One addressed gap word is used for both rational bounds on the row slack.
The two coefficient tables are public outward enclosures of the true matrix. -/
def rowAccepted {n : ℕ} (lo hi : Fin n → Fin n → ℚ) (p : Fin n → ℚ)
    (δ u : ℚ) (i : Fin n) (gap : ℚ) : Bool :=
  decide (-δ ≤ gap + rowDot (lo i) p) &&
    (decide (p i ≤ 0) || decide (gap + rowDot (hi i) p ≤ u))

/-- The exhaustive verifier evaluates one row instruction per address. -/
def verificationTrace {n : ℕ} (lo hi : Fin n → Fin n → ℚ)
    (p g : Fin n → ℚ) (δ u : ℚ) : List (Fin n × Bool) :=
  (List.finRange n).map fun i ↦ (i, rowAccepted lo hi p δ u i (g i))

/-- Accept exactly when every evaluated row passed both applicable checks. -/
def verifyContact {n : ℕ} (lo hi : Fin n → Fin n → ℚ)
    (p g : Fin n → ℚ) (δ u : ℚ) : Bool :=
  (verificationTrace lo hi p g δ u).all Prod.snd

/-- The gap-word read addresses are derived from the execution and visit
every row exactly once, independently of the input words. -/
theorem verificationTrace_addresses {n : ℕ} (lo hi : Fin n → Fin n → ℚ)
    (p g : Fin n → ℚ) (δ u : ℚ) :
    (verificationTrace lo hi p g δ u).map Prod.fst = List.finRange n ∧
      (verificationTrace lo hi p g δ u).length = n := by
  simp [verificationTrace, Function.comp_def]

/-- Any forbidden row rejects the submitted certificate on the real input words. -/
theorem verifyContact_rejects_row {n : ℕ} (lo hi : Fin n → Fin n → ℚ)
    (p g : Fin n → ℚ) (δ u : ℚ) (i : Fin n)
    (hbad : rowAccepted lo hi p δ u i (g i) = false) :
    verifyContact lo hi p g δ u = false := by
  cases h : verifyContact lo hi p g δ u with
  | false => rfl
  | true =>
      have hrow := (List.all_eq_true.mp h) (i, rowAccepted lo hi p δ u i (g i)) (by
        apply List.mem_map.mpr
        exact ⟨i, by simp, rfl⟩)
      simp [hbad] at hrow

/-- Accepted row instructions bound the true slack for every matrix enclosed
by the public coefficient tables. -/
theorem verifyContact_true_slacks {n : ℕ} (S : Fin n → Fin n → ℝ)
    (lo hi : Fin n → Fin n → ℚ) (p g : Fin n → ℚ) (δ u : ℚ)
    (hp : ∀ i, 0 ≤ p i)
    (hlo : ∀ i j, (lo i j : ℝ) ≤ S i j)
    (hhi : ∀ i j, S i j ≤ (hi i j : ℝ))
    (hverify : verifyContact lo hi p g δ u = true) :
    ∀ i, -(δ : ℝ) ≤ matrixSlack S (fun j ↦ (g j : ℝ)) (fun j ↦ (p j : ℝ)) i ∧
      (0 < p i → matrixSlack S (fun j ↦ (g j : ℝ)) (fun j ↦ (p j : ℝ)) i ≤ (u : ℝ)) := by
  intro i
  have hrow := (List.all_eq_true.mp hverify) (i, rowAccepted lo hi p δ u i (g i)) (by
    apply List.mem_map.mpr
    exact ⟨i, by simp, rfl⟩)
  change rowAccepted lo hi p δ u i (g i) = true at hrow
  simp only [rowAccepted, rowDot_eq_sum, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrow
  have hpR (j : Fin n) : 0 ≤ (p j : ℝ) := by exact_mod_cast hp j
  have hcastlo : -(δ : ℝ) ≤ (g i : ℝ) + ∑ j, (lo i j : ℝ) * (p j : ℝ) := by
    exact_mod_cast hrow.1
  constructor
  · exact hcastlo.trans (add_le_add_right
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlo i j) (hpR j)) _)
  · intro hpos
    have hraw := hrow.2.resolve_left (not_le.mpr hpos)
    have hcastHi : (g i : ℝ) + ∑ j, (hi i j : ℝ) * (p j : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast hraw
    exact (add_le_add_right
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hhi i j) (hpR j)) _).trans hcastHi

/-- A lower spectral bound supplies a finite capacity bound for the total force
functional, uniformly over all signed displacements. -/
theorem forceSq_le_matrixEnergy {n : ℕ} (S : Fin n → Fin n → ℝ)
    (μ : ℝ) (hμ : 0 < μ)
    (hcoercive : ∀ z : Fin n → ℝ, μ * (∑ i, (z i)^2) ≤
      ∑ i, z i * (∑ j, S i j * z j))
    (z : Fin n → ℝ) :
    (∑ i, z i)^2 ≤ ((n : ℝ) / μ) * (∑ i, z i * (∑ j, S i j * z j)) := by
  have hcs : (∑ i, z i)^2 ≤ (n : ℝ) * (∑ i, (z i)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) z
  have hscale := mul_le_mul_of_nonneg_left (hcoercive z)
    (div_nonneg (Nat.cast_nonneg n) hμ.le)
  have hcancel : (n : ℝ) / μ * μ = (n : ℝ) := div_mul_cancel₀ _ hμ.ne'
  rw [← mul_assoc, hcancel] at hscale
  exact hcs.trans hscale

end

/-- A force enclosure for any KKT solution follows from the executed row
checks and the uniform lower spectral bound of the enclosed matrix. -/
theorem verified_force_interval {n : ℕ} (S : Fin n → Fin n → ℝ)
    (lo hi : Fin n → Fin n → ℚ) (p g : Fin n → ℚ) (opt : Fin n → ℝ)
    (δ u : ℚ) (μ : ℝ) (hp : ∀ i, 0 ≤ p i) (hopt : ∀ i, 0 ≤ opt i)
    (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hμ : 0 < μ)
    (hlo : ∀ i j, (lo i j : ℝ) ≤ S i j)
    (hhi : ∀ i j, S i j ≤ (hi i j : ℝ))
    (hcoercive : ∀ z : Fin n → ℝ, μ * (∑ i, (z i)^2) ≤
      ∑ i, z i * (∑ j, S i j * z j))
    (hgap : ∀ i, 0 ≤ matrixSlack S (fun j ↦ (g j : ℝ)) opt i)
    (hcomp : ∀ i, opt i * matrixSlack S (fun j ↦ (g j : ℝ)) opt i = 0)
    (hverify : verifyContact lo hi p g δ u = true) :
    let cap := (n : ℝ) / μ
    let r₀ := ∑ i, (p i : ℝ)
    |(∑ i, opt i) - (r₀ + cap * (δ : ℝ) / 2)| ≤
      Real.sqrt (cap * ((u : ℝ) * r₀) + cap * (δ : ℝ) * r₀ +
        (cap * (δ : ℝ) / 2) ^ 2) := by
  classical
  let pR : Fin n → ℝ := fun i ↦ (p i : ℝ)
  let w := matrixSlack S (fun j ↦ (g j : ℝ)) pR
  let wOpt := matrixSlack S (fun j ↦ (g j : ℝ)) opt
  let cap := (n : ℝ) / μ
  let r₀ := ∑ i, pR i
  let r := ∑ i, opt i
  have hpR (i : Fin n) : 0 ≤ pR i := by
    dsimp [pR]
    exact_mod_cast hp i
  have hδR : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  have huR : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have hr₀ : 0 ≤ r₀ := Finset.sum_nonneg fun i _ ↦ hpR i
  have hcap : 0 ≤ cap := div_nonneg (Nat.cast_nonneg n) hμ.le
  have hrows := verifyContact_true_slacks S lo hi p g δ u hp hlo hhi hverify
  have hslack := contactObjective_from_support_slack pR w δ u 0 hpR
    (fun i ↦ (hrows i).1) (fun i hi ↦ (hrows i).2 (by
      dsimp [pR] at hi
      exact_mod_cast hi))
  have hprod : (∑ i, pR i * w i) ≤ (u : ℝ) * r₀ := by simpa [r₀] using hslack.2
  have hbound := contactEnergy_le pR opt w wOpt δ ((u : ℝ) * r₀) hpR hopt
    (fun i ↦ (hrows i).1) hgap hcomp hprod
  have hdiff (i : Fin n) : w i - wOpt i = ∑ j, S i j * (pR j - opt j) := by
    simp [w, wOpt, matrixSlack, mul_sub, Finset.sum_sub_distrib]
  simp only [hdiff] at hbound
  have hforce := forceSq_le_matrixEnergy S μ hμ hcoercive (fun i ↦ pR i - opt i)
  rw [Finset.sum_sub_distrib] at hforce
  have hsq : (r - r₀)^2 ≤ cap * ((u : ℝ) * r₀ + (δ : ℝ) * r) := by
    have hle := hforce.trans (mul_le_mul_of_nonneg_left hbound hcap)
    calc
      (r - r₀)^2 = (r₀ - r)^2 := by ring
      _ ≤ _ := hle
  exact (reaction_interval r r₀ cap δ ((u : ℝ) * r₀) hcap hδR
    (mul_nonneg huR hr₀) hr₀).mp hsq

/-- The symmetric contact energy pairing of two force vectors. -/
@[expose] def matrixPairing {n : ℕ} (S : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i, x i * (∑ j, S i j * y j)

/-- The discrete quadratic contact objective whose gradient is the row slack. -/
@[expose] noncomputable def matrixObjective {n : ℕ} (S : Fin n → Fin n → ℝ) (g p : Fin n → ℝ) : ℝ :=
  matrixPairing S p p / 2 + ∑ i, p i * g i

/-- Entrywise reciprocity implies reciprocity of the full energy pairing. -/
theorem matrixPairing_comm {n : ℕ} (S : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, S i j = S j i) (x y : Fin n → ℝ) :
    matrixPairing S x y = matrixPairing S y x := by
  simp only [matrixPairing, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hsym i j]
  ring

/-- The exact quadratic expansion about any trial force, with the actual
matrix slack as its linear term. -/
theorem matrixObjective_expansion {n : ℕ} (S : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, S i j = S j i) (g x y : Fin n → ℝ) :
    matrixObjective S g y = matrixObjective S g x +
      (∑ i, (y i - x i) * matrixSlack S g x i) +
      matrixPairing S (fun i ↦ y i - x i) (fun i ↦ y i - x i) / 2 := by
  have henergy :
      matrixPairing S (fun i ↦ y i - x i) (fun i ↦ y i - x i) =
        matrixPairing S y y - matrixPairing S y x -
        (matrixPairing S x y - matrixPairing S x x) := by
    simp only [matrixPairing, mul_sub, Finset.sum_sub_distrib, sub_mul]
    ring
  have hslack : (∑ i, (y i - x i) * matrixSlack S g x i) =
      (∑ i, y i * g i) - (∑ i, x i * g i) +
        matrixPairing S y x - matrixPairing S x x := by
    simp only [matrixSlack, matrixPairing, sub_mul, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  rw [henergy, hslack, matrixPairing_comm S hsym x y]
  unfold matrixObjective
  ring

/-- The accepted checks bound the optimal objective of the same problem.
The upper endpoint uses the trial objective and the lower endpoint subtracts
the verified defect and the one-sided slack cost at the optimal force. -/
theorem verified_objective_bounds {n : ℕ} (S : Fin n → Fin n → ℝ)
    (lo hi : Fin n → Fin n → ℚ) (p g : Fin n → ℚ) (opt : Fin n → ℝ)
    (δ u : ℚ) (hp : ∀ i, 0 ≤ p i) (hopt : ∀ i, 0 ≤ opt i)
    (hsym : ∀ i j, S i j = S j i) (hpsd : ∀ z, 0 ≤ matrixPairing S z z)
    (hlo : ∀ i j, (lo i j : ℝ) ≤ S i j) (hhi : ∀ i j, S i j ≤ (hi i j : ℝ))
    (hgap : ∀ i, 0 ≤ matrixSlack S (fun j ↦ (g j : ℝ)) opt i)
    (hcomp : ∀ i, opt i * matrixSlack S (fun j ↦ (g j : ℝ)) opt i = 0)
    (hverify : verifyContact lo hi p g δ u = true) :
    let pR : Fin n → ℝ := fun i ↦ (p i : ℝ)
    let gR : Fin n → ℝ := fun i ↦ (g i : ℝ)
    matrixObjective S gR pR - (u : ℝ) * (∑ i, pR i) - (δ : ℝ) * (∑ i, opt i) ≤
        matrixObjective S gR opt ∧ matrixObjective S gR opt ≤ matrixObjective S gR pR := by
  dsimp only
  let pR : Fin n → ℝ := fun i ↦ (p i : ℝ)
  let gR : Fin n → ℝ := fun i ↦ (g i : ℝ)
  let w := matrixSlack S gR pR
  let wOpt := matrixSlack S gR opt
  change matrixObjective S gR pR - (u : ℝ) * (∑ i, pR i) -
      (δ : ℝ) * (∑ i, opt i) ≤ matrixObjective S gR opt ∧
    matrixObjective S gR opt ≤ matrixObjective S gR pR
  have hpR (i : Fin n) : 0 ≤ pR i := by
    dsimp [pR]
    exact_mod_cast hp i
  have hrows := verifyContact_true_slacks S lo hi p g δ u hp hlo hhi hverify
  have hprod : (∑ i, pR i * w i) ≤ (u : ℝ) * ∑ i, pR i := by
    have h := contactObjective_from_support_slack pR w δ u 0 hpR
      (fun i ↦ (hrows i).1) (fun i hi ↦ (hrows i).2 (by
        dsimp [pR] at hi
        exact_mod_cast hi))
    simpa using h.2
  have hlow : -(δ : ℝ) * (∑ i, opt i) ≤ ∑ i, opt i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [mul_comm (opt i)]
      exact mul_le_mul_of_nonneg_right (hrows i).1 (hopt i)
  have hstat : ∑ i, (pR i - opt i) * wOpt i = ∑ i, pR i * wOpt i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_mul, show opt i * wOpt i = 0 from hcomp i, sub_zero]
  constructor
  · have h := matrixObjective_expansion S hsym gR pR opt
    change matrixObjective S gR opt = matrixObjective S gR pR +
      (∑ i, (opt i - pR i) * w i) + _ at h
    simp only [sub_mul, Finset.sum_sub_distrib] at h
    linarith [hpsd (fun i ↦ opt i - pR i)]
  · have h := matrixObjective_expansion S hsym gR opt pR
    change matrixObjective S gR pR = matrixObjective S gR opt +
      (∑ i, (pR i - opt i) * wOpt i) + _ at h
    rw [hstat] at h
    have hh : 0 ≤ ∑ i, pR i * wOpt i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpR i) (hgap i)
    linarith [hpsd (fun i ↦ pR i - opt i)]

end

end QuantumScientificComputing.ContactReactionConicCertificates
