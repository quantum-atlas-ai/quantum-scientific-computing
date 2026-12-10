module

public import QuantumScientificComputing.ContactReactionConicCertificates.Round3
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short dense witnesses on a template and a worst-case size obstruction

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumScientificComputing.ContactReactionConicCertificates

/-- One measured gap and one public positive cell response recover the
pressure amplitude of a full-area template. The read address is traced. -/
def generateUniformPressure {n : ℕ} (response : ℚ) (sentinel : Fin n)
    (g : Fin n → ℚ) : ℚ × List (Fin n) :=
  (max 0 (-g sentinel / response), [sentinel])

/-- The dense template generator spends one actual gap-word read. -/
theorem generateUniformPressure_reads {n : ℕ} (response : ℚ) (sentinel : Fin n)
    (g : Fin n → ℚ) : (generateUniformPressure response sentinel g).2 = [sentinel] := rfl

/-- Each possible hidden nonnegative pressure is recovered to the
sentinel's residual divided by the public response. -/
theorem generateUniformPressure_error {n : ℕ} (response : ℚ) (hr : 0 < response)
    (sentinel : Fin n) (g : Fin n → ℚ) (p η : ℚ) (hp : 0 ≤ p)
    (hg : |g sentinel + p*response| ≤ η) :
    |(generateUniformPressure response sentinel g).1 - p| ≤ η/response := by
  have h : |-g sentinel / response - p| ≤ η/response := by
    rw [show -g sentinel / response - p = -(g sentinel + p*response)/response by
      field_simp [hr.ne']; ring, abs_div, abs_neg, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hg hr.le
  unfold generateUniformPressure
  dsimp only
  by_cases hh : 0 ≤ -g sentinel / response
  · rwa [max_eq_right hh]
  · rw [max_eq_left (le_of_not_ge hh), zero_sub, abs_neg, abs_of_nonneg hp]
    linarith [(abs_le.mp h).1, le_of_not_ge hh]

/-- Energy coercivity turns tiny full residuals at an interior trial into
a signed, coordinatewise displacement bound at the true KKT vector. -/
theorem dense_kkt_stability {n : ℕ} (S : Fin n → Fin n → ℝ) (g trial opt : Fin n → ℝ)
    (μ η : ℝ) (hμ : 0 < μ)
    (hCoerce : ∀ z : Fin n → ℝ, μ*(∑ i, (z i)^2) ≤ matrixPairing S z z)
    (ht : ∀ i, 0 ≤ trial i)
    (hopt : ∀ i, 0 ≤ matrixSlack S g opt i)
    (hc : ∀ i, opt i * matrixSlack S g opt i = 0)
    (he : ∀ i, |matrixSlack S g trial i| ≤ η) :
    ∀ i, μ^2*(trial i - opt i)^2 ≤ (n:ℝ)*η^2 := by
  classical
  let d := fun i ↦ trial i - opt i
  have hpair (i : Fin n) : (∑ j, S i j * d j) =
      matrixSlack S g trial i - matrixSlack S g opt i := by
    simp [d, matrixSlack, mul_sub, Finset.sum_sub_distrib]
  have hy (i : Fin n) : d i * matrixSlack S g trial i ≤ |d i| *η := by
    calc
      _ ≤ |d i * matrixSlack S g trial i| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  have hlocal (i : Fin n) :
      d i * (∑ j, S i j*d j) ≤ μ*(d i)^2/2 + η^2/(2*μ) := by
    rw [hpair]
    have hc' : 0 ≤ d i * matrixSlack S g opt i := by
      dsimp [d]
      rw [sub_mul, hc i, sub_zero]
      exact mul_nonneg (ht i) (hopt i)
    have hYoung : |d i| *η ≤ μ*(d i)^2/2 + η^2/(2*μ) := by
      apply (mul_le_mul_iff_left₀ (show 0 < 2*μ by positivity)).mp
      field_simp [hμ.ne']
      nlinarith only [sq_nonneg (μ* |d i| - η), sq_abs (d i)]
    nlinarith only [hy i, hc', hYoung]
  have hh : matrixPairing S d d ≤ μ*(∑ i, (d i)^2)/2 + (n:ℝ)*(η^2/(2*μ)) := by
    unfold matrixPairing
    calc
      _ ≤ ∑ i, (μ*(d i)^2/2 + η^2/(2*μ)) := Finset.sum_le_sum fun i _ ↦ hlocal i
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        simp [nsmul_eq_mul]
  have henergy : μ*(∑ i, (d i)^2) ≤ (n:ℝ)*(η^2/μ) := by
    have heq : η^2/(2*μ) = (η^2/μ)/2 := by field_simp [hμ.ne']
    rw [heq] at hh
    linarith only [hCoerce d, hh]
  intro i
  have hs : (d i)^2 ≤ ∑ j, (d j)^2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have he' := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hs hμ.le) henergy) hμ.le
  have hcancel : μ*((n:ℝ)*(η^2/μ)) = (n:ℝ)*η^2 := by
    field_simp [hμ.ne']
  rw [hcancel] at he'
  nlinarith only [he']

/-- A checked primal pressure with tiny one-sided slack and complementarity
defect must be coordinatewise close to the true pressure. -/
theorem checked_pressure_distance {n : ℕ} (S : Fin n → Fin n → ℝ)
    (g p opt : Fin n → ℝ) (μ δ a : ℝ) (hμ : 0 < μ)
    (hCoerce : ∀ z : Fin n → ℝ, μ*(∑ i, (z i)^2) ≤ matrixPairing S z z)
    (hp : ∀ i, 0 ≤ p i) (ho : ∀ i, 0 ≤ opt i)
    (hw : ∀ i, -δ ≤ matrixSlack S g p i)
    (hwo : ∀ i, 0 ≤ matrixSlack S g opt i)
    (hc : ∀ i, opt i * matrixSlack S g opt i = 0)
    (ha : ∑ i, p i * matrixSlack S g p i ≤ a) :
    ∀ i, μ*(p i-opt i)^2 ≤ a + δ*(∑ j, opt j) := by
  classical
  let z := fun i ↦ p i-opt i
  have hpair (i : Fin n) : matrixSlack S g p i - matrixSlack S g opt i =
      ∑ j, S i j * z j := by
    simp [matrixSlack, z, mul_sub, Finset.sum_sub_distrib]
  have h := contactEnergy_le p opt (matrixSlack S g p) (matrixSlack S g opt) δ a hp ho hw hwo hc ha
  simp only [hpair] at h
  intro i
  have hs : (z i)^2 ≤ ∑ j, (z j)^2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact (mul_le_mul_of_nonneg_left hs hμ.le).trans ((hCoerce z).trans h)

/-- Distinct Boolean patterns determine dense signed-input contact trials:
every cell has positive pressure when the public amplitude is positive. -/
def densePressure {n : ℕ} (s : ℝ) (pat : Fin n → Bool) (i : Fin n) : ℝ :=
  if pat i then 2*s else s

/-- The dyadic input construction rounds the exact loaded field down on the
public denominator grid. It gives actual finite gap words. -/
noncomputable def denseGap {n : ℕ} (S : Fin n → Fin n → ℝ) (s : ℝ)
    (pat : Fin n → Bool) (D : ℕ) (i : Fin n) : ℚ :=
  (⌊-(D:ℝ)*(∑ j, S i j * densePressure s pat j)⌋ : ℚ)/(D:ℚ)

/-- The gap-word construction gives a small actual residual at every
coordinate of each dense trial. -/
theorem denseGap_residual {n : ℕ} (S : Fin n → Fin n → ℝ) (s : ℝ)
    (pat : Fin n → Bool) (D : ℕ) (hD : 0 < D) (i : Fin n) :
    |matrixSlack S (fun j ↦ (denseGap S s pat D j : ℝ)) (densePressure s pat) i| ≤ 1/(D:ℝ) := by
  let v := ∑ j, S i j * densePressure s pat j
  let x := -(D:ℝ)*v
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hι : (↑⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hs : x < (↑⌊x⌋ : ℝ)+1 := Int.lt_floor_add_one x
  have he : matrixSlack S (fun j ↦ (denseGap S s pat D j : ℝ)) (densePressure s pat) i =
      (↑⌊x⌋:ℝ)/(D:ℝ)+v := by
    unfold matrixSlack denseGap
    push_cast
    rfl
  rw [he]
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_left₀ hD').mp
    field_simp [hD'.ne']
    dsimp [x] at hs
    linarith
  · apply (mul_le_mul_iff_left₀ hD').mp
    field_simp [hD'.ne']
    dsimp [x] at hι
    linarith

/-- With independent pressure decoding, approximating all dense patterns
within a quarter of the level separation requires at least n certificate bits. -/
theorem dense_pressure_encoding_lower {n bits : ℕ} (s : ℝ) (hs : 0 < s)
    (encode : (Fin n → Bool) → Fin (2^bits)) (decode : Fin (2^bits) → Fin n → ℝ)
    (haccuracy : ∀ pat i, |decode (encode pat) i - densePressure s pat i| ≤ s/4) :
    n ≤ bits := by
  have hinj : Function.Injective encode := by
    intro p q h
    funext i
    have hp := haccuracy p i
    have hq := haccuracy q i
    rw [h] at hp
    cases hpi : p i <;> cases hqi : q i <;> simp [densePressure, hpi, hqi] at hp hq ⊢
    · linarith [(abs_le.mp hp).2, (abs_le.mp hq).1]
    · linarith [(abs_le.mp hp).1, (abs_le.mp hq).2]
  have hcard := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  change 2^n ≤ 2^bits at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- For the rounded dense loads, tight one-sided certificates in an
input-independent pressure format require linear output size. Both the
true load and the trial certificate use the full coupled matrix. -/
theorem dense_checked_witness_bits {n bits : ℕ} (S : Fin n → Fin n → ℝ)
    (μ s : ℝ) (hμ : 0 < μ) (hs : 0 < s) (D : ℕ) (hD : 0 < D)
    (hCoerce : ∀ z : Fin n → ℝ, μ*(∑ i, (z i)^2) ≤ matrixPairing S z z)
    (hround : (n:ℝ)*(1/(D:ℝ))^2 ≤ μ^2*(s/8)^2)
    (opt : (Fin n → Bool) → Fin n → ℝ)
    (encode : (Fin n → Bool) → Fin (2^bits)) (decode : Fin (2^bits) → Fin n → ℝ)
    (δ a : ℝ)
    (hopt : ∀ pat i, 0 ≤ opt pat i)
    (hKKT : ∀ pat i,
      let w := matrixSlack S (fun j ↦ (denseGap S s pat D j : ℝ)) (opt pat) i
      0 ≤ w ∧ opt pat i * w = 0)
    (hBudget : ∀ pat, a + δ*(∑ i, opt pat i) ≤ μ*(s/8)^2)
    (hProof : ∀ pat,
      let p := decode (encode pat)
      let w := matrixSlack S (fun j ↦ (denseGap S s pat D j : ℝ)) p
      (∀ i, 0 ≤ p i ∧ -δ ≤ w i) ∧ (∑ i, p i*w i) ≤ a) :
    n ≤ bits := by
  apply dense_pressure_encoding_lower s hs encode decode
  intro pat i
  let g := fun j ↦ (denseGap S s pat D j : ℝ)
  let t := densePressure s pat
  let p := decode (encode pat)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have ht (j : Fin n) : 0 ≤ t j := by unfold t densePressure; split <;> positivity
  have h₁ := dense_kkt_stability S g t (opt pat) μ (1/(D:ℝ)) hμ
    hCoerce ht (fun j ↦ (hKKT pat j).1) (fun j ↦ (hKKT pat j).2)
    (denseGap_residual S s pat D hD) i
  have h₂ := checked_pressure_distance S g p (opt pat) μ δ a hμ hCoerce
    (fun j ↦ ((hProof pat).1 j).1) (hopt pat) (fun j ↦ ((hProof pat).1 j).2)
    (fun j ↦ (hKKT pat j).1) (fun j ↦ (hKKT pat j).2) (hProof pat).2 i
  have h₁' := (mul_le_mul_iff_right₀ (show 0 < μ^2 by positivity)).mp (h₁.trans hround)
  have h₂' := (mul_le_mul_iff_right₀ hμ).mp (h₂.trans (hBudget pat))
  have hto : |t i - opt pat i| ≤ s/8 := abs_le_of_sq_le_sq h₁' (by positivity)
  have hpo : |p i - opt pat i| ≤ s/8 := abs_le_of_sq_le_sq h₂' (by positivity)
  change |p i - t i| ≤ s/4
  exact (abs_sub_le (p i) (opt pat i) (t i)).trans (by
    rw [abs_sub_comm (opt pat i) (t i)]
    linarith only [hto, hpo])

end QuantumScientificComputing.ContactReactionConicCertificates
