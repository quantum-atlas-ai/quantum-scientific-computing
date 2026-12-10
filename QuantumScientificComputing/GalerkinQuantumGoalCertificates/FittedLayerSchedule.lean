module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.FittedLayeredTape
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Public precision schedule for the Galerkin layer tape


The precision and repetitions depend on the degree, tolerance and
public signed scale. Both the rational decoding budget and the summed
failure bound follow from these choices.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

@[expose] def galLayerTolerance (ε : ℚ) (k : ℕ) : ℚ :=
  ε*(3/4 : ℚ)^k/64

@[expose] def galLayerPrecision (ε scale : ℚ) (k : ℕ) : ℕ :=
  (⌈32*scale/galLayerTolerance ε k⌉ : ℤ).toNat.log2+1

@[expose] def galLayerGrid (ε scale : ℚ) (k : ℕ) : ℕ := 2^galLayerPrecision ε scale k

theorem gal_layer_grid_ge (ε scale : ℚ) (k : ℕ) : 2 ≤ galLayerGrid ε scale k := by
  unfold galLayerGrid galLayerPrecision
  rw [pow_succ]
  have h : 1 ≤ 2^(⌈32*scale/galLayerTolerance ε k⌉ : ℤ).toNat.log2 :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem gal_layer_grid_covers (ε scale : ℚ) (k : ℕ) :
    (32*scale/galLayerTolerance ε k : ℚ) ≤ galLayerGrid ε scale k := by
  let x := 32*scale/galLayerTolerance ε k
  let n := (⌈x⌉ : ℤ).toNat
  have covers : ⌈x⌉ < (galLayerGrid ε scale k : ℤ) := by
    refine (Int.self_le_toNat (⌈x⌉ : ℤ)).trans_lt ?_
    exact_mod_cast (Nat.lt_log2_self (n := n))
  exact (Int.le_ceil x).trans (by exact_mod_cast covers.le)

variable {I A D : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype D] [DecidableEq D]

/-- Choose the power-of-two grid and rational precision before any
query. Each experiment repeats exactly twice the median index plus one. -/
@[expose] noncomputable def galScheduleLayer (ε scale : ℚ) (scale_pos : 0 < scale) (k : ℕ)
    (body : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (legal : WellFormedAdjointCircuit body) :
    GalCounterLayer I A D where
  grid := galLayerGrid ε scale k
  grid_ge := gal_layer_grid_ge ε scale k
  bits := galLayerPrecision ε scale k
  repetitions := 16*(k+5)
  scale := scale
  scale_pos := scale_pos
  body := body
  seed := seed
  marked := marked
  legal := legal

theorem gal_schedule_layer_radius (ε scale : ℚ) (hε : 0 < ε) (hα : 0 < scale) (k : ℕ)
    (body : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (legal : WellFormedAdjointCircuit body) :
    (galScheduleLayer ε scale hα k body seed marked legal).radius ≤ (galLayerTolerance ε k : ℝ) := by
  let M := galLayerGrid ε scale k
  let B : ℝ := galLayerTolerance ε k
  have two : (2 : ℝ) ≤ M := by exact_mod_cast gal_layer_grid_ge ε scale k
  have pos : 0 < (M : ℝ) := by linarith
  have Bpos : 0 < B := by
    have h : 0 < galLayerTolerance ε k := by unfold galLayerTolerance; positivity
    change 0 < (galLayerTolerance ε k : ℝ)
    exact_mod_cast h
  have Apos : 0 < (scale : ℝ) := by exact_mod_cast hα
  have grid : 32*(scale : ℝ)/B ≤ (M : ℝ) := by
    have h : ((32*scale/galLayerTolerance ε k : ℚ) : ℝ) ≤
        (galLayerGrid ε scale k : ℝ) := by exact_mod_cast gal_layer_grid_covers ε scale k
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using h
  have frac : ((2 : ℝ)⁻¹)^galLayerPrecision ε scale k = (M : ℝ)⁻¹ := by
    simp only [M,galLayerGrid,Nat.cast_pow,Nat.cast_ofNat,inv_pow]
  have rad : galCounterRadius M + (M : ℝ)⁻¹ ≤ 13/(M : ℝ) := by
    unfold galCounterRadius
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr two) (show 0 ≤ (M : ℝ) by exact pos.le)]
  change 2*(scale : ℝ)*(galCounterRadius M + ((2 : ℝ)⁻¹)^galLayerPrecision ε scale k) ≤ B
  rw [frac]
  refine (mul_le_mul_of_nonneg_left rad (by positivity)).trans ?_
  have budget := (div_le_iff₀ Bpos).mp grid
  rw [← mul_div_assoc]
  exact (div_le_iff₀ pos).mpr (by linarith [mul_comm (M : ℝ) B])

theorem gal_schedule_layer_failure (ε scale : ℚ) (hα : 0 < scale) (k : ℕ)
    (body : List (AdjointStep (RoutedWordSpace I A D))) (seed : RoutedWordSpace I A D)
    (marked : Finset (RoutedWordSpace I A D)) (legal : WellFormedAdjointCircuit body) :
    (galScheduleLayer ε scale hα k body seed marked legal).failure ≤ (1/2 : ℝ)^(k+5) := by
  change (8/9 : ℝ)^(16*(k+5)) ≤ _
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem gal_finite_geometric_le (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (1-q)*(∑ i : Fin n, q^i.val) ≤ 1 := by
  have telescope : (1-q)*(∑ i : Fin n, q^i.val) = 1-(q^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih, pow_succ]
      ring
  rw [telescope]
  linarith [pow_nonneg hq n]

theorem gal_schedule_sum_tolerance (ε : ℚ) (hε : 0 < ε) (degree : ℕ) :
    (∑ k : Fin degree, (galLayerTolerance ε k : ℝ)) ≤ (ε : ℝ)/16 := by
  have hq := gal_finite_geometric_le (3/4) (by norm_num) degree
  have sum : (∑ i : Fin degree, (3/4 : ℝ)^i.val) ≤ 4 := by linarith
  have positive : 0 < (ε : ℝ) := by exact_mod_cast hε
  simp only [galLayerTolerance, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    ← Finset.mul_sum, ← Finset.sum_div]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sum positive.le) (by norm_num)).trans_eq
    (by ring)

theorem gal_schedule_sum_failure (degree : ℕ) :
    (∑ j : Fin degree × Bool, (1/2 : ℝ)^(j.1.val+5)) ≤ 1/8 := by
  have hq := gal_finite_geometric_le (1/2) (by norm_num) degree
  have sum : (∑ i : Fin degree, (1/2 : ℝ)^i.val) ≤ 2 := by linarith
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pow_add, ← two_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  norm_num
  linarith

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
