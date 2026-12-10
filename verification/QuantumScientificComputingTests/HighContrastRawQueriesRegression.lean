module

import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.HalfGridFlow
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.AsymmetricStrip
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripPrecisionLower
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripClassicalQueries
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripCoherentQueries
import Mathlib.Tactic.NormNum
import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.StripRawPowers

/-! # Concrete graph and paid query consumers of the strip construction -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Matrix
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Summed divergence across the actual sixteen-column left half produces
one unit of screen current under unit injection. -/
theorem raw_screen_cut_contract (f : GridEdge 8 16 → ℝ)
    (h : ∑ i : Fin 17 × Fin 8, gridDivergence f (false,i) = 1) :
    (∑ j : Fin 8, f (.inr (.inr j))) = 1 :=
  grid_unit_screen_flow f h

/-- The original network with four edges per section attains the calibrated
Dirichlet minimum with no transverse cost. -/
theorem raw_strip_minimum_contract (a : Fin 8 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ d : StripSection 8 → ℝ, (∑ i, d i) = 1 ∧
      stripDirichletEnergy a d (fun _ => 0) = 1/(1+∑ i, 1/(4*a i)) ∧
      ∀ x : StripSection 8 → ℝ, (∑ i, x i) = 1 → ∀ v : Fin 9 → ℝ,
        1/(1+∑ i, 1/(4*a i)) ≤ stripDirichletEnergy a x v :=
  strip_full_minimum a ha

/-- The probability bound concerns the same run and exact query word for all
promised symmetric strips. -/
theorem raw_strip_paid_contract (m K : ℕ) (hm : 0 < m) (hK : 0 < K)
    (R : ℝ) (hR : 1 ≤ R) (weak reduced : Fin m → Bool)
    (disjoint : ∀ i, weak i = true → reduced i = false)
    (single : (Finset.univ.filter fun i => weak i = true).card ≤ 1) :
    let P := 4*(Nat.sqrt m+1)
    let Q := 16*K
    let ψ := stripCounterState m P hm (by omega) weak
    let φ := stripCounterState m Q hm (by omega) reduced
    let seed : Fin m := ⟨0,hm⟩
    let physical := 1 + ∑ i, 1/(4*symmetricSection R weak reduced i)
    let estimate := fun a : Fin P × Fin Q =>
      1 + (if a.1.val = 0 then 0 else (R-1)/4) + (m : ℝ)/4 +
        (m : ℝ)*aeEstimate Q a.2/12
    let ε := 1/(K : ℝ)
    QueryCount (countedAECircuit P (QFTMatrix m) seed) +
        QueryCount (countedAECircuit Q (QFTMatrix m) seed) = (P-1)+(Q-1) ∧
      2/3 ≤ stripJointMass ψ φ (fun a =>
        |estimate (a.1.1,a.2.1) - physical| ≤ ε*physical ∧
          |1/estimate (a.1.1,a.2.1) - 1/physical| ≤ ε*(1/physical)) :=
  strip_symmetric_joint_paid m K hm hK R hR weak reduced disjoint single

/-- For every finite random seed law, even an adaptive estimator of one
physical port on the visible symmetric subclass has a linear query budget. -/
theorem raw_strip_lower_contract {m : ℕ} {Ω : Type*} [Fintype Ω]
    (weight : Ω → ℝ) (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (tree : Ω → BoolQueryTree (Fin m) ℝ) (T : ℕ)
    (budget : ∀ s, (BoolQueryTree.Run (fun _ => false) (tree s)).2 ≤ T)
    (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R) (hε : ε ≤ 1/4)
    (ok : ∀ weak : Fin m → Bool,
      (weak = (fun _ => false) ∨ ∃ j, weak = singleWeak j) →
      let resistance := 1 + ∑ i, 1/(4*symmetricSection R weak (fun _ => false) i)
      2/3 ≤ ∑ s, if |(BoolQueryTree.Run weak (tree s)).1 - resistance| ≤ ε*resistance
        then weight s else 0) :
    (m : ℝ)/3 ≤ T :=
  strip_symmetric_classical_lower weight nonneg total tree T budget R ε hR hε ok

/-- The public precision switch compares against the number of addresses.
The scan branch charges its executed trees and the coherent branch charges
its two actual instruction words. -/
theorem raw_strip_scan_switch (m K : ℕ) (hm : 0 < m) (hK : 0 < K)
    (weak reduced : Fin m → Bool) :
    let P := 4*(Nat.sqrt m+1)
    let Q := 16*K
    let scan := stripScan (List.finRange m) 0
    let seed : Fin m := ⟨0,hm⟩
    let cost := if m ≤ K then
      (BoolQueryTree.Run weak scan).2 + (BoolQueryTree.Run reduced scan).2
      else QueryCount (countedAECircuit P (QFTMatrix m) seed) +
        QueryCount (countedAECircuit Q (QFTMatrix m) seed)
    cost ≤ 4 * (Nat.sqrt m + 1) + 16 * min m K := by
  dsimp only
  by_cases h : m ≤ K
  · rw [ite_eq_left h, min_eq_left h, strip_scan_all, strip_scan_all]
    omega
  · rw [ite_eq_right h, min_eq_right (by omega : K ≤ m)]
    have sparse := (strip_paid_weak_detection m hm weak).1
    have dense := (strip_paid_good_fraction m K hm hK reduced).1
    rw [sparse, dense]
    omega

/-- At the original axial length, construct both impedance matrices from
their grounded edge operators. The same screen solver applies to either. -/
theorem raw_half_impedance_contract (W : ℕ) (hW : 0 < W) (equipotential : Bool)
    (R : ℝ) (hR : 1 < R) (openRow : Fin W → Prop) [DecidablePred openRow]
    (z y : Fin W → ℝ) (support : ∀ i, ¬ openRow i → z i = 0) :
    let j₀ : Fin W := ⟨0,hW⟩
    let ground : HalfVertex W (2*W) → Bool := if equipotential then
      equipotentialGround else injectionGround j₀
    let H := halfScreenImpedance ground j₀ (by
      cases equipotential <;> simp [ground, equipotentialGround, injectionGround, halfWell])
    let K := screenImpedance H (fun i => if openRow i then 1 else R)
    let c := (W : ℝ) / R + ∑ i, z i
    (∀ i, R * y i + screenAction H y i = z i) →
    (∀ i, openRow i → R / (R - 1) * z i + R * (z i - R * y i) = 1) →
    0 < c ∧ ∃ f : Fin W → ℝ, (∑ i, f i) = 1 ∧ 4 + screenForm K f f = 4 + 1 / c ∧
      ∀ g : Fin W → ℝ, (∑ i, g i) = 1 → 4 + 1 / c ≤ 4 + screenForm K g g := by
  dsimp only
  let : Nonempty (Fin W) := ⟨⟨0,hW⟩⟩
  have positive : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have length : (2 : ℝ) * ↑(2*W : ℕ) / (W : ℝ) = 4 := by
    push_cast
    field_simp [positive.ne']
    ring
  simpa only [length] using grounded_thin_screen_schur (L := 2*W)
    (if equipotential then equipotentialGround else injectionGround (⟨0,hW⟩ : Fin W))
    (⟨0,hW⟩ : Fin W) (by
      cases equipotential <;> simp [equipotentialGround, injectionGround, halfWell])
    R hR openRow z y support

/-- The precision term is required by a uniform physical resistance
decoder even without a weak section. Its cost is the circuit query count. -/
theorem raw_strip_precision_lower_contract (m : ℕ) (hm : 8 ≤ m)
    (ε : ℝ) (hε : 0 < ε) (hεmax : ε ≤ 1/100)
    {W : Type} [Fintype W] [DecidableEq W]
    (C : Circuit (PolynomialWorkspace (Fin m) W))
    (ψ : QState (PolynomialWorkspace (Fin m) W))
    (unitary : IsUnitaryCircuit C) (normalized : Normalized ψ)
    (decode : PolynomialWorkspace (Fin m) W → ℝ)
    (correct : ∀ x : Fin m → Bool, (2 : ℝ) / 3 ≤
      MeasureProb (Run (TensorGate (BitOracleOn x) (1 : Matrix W W ℂ)) C ψ)
        (Finset.univ.filter fun y => |decode y - stripResistance m x| ≤ ε * stripResistance m x)) :
    min (m : ℝ) (1/ε) ≤ 100 * (QueryCount C : ℝ) :=
  strip_quantum_precision_lower m hm ε hε hεmax C ψ unitary normalized decode correct

/-- The Schur result is a minimum on the actual original edge-addressed
grid at the original depth for either grounded boundary convention. -/
theorem raw_grid_thomson_contract (W : ℕ) (hW : 0 < W) (equipotential : Bool)
    (R : ℝ) (hR : 1 < R) (openRow : Fin W → Bool)
    (z y : Fin W → ℝ) (support : ∀ i, openRow i = false → z i = 0) :
    let j₀ : Fin W := ⟨0,hW⟩
    let ground : HalfVertex W (2*W) → Bool := if equipotential then
      equipotentialGround else injectionGround j₀
    let H := halfScreenImpedance ground j₀ (by
      cases equipotential <;> simp [ground, equipotentialGround, injectionGround, halfWell])
    let c := (W : ℝ) / R + ∑ i, z i
    (∀ i, R * y i + screenAction H y i = z i) →
    (∀ i, openRow i = true → R / (R - 1) * z i + R * (z i - R * y i) = 1) →
    0 < c ∧ ∃ flow : GridEdge W (2*W) → ℝ, gridPortFeasible ground flow ∧
      gridEnergy R openRow flow = 4 + 1/c ∧
      ∀ g : GridEdge W (2*W) → ℝ, gridPortFeasible ground g →
        4 + 1/c ≤ gridEnergy R openRow g := by
  dsimp only
  let : Nonempty (Fin W) := ⟨⟨0,hW⟩⟩
  have positive : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have length : (2 : ℝ) * ↑(2*W : ℕ) / (W : ℝ) = 4 := by
    push_cast
    field_simp [positive.ne']
    ring
  have exterior (v : HalfVertex W (2*W))
      (h : (if equipotential then equipotentialGround else injectionGround (⟨0,hW⟩ : Fin W)) v = true) :
      v.1 = 0 := by
    cases equipotential
    · simp [injectionGround] at h
      rw [h]
      rfl
    · simpa [equipotentialGround] using h
  simpa only [length] using grid_thin_screen_schur (L := 2*W)
    (if equipotential then equipotentialGround else injectionGround (⟨0,hW⟩ : Fin W))
    (⟨0,hW⟩ : Fin W) (by
      cases equipotential <;> simp [equipotentialGround, injectionGround, halfWell])
    exterior R hR openRow z y support

/-- A single public scan and decoder recover both exact ports for every
positive table of independently encoded crossing conductances. -/
theorem raw_asymmetric_scan_contract (m : ℕ) {Value : Type*}
    (oracle : StripCrossing m → Value) (unpack : Value → ℝ) (pos : ∀ e, 0 < unpack (oracle e)) :
    let u := asymmetricStripSolve (decodedCrossingScan m oracle unpack) (by
      intro e
      rw [decodedCrossingScan_eq]
      exact pos e)
    let I := stripPortDrop u
    let v := fun i => u i / I
    (scanStripCrossings oracle (stripCrossingAddresses m)).2 = 4*m ∧
    0 < I ∧
      2 * stripPortDrop u - asymmetricStripEnergy (fun e => unpack (oracle e)) u = I ∧
      (∀ x, 2 * stripPortDrop x - asymmetricStripEnergy (fun e => unpack (oracle e)) x ≤ I) ∧
      stripPortDrop v = 1 ∧ asymmetricStripEnergy (fun e => unpack (oracle e)) v = 1/I ∧
      ∀ x, stripPortDrop x = 1 → 1/I ≤ asymmetricStripEnergy (fun e => unpack (oracle e)) x := by
  dsimp only
  refine ⟨(scanStripCrossings_decode m oracle).1, ?_⟩
  have table : decodedCrossingScan m oracle unpack = fun e => unpack (oracle e) :=
    funext (decodedCrossingScan_eq m oracle unpack)
  have h := asymmetric_strip_exact_ports (decodedCrossingScan m oracle unpack)
    (fun e => by rw [decodedCrossingScan_eq]; exact pos e)
  simpa only [table] using h

/-- For arbitrary independent encoded good weights, one raw edge tape
determines the interval readout of both physical ports. -/
theorem raw_asymmetric_coarse_contract (m b D R : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hR : 4 ≤ R) (raw : StripCrossing m → Fin b → Bool)
    (promise : stripRawPromise D (R : ℝ) raw)
    (pos : ∀ e, 0 < stripWordWeight D (raw e)) :
    let P := 4*(Nat.sqrt m+1)
    let seed : Fin m := ⟨0,hm⟩
    let idle : StripCrossing m := (seed,false,false)
    let C := stripRawWord idle (fun z => (z.2.2,false,false))
      (fun z word => z.2.1 && stripWordWeak D word)
      (countedAECircuit P (QFTMatrix m) seed)
    let init := TensorState (Qatlib.Foundations.PureStateMath.Ket (⟨0, by omega⟩ : Fin P))
      (TensorState (Qatlib.Foundations.PureStateMath.Ket false)
        (Qatlib.Foundations.PureStateMath.Ket seed))
    let out := Run (permMatrix (stripRawFlip raw)) C
      (TensorState init (Qatlib.Foundations.PureStateMath.Ket (idle,fun _ : Fin b => false)))
    let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
    (∀ e, stripWordWeak D (raw e) = true ↔ stripWordWeight D (raw e) < 1/2) ∧
    QueryCount C = 2*(P-1) ∧ GateCount C = 8*(P-1)+3 ∧
      (15/16 : ℝ) ≤ MeasureProb out (Finset.univ.filter fun z =>
        let ports := stripCoarseReadout m R z.1.1.val
        |(ports.1 : ℝ) - value| ≤ value/6 ∧ |(ports.2 : ℝ) - 1/value| ≤ (1/value)/6) :=
  strip_asymmetric_coarse_raw m b D R hm hD hR raw promise.1 promise.2.1 promise.2.2 pos

/-- The very same assembled impedance used by the original-grid Thomson
minimum has a linear-in-width spectral bound on every centered profile. -/
theorem raw_screen_spectrum_thomson_contract (n : ℕ) (equipotential : Bool)
    (R : ℝ) (hR : 1 < R) (openRow : Fin (n+1) → Bool) (z y d : Fin (n+1) → ℝ)
    (support : ∀ i, openRow i = false → z i = 0) (centered : ∑ i, d i = 0) :
    let j₀ : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
    let ground : HalfVertex (n+1) (2*(n+1)) → Bool := if equipotential then
      equipotentialGround else injectionGround j₀
    let H := halfScreenImpedance ground j₀ (by
      cases equipotential <;> simp [ground,equipotentialGround,injectionGround,halfWell])
    let c := (n+1 : ℝ) / R + ∑ i, z i
    (∀ i, R * y i + screenAction H y i = z i) →
    (∀ i, openRow i = true → R / (R - 1) * z i + R * (z i - R * y i) = 1) →
    (0 < c ∧ ∃ f : GridEdge (n+1) (2*(n+1)) → ℝ, gridPortFeasible ground f ∧
      gridEnergy R openRow f = 4 + 1/c ∧
      ∀ g : GridEdge (n+1) (2*(n+1)) → ℝ, gridPortFeasible ground g →
        4 + 1/c ≤ gridEnergy R openRow g) ∧
      screenForm H d d ≤ 5*(n+1 : ℝ) * ∑ j, (d j)^2 := by
  dsimp only
  intro solved openSolved
  have hW : 0 < n+1 := Nat.succ_pos n
  let j₀ : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
  let ground : HalfVertex (n+1) (2*(n+1)) → Bool :=
    if equipotential then equipotentialGround else injectionGround j₀
  have hg : ground (halfWell j₀) = true := by
    cases equipotential <;> simp [ground,equipotentialGround,injectionGround,halfWell]
  refine ⟨?_, half_screen_spectral_upper ground j₀ hg d centered⟩
  simpa only [Nat.cast_add, Nat.cast_one] using
    raw_grid_thomson_contract (n+1) hW equipotential R hR openRow z y support solved openSolved

/-- The same physical raw promise supplies the full-word quantum discovery
and precision lower bounds for a single tape and its numerical decoder. -/
theorem raw_strip_word_lower_contract {I : Type} [Fintype I] [DecidableEq I]
    {m b : ℕ} (hm : 8 ≤ m) (D : ℕ) (hD : 0 < D) (R ε : ℝ)
    (hR : 4*((m : ℝ)+4) ≤ R) (hε : 0 < ε) (hmax : ε ≤ 1/100)
    (strong reduced weak : Fin b → Bool)
    (hs : stripWordWeight D strong = 1) (hr : stripWordWeight D reduced = 3/4)
    (hw : stripWordWeight D weak = 1/R)
    (C : Circuit (StripRawWorkspace I (StripCrossing m) b))
    (ψ : QState (StripRawWorkspace I (StripCrossing m) b))
    (hu : IsUnitaryCircuit C) (hn : Normalized ψ)
    (decode : StripRawWorkspace I (StripCrossing m) b → ℝ)
    (correct : ∀ raw, stripRawPromise D R raw →
      ∀ (pos : ∀ e, 0 < stripWordWeight D (raw e)),
      let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
      (2 : ℝ)/3 ≤ MeasureProb (Run (permMatrix (stripRawFlip raw)) C ψ)
        (Finset.univ.filter fun y => |decode y - value| ≤ ε * value)) :
    Real.sqrt m + min (m : ℝ) (1/ε) ≤ 224 * (QueryCount C : ℝ) :=
  strip_raw_quantum_lower_on_promise hm D hD R ε hR hε hmax strong reduced weak hs hr hw
    C ψ hu hn decode correct

/-- The Dirichlet and injection forms used in this module's original-grid
Thomson consumer are comparable on every centered screen vector. -/
theorem raw_half_boundary_comparison_contract (n : ℕ) (d : Fin (n+1) → ℝ)
    (mass : ∑ j, d j = 0) :
    let L := 2*(n+1)
    let j₀ : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
    let N : HalfVertex (n+1) L → Bool := injectionGround j₀
    let D : HalfVertex (n+1) L → Bool := equipotentialGround
    let HN := screenForm (halfScreenImpedance N j₀ (by simp [N,injectionGround])) d d
    let HD := screenForm (halfScreenImpedance D j₀ (by simp [D,equipotentialGround,halfWell])) d d
    HN/2 ≤ HD ∧ HD ≤ HN :=
  half_screen_boundary_comparison n d mass

/-- Every positive table in the independent weight interval gives the
actual physical port inverse and the same uniform Rayleigh enclosure. -/
theorem raw_strip_inverse_pair_contract {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1) :
    let A := stripNormalizedOperator a pa w pw
    let e := stripDiagonalEquiv a pa (stripPortSource m)
    (∑ j, e j * A.symm e j) = stripPortDrop (asymmetricStripSolve w pw) ∧
      ∀ x : StripCoordinate m → ℝ,
        (3/4 : ℝ) * (∑ j, (x j)^2) ≤ (∑ j, x j * A x j) ∧
          (∑ j, x j * A x j) ≤ ∑ j, (x j)^2 := by
  dsimp only
  refine ⟨asymmetric_strip_inverse_pair a pa w pw, ?_⟩
  intro x
  rw [asymmetric_strip_normalized_operator_form]
  exact asymmetric_strip_normalized_rayleigh a w pa lo hi x

/-- The physical half is consumed through both grounded forms while the
uniform asymmetric inverse consumes the normalized edge operator. -/
theorem raw_strip_neumann_tail_contract {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1) (d : ℕ) :
    let e := stripDiagonalEquiv a pa (stripPortSource m)
    let K := stripInverseDefect a pa w pw
    let I := stripPortDrop (asymmetricStripSolve w pw)
    |(∑ j, e j * stripNeumannIterate K e d j) - I| ≤ (4/3 : ℝ)*(1/4 : ℝ)^d * I :=
  strip_neumann_relative_tail a pa w pw lo hi d

/-- The classical tree queries the same encoded weight family and returns
a value in the same physical units as the quantum tape. -/
theorem raw_strip_word_classical_contract {m b : ℕ} {Ω : Type} [Fintype Ω]
    (D : ℕ) (hD : 0 < D) (R ε : ℝ) (hR : 4*((m : ℝ)+4) ≤ R) (hε : ε ≤ 1/4)
    (strong weak : Fin b → Bool) (hs : stripWordWeight D strong = 1) (hw : stripWordWeight D weak = 1/R)
    (weight : Ω → ℝ) (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (tree : Ω → StripRawTree m b ℝ) (T : ℕ)
    (budget : ∀ s, (runStripRawTree (stripHardWords strong weak (fun _ => false)) (tree s)).2 ≤ T)
    (correct : ∀ raw, stripRawPromise D R raw →
      ∀ (pos : ∀ e, 0 < stripWordWeight D (raw e)),
      let value := stripPortDrop (asymmetricStripSolve (fun e => stripWordWeight D (raw e)) pos)
      (2 : ℝ)/3 ≤ ∑ s,
        if |(runStripRawTree raw (tree s)).1 - value| ≤ ε*value then weight s else 0) :
    (m : ℝ)/3 ≤ T := by
  have h4 : 4 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact strip_raw_classical_lower D R ε hR hε strong weak hs hw weight nonneg total tree T budget
    (fun x hx => correct _ (strip_raw_discovery_promised hD R h4 strong weak hs hw x hx))

#print axioms raw_strip_neumann_tail_contract
#print axioms raw_strip_word_classical_contract
#print axioms strip_symmetric_fine_raw

#print axioms raw_strip_word_lower_contract
#print axioms raw_half_boundary_comparison_contract
#print axioms raw_strip_inverse_pair_contract
#print axioms strip_raw_classical_lower

example : stripWordNumerator (fun i : Fin 4 => decide (i.val = 2)) = 4 := by decide
example : stripWordWeak 16 (fun i : Fin 5 => decide (i.val = 2)) = true := by decide
example : stripWordWeak 16 (fun i : Fin 5 => decide (i.val = 3)) = false := by decide
example : stripCoarseReadout 8 32 0 = (7/2, 2/7) := by
  norm_num [stripCoarseReadout, Prod.ext_iff]
example : stripCoarseReadout 8 32 1 = (301/24, 24/301) := by
  norm_num [stripCoarseReadout, Prod.ext_iff]

#print axioms raw_asymmetric_coarse_contract
#print axioms raw_screen_spectrum_thomson_contract
#print axioms strip_raw_word_run
#print axioms half_screen_spectral_upper

#print axioms raw_grid_thomson_contract
#print axioms raw_asymmetric_scan_contract
#print axioms raw_half_impedance_contract
#print axioms half_grid_thomson
#print axioms raw_strip_precision_lower_contract
#print axioms strip_quantum_discovery_lower
#print axioms raw_screen_cut_contract
#print axioms grid_energy_split
#print axioms grid_screen_conductance
#print axioms raw_strip_minimum_contract
#print axioms strip_injection_maximum
#print axioms raw_strip_paid_contract
#print axioms raw_strip_lower_contract
#print axioms strip_scan_run
#print axioms strip_scan_all
#print axioms strip_symmetric_scan_readouts
#print axioms raw_strip_scan_switch

section PairedInverse

local instance (n : ℕ) : DecidableEq (StripEdge n) :=
  inferInstanceAs (DecidableEq ((Bool × Bool) ⊕ (StripCrossing n ⊕ Fin (n+1))))
local instance (n : ℕ) : DecidableEq (StripDefectIndex n) :=
  inferInstanceAs (DecidableEq (StripCoordinate n ⊕ StripEdge n))

local instance (n width : ℕ) : DecidableEq
    (StripRawWorkspace (Bool × StripDefectIndex n) (StripCrossing n) width) :=
  inferInstanceAs (DecidableEq ((Bool × StripDefectIndex n) ×
    (StripCrossing n × (Fin width → Bool))))

/-- For every allowed original word oracle, a certified weak location suffices
to assemble the reference. The paid level tapes generate the defect powers
and their terminal probabilities give the finite inverse tail. -/
theorem raw_strip_paired_inverse_contract {m b : ℕ} (idle : StripCrossing m)
    (D : ℕ) (R : ℝ) (hR : 0 < R) (weak : Option (Fin m))
    (raw : StripCrossing m → Fin b → Bool) (promise : stripRawPromise D R raw)
    (location : ∀ i, stripWordWeak D (raw (i,false,false)) = decide (some i = weak)) (d : ℕ) :
    let a := fun i => if some i = weak then 1/R else 1
    let w := fun e => stripWordWeight D (raw e)
    ∃ (pa : ∀ i, 0 < a i) (pw : ∀ e, 0 < w e),
      let e := stripDiagonalEquiv a pa (stripPortSource m)
      let I := stripPortDrop (asymmetricStripSolve w pw)
      let C := fun r => stripRawLevelTape (b := b) idle D a pa r
      (∀ r, IsUnitaryCircuit (C r) ∧ QueryCount (C r) = 2*(r+1) ∧ GateCount (C r) = 6*r+4) ∧
        |2 * (∑ r ∈ Finset.range d, stripRawLevelMeasuredMass idle D a pa raw e r) - I| ≤
          (4/3 : ℝ)*(1/4 : ℝ)^(2*d) * I := by
  dsimp only
  let a : Fin m → ℝ := fun i => if some i = weak then 1/R else 1
  let w := fun e : StripCrossing m => stripWordWeight D (raw e)
  have pa : ∀ i, 0 < a i := by
    intro i
    dsimp [a]
    split <;> positivity
  have weights (e : StripCrossing m) : (3/4 : ℝ)*a e.1 ≤ w e ∧ w e ≤ a e.1 := by
    by_cases h : some e.1 = weak
    · have mark : stripWordWeak D (raw (e.1,false,false)) = true := by simp [location,h]
      have eq := promise.2.1 e mark
      simp only [a,w,h,ite_true,eq,le_refl,and_true]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    · have mark : stripWordWeak D (raw (e.1,false,false)) = false := by simp [location,h]
      simpa [a,w,h] using promise.2.2 e mark
  have pw : ∀ e, 0 < w e := fun e => lt_of_lt_of_le (by positivity [pa e.1]) (weights e).1
  refine ⟨pa,pw,?_,?_⟩
  · intro r
    exact ⟨strip_raw_level_unitary (b := b) idle D a pa r,
      strip_raw_level_cost (b := b) idle D a pa r⟩
  · exact strip_raw_level_inverse_tail idle D a pa raw (fun e => (weights e).1)
      (fun e => (weights e).2) pw d

#print axioms raw_strip_paired_inverse_contract
#print axioms strip_normalized_defect_tape_corner
#print axioms strip_terminal_tape_mass
#print axioms strip_raw_level_inverse_tail
#print axioms strip_raw_level_space

end PairedInverse
