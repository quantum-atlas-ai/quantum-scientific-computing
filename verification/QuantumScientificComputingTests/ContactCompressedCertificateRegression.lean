module

import QuantumScientificComputing.ContactReactionConicCertificates.KernelCapacity
import QuantumScientificComputing.ContactReactionConicCertificates.CoherentRows
import QuantumScientificComputing.ContactReactionConicCertificates.DenseWitness
public meta import QuantumScientificComputing.ContactReactionConicCertificates.CoherentRows
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open MeasureTheory
open QuantumScientificComputing.ContactReactionConicCertificates

namespace QuantumScientificComputingTests.ContactCompressedCertificateRegression

/-- One coefficient represents the full rectangle. Its stored endpoints
are independent of the mesh traversal used in the proof. -/
def entireStrip (n : ℕ) (p : ℚ) : PressureStrip n :=
  ⟨⟨0, by omega⟩, ⟨n, by omega⟩, p⟩

/-- Short exact certificate generation over the complete approximate
one-parameter full-area template family, from the paid sentinel read. -/
theorem generated_template_pass {n b : ℕ} (entry : StripLookup n) (D : ℕ)
    (words : Fin n → BitVec b) (sentinel : Fin n)
    (response B β η : ℚ) (hresp : 0 < response) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hgap : |wordGap D (words sentinel) + β*response| ≤ η)
    (hrows : ∀ i v, 0 ≤ v →
      |(entry i (entireStrip n v)).1| ≤ B ∧ |(entry i (entireStrip n v)).2| ≤ B ∧
      |wordGap D (words i) + β*(entry i (entireStrip n v)).1| ≤ η ∧
      |wordGap D (words i) + β*(entry i (entireStrip n v)).2| ≤ η) :
    let ran := generateUniformPressure response sentinel (fun i ↦ wordGap D (words i))
    let τ := η + (η/response)*B
    ran.2 = [sentinel] ∧
      stripBadSet entry [entireStrip n ran.1] D τ τ words = ∅ := by
  let ran := generateUniformPressure response sentinel (fun i ↦ wordGap D (words i))
  let p := ran.1
  let τ := η + (η/response)*B
  have hp : 0 ≤ p := le_max_left _ _
  have hδ : |p-β| ≤ η/response :=
    generateUniformPressure_error response hresp sentinel (fun i ↦ wordGap D (words i)) β η hβ hgap
  have htransfer (gi a : ℚ) (ha : |a| ≤ B) (hv : |gi+β*a| ≤ η) : |gi+p*a| ≤ τ := by
    have he : gi+p*a = (gi+β*a)+(p-β)*a := by ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add hv ?_)
    rw [abs_mul]
    exact mul_le_mul hδ ha (abs_nonneg _) (by positivity)
  refine ⟨rfl, ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hl, hu, hglo, hghi⟩ := hrows i p hp
  have hL := (abs_le.mp (htransfer _ _ hl hglo)).1
  have hU := (abs_le.mp (htransfer _ _ hu hghi)).2
  have hBad := (Finset.mem_filter.mp hi).2
  change stripRowBad entry [entireStrip n p] D τ τ i (words i) = true at hBad
  simp [stripRowBad, sumStripRow] at hBad
  rcases hBad with hBad | hBad
  · exact (not_lt_of_ge hL) hBad
  · exact (not_lt_of_ge hU) hBad.2

/-- The precise pair integral assembled by the half-space discretization. -/
noncomputable def halfspaceS {n : ℕ} (ν : Measure ContactWorld) (κ : ℝ)
    (φ : Fin n → ContactWorld → ℝ) (i j : Fin n) : ℝ :=
  κ * ∫ z : ContactWorld × ContactWorld, (φ i z.1*φ j z.2)/dist z.1 z.2 ∂(ν.prod ν)

/-- At every bounded planar discretization satisfying the Coulomb
overlap theorem, a short strip certificate yields physical force and
objective endpoints with the same measured row-checking experiment. -/
theorem complete_ball_certificate {b : ℕ} (m : ℕ) (hm : 2 ≤ m)
    (ν : Measure ContactWorld) [SFinite ν] (κ L : ℚ) (hκ : 0 < κ) (hL : 0 < L)
    (φ : Fin (m^2) → ContactWorld → ℝ) (c : ContactWorld)
    (hSupp : ∀ i x, x ∉ Metric.closedBall c (L:ℝ) → φ i x = 0)
    (hUnit : ∀ i, ∫ x, φ i x ∂ν = 1)
    (hLens : ∀ᵐ z : ContactWorld × ContactWorld ∂(ν.prod ν),
      0 < dist z.1 z.2 ∧
        (∀ r : ℝ, volume.real (Metric.closedBall z.1 r ∩ Metric.closedBall z.2 r) =
          if dist z.1 z.2 / 2 < r then
            4*Real.pi*r^3/3 - Real.pi*(dist z.1 z.2)*r^2 + Real.pi*(dist z.1 z.2)^3/12 else 0) ∧
        Integrable (fun w ↦ contactBallMask w z.1 * contactBallMask w z.2) contactBallMeasure)
    (hInt : ∀ i j, Integrable
      (fun z : (ℝ × ContactWorld) × (ContactWorld × ContactWorld) ↦
        (φ i z.2.1 * contactBallMask z.1 z.2.1) * (φ j z.2.2 * contactBallMask z.1 z.2.2))
      (contactBallMeasure.prod (ν.prod ν)))
    (entry : StripLookup (m^2)) (strips : List (PressureStrip (m^2)))
    (D : ℕ) (words : Fin (m^2) → BitVec b) (opt : Fin (m^2) → ℝ)
    (δ u rad width entryMax : ℚ)
    (hE : EnclosesStrips (halfspaceS ν κ φ) entry)
    (hSym : ∀ i j, halfspaceS ν κ φ i j = halfspaceS ν κ φ j i)
    (hB : ∀ i j, halfspaceS ν κ φ i j ≤ (entryMax:ℝ))
    (ho : ∀ i, 0 ≤ opt i)
    (hg : ∀ i, 0 ≤ matrixSlack (halfspaceS ν κ φ) (fun j ↦ (wordGap D (words j):ℝ)) opt i)
    (hc : ∀ i, opt i * matrixSlack (halfspaceS ν κ φ) (fun j ↦ (wordGap D (words j):ℝ)) opt i = 0)
    (hBudget : stripBudgetOK strips (48*L/κ) δ u rad width = true) :
    let A := stripBadSet entry strips D δ u words
    let out := stripReport strips (48*L/κ) δ u rad entryMax
    (∀ counts : Fin 3 → Fin m,
      (∑ i, countRowOpcode .gapRead (rowTrialProgram strips.length (counts i).val)) ≤ 3*(2*m-1)) ∧
    (A.Nonempty → 2/3 ≤ rowSearchReject A m) ∧
    (A = ∅ → rowSearchReject A m = 0 ∧
      (∀ measured, measuredStripReport entry strips D words measured (48*L/κ) δ u rad width entryMax = some out) ∧
      (out.1.1:ℝ) ≤ (∑ i, opt i) ∧ (∑ i, opt i) ≤ (out.1.2:ℝ) ∧
      out.1.2 - out.1.1 ≤ width ∧
      (out.2.1:ℝ) ≤ matrixObjective (halfspaceS ν κ φ) (fun j ↦ (wordGap D (words j):ℝ)) opt ∧
      matrixObjective (halfspaceS ν κ φ) (fun j ↦ (wordGap D (words j):ℝ)) opt ≤ (out.2.2:ℝ)) := by
  have hκR : 0 < (κ:ℝ) := by exact_mod_cast hκ
  have hLR : 0 < (L:ℝ) := by exact_mod_cast hL
  have hKer : ∀ᵐ z : ContactWorld × ContactWorld ∂(ν.prod ν),
      (∫ w, contactBallMask w z.1*contactBallMask w z.2 ∂contactBallMeasure) =
        Real.pi / dist z.1 z.2 := by
    filter_upwards [hLens] with z hz
    exact ball_kernel_from_lens z.1 z.2 hz.1 hz.2.1 hz.2.2
  have hC : ∀ z : Fin (m^2) → ℝ, (∑ i, z i)^2 ≤
      ((48*L/κ:ℚ):ℝ)*matrixPairing (halfspaceS ν κ φ) z z := by
    push_cast
    exact ball_halfspace_capacity ν κ hκR φ c L hLR hSupp hUnit hKer hInt
  have hP : 0 < ((48*L/κ:ℚ):ℝ) := by
    have hP : 0 < (48*L/κ:ℚ) := by positivity
    exact_mod_cast hP
  have hPSD (z : Fin (m^2) → ℝ) : 0 ≤ matrixPairing (halfspaceS ν κ φ) z z :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hC z)) hP
  have hR := rowSearchReject_guarantee m hm (stripBadSet entry strips D δ u words)
  refine ⟨rowBatch_reads m (by omega) strips.length, hR.2, fun hA ↦ ⟨hR.1 hA, ?_, ?_⟩⟩
  · intro measured
    apply (measuredStripReport_accepts entry strips D words measured (48*L/κ) δ u rad width entryMax hBudget).mpr
    simp [hA]
  · exact stripReport_sound _ entry strips D words opt (48*L/κ) δ u rad width entryMax
      hE hSym hPSD hC hB ho hg hc hBudget hA

private def exampleStrip : PressureStrip 4 := entireStrip 4 1
private def exampleEntries : StripLookup 4 := fun _ _ ↦ (2, 2)

#guard !(stripRowBad exampleEntries [exampleStrip] 1 0 0 3 (254 : BitVec 8))
#guard stripRowBad exampleEntries [exampleStrip] 1 0 0 3 (253 : BitVec 8)
#guard countRowOpcode .gapRead (rowTrialProgram 1 2) = 5
#guard countRowOpcode .stripLookup (rowTrialProgram 3 2) = 15

run_cmd
  for decl in [``featureMatrix_energy, ``featureMatrix_capacity, ``panelBallMass_one,
      ``overlap_radial_integral, ``lens_cap_polynomial, ``ball_kernel_from_lens, ``panel_feature_assembly, ``halfspace_feature_capacity,
      ``contactRadius_tail, ``contactBallSlab_mass, ``ballMask_panel, ``ball_halfspace_capacity,
      ``average_grover_sine, ``rowTrialReject_bound, ``rowSearchReject_guarantee,
      ``strip_cell_count, ``stripsMass_eq, ``sumStripRow_encloses, ``stripsPressure_nonneg,
      ``stripRow_sound, ``rowTrialProgram_cost, ``rowTrialProgram_length, ``rowTrialProgram_compiles, ``row_phase_basis, ``rowBatch_reads,
      ``stripReport_sound, ``measuredStripReport_accepts, ``generateUniformPressure_reads, ``generateUniformPressure_error,
      ``dense_kkt_stability, ``checked_pressure_distance, ``denseGap_residual,
      ``dense_pressure_encoding_lower, ``dense_checked_witness_bits,
      ``generated_template_pass, ``complete_ball_certificate] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

#print axioms complete_ball_certificate
#print axioms generated_template_pass
#print axioms dense_checked_witness_bits

end QuantumScientificComputingTests.ContactCompressedCertificateRegression
