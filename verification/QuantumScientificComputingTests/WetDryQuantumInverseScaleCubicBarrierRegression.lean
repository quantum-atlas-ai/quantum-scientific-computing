module

import QuantumScientificComputing.WetDryQuantumInverseScale.CubicBarrier
import Lean.Util.CollectAxioms
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.WetDryQuantumInverseScale
open QuantumScientificComputing.WetDryQuantumInverseScale.CubicBarrier

-- Mirror antisymmetry zeroes the center column and gives the weight-1/16 bridge on both slots.
example : ¬ MirrorOdd 3 1 (-3) 0 0 := by
  intro h
  have := (center_column_zero h).1
  norm_num at this

example : starEnergy 4 3 0 (-3) 0 0 2 0 (-2) 0 0 =
    (1 / 16 : ℝ) * (4 * (3 - (-3))) * (4 * (2 - (-2))) := by
  rw [star_energy_of_mirror_odd 4 3 2 0 0 0 0 0 0 (-3) (-2)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩]

-- The contact order with `a = 1`, `f = 1`, `τ = 64` gives `ΔJ = 64/80 = 0.8 = (1) · 64/(64 + 16)`.
example : (64 : ℝ) * 1 ^ 2 / (16 + 64 * 1) = (1 ^ 2 / 1) * (64 / (64 + 16 / 1)) := by
  exact gap_contact_order 64 1 1 (by norm_num) (by norm_num)

-- An edge query covering two rows needs at least n/4 queries; a binary oracle needs n/2.
example {ι σ : Type} [Fintype σ] (m q : ℕ)
    (targets : ι → Finset (Fin (4 * m))) (trees : σ → QueryTree ι) (weight : σ → ℝ)
    (hc : ∀ a, (targets a).card ≤ 2) (hd : ∀ s, (trees s).depth ≤ q)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (hempty : QueryTree.acceptance targets trees weight none ≤ 1 / 3)
    (hmark : ∀ j, 2 / 3 ≤ QueryTree.acceptance targets trees weight (some j)) :
    m ≤ q := by
  have h := cubic_classical_queries (Fin (4 * m)) targets trees weight q hc hd hw hsum hempty hmark
  rw [Fintype.card_fin] at h
  omega

example : (256 : ℕ) / 4 = 64 ∧ (256 : ℕ) / 2 = 128 := by decide

-- The `n / 4` bound follows from any `n / 2` budget on grids of at least four rows.
example : (256 : ℕ) / 4 ≤ 128 := cubic_vs_binary 256 128 (by decide) (by decide)

-- The midpoint used by `search_reduction` rejects the lower readout and accepts the upper one.
example : ¬ (2 : ℝ) < (2 + 1) / 2 ∧ (1 : ℝ) < (2 + 1) / 2 := by
  constructor <;> norm_num

run_cmd
  for decl in [``center_column_zero, ``star_energy_of_mirror_odd, ``cubic_rank_one_gap,
      ``gap_contact_order, ``cubic_gap_contact_order, ``cubic_classical_queries,
      ``binary_classical_queries, ``cubic_vs_binary, ``search_reduction,
      ``search_reduction_of_contact_order] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
