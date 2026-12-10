module

import QuantumScientificComputing.WetDryQuantumInverseScale.GridPhysical
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Real
open scoped BigOperators
open QuantumScientificComputing.WetDryQuantumInverseScale
open QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle
open QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch
open QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace

example {n : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (m : ZMod n)
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (pot : E → Vertex n → ℝ) (b d x : E)
    (odd : ∀ v, GridOracle.Odd (pot v)) (injective : Function.Injective pair)
    (hcontact : ∀ v, contact v = contactGradient m (pot v))
    (hdir : ∀ v, pair d v = contact v)
    (weak : ∀ v, pair (base x) v + 64 *
      (bilinear (some m) (pot x) (pot v) - bilinear none (pot x) (pot v)) = pair b v)
    (inverse : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (kernel M : ℝ) (k bits depth q : ℕ) (dyadic : n = 2^k) (pivot : ℕ → I) (domain : Finset I)
    (initial : Entries I) (i₀ j₀ i₁ j₁ : I)
    (ha : 0 ≤ contact (inv d)) (hk : kernel ≤ 8192) (hf : 1/16 ≤ contact (inv b))
    (hmodal : 64*(contact (inv d)-kernel) ≤ 112*(n : ℝ)^2 * CylinderContact.green n + 28)
    (hM : 1 ≤ M)
    (hpivots : ∀ t < depth, pivot t ∈ live pivot domain t ∧
      1 ≤ exactTrace pivot initial t (pivot t) (pivot t))
    (hbound : ∀ t < depth, ∀ i j, i ∈ live pivot domain t → j ∈ live pivot domain t →
      |exactTrace pivot initial t i j| ≤ M)
    (hi₀ : i₀ ∈ live pivot domain depth) (hj₀ : j₀ ∈ live pivot domain depth)
    (hi₁ : i₁ ∈ live pivot domain depth) (hj₁ : j₁ ∈ live pivot domain depth)
    (hbaseline : exactTrace pivot initial depth i₀ j₀ = observe (inv b))
    (hgap : exactTrace pivot initial depth i₁ j₁ = observe (inv b)-observe x)
    (hbits : (growth M)^depth/(2 : ℝ)^bits ≤ (1/(2^24*((k : ℝ)+2)))/4)
    (trees : S → QueryTree (Edge n)) (weight : S → ℝ)
    (hquery : ∀ s, (trees s).depth ≤ q) (nonneg : ∀ s, 0 ≤ weight s)
    (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance exposedRows trees weight none ≤ 1/3)
    (hit : ∀ r, 2/3 ≤ QueryTree.acceptance exposedRows trees weight (some r)) :
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let ω := arcsin (1/√(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    let out := roundedOutputs bits (fixedTrace bits pivot initial depth i₀ j₀)
      (fixedTrace bits pivot initial depth i₁ j₁)
    |out.1-observe (inv b)| ≤ δ ∧ |out.2-observe x| ≤ δ ∧
    ¬ out.1 < (observe (inv b)+observe x)/2 ∧ out.2 < (observe (inv b)+observe x)/2 ∧
    2/3 ≤ (rowExecution (some m) rounds ((rowEncoding dyadic).symm (rowEncoding dyadic m)))^2 ∧
    (searchTrace k rounds).count .rawXor < q ∧
    (searchTrace k rounds).length = k+rounds*(4+2*k)+2 :=
  dyadic_grid_readout hn m base inv contact observe pair pot b d x odd injective hcontact
    hdir weak inverse reciprocal kernel M k bits depth q dyadic pivot domain initial i₀ j₀ i₁ j₁
    ha hk hf hmodal hM hpivots hbound hi₀ hj₀ hi₁ hj₁ hbaseline hgap hbits
    trees weight hquery nonneg total empty hit

example (m : ZMod 256) :
    rawWord (some m) (candidate m) 0 = true := by
  rw [candidate_bit (by decide : 32 ≤ 256)]
  simp

example : (searchTrace 8 10).count .rawXor = 21 := by
  rw [searchTrace_raw_count]

example : (blockInstructions 6 6).length = 144 := by
  rw [blockInstructions_length]

#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle.grid_weak_solve
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace.fixedTrace_error
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle.raw_search_certificate
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle.dyadic_grid_readout
