module

import QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact
import QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open Real
open QuantumScientificComputing.WetDryQuantumInverseScale
open QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact
open QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch

example {n τ : ℝ} {m : ℕ} (hn : 0 < n) (hτ : 1 ≤ τ)
    (hm : 8 * (m : ℝ) ≤ n) :
    (4/(201*τ)) * (∑ r ∈ Finset.range m, 1/((r : ℝ)+1)) ≤
      ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range (r+1),
        n^2 * endpointWeight n (r+1) / (1/16 + τ*eigenvalue n (r+1) (s+1)) :=
  wedge_resolvent_sum hn hτ hm

example (n bits precompute perRound verify oracle q : ℕ)
    (J₀ J₁ baseline gap δ : ℝ)
    (hn : 32 ≤ n) (hδ : 0 ≤ δ) (hgap : 2*δ < J₀-J₁)
    (hbits : 1/(2 : ℝ)^bits ≤ δ/4)
    (hb : |baseline-J₀| ≤ δ/4) (hg : |gap-(J₀-J₁)| ≤ δ/4)
    (classical : n ≤ 4*q) :
    let outputs := roundedOutputs bits baseline gap
    let ω := arcsin (1 / √(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    |outputs.1-J₀| ≤ δ ∧ |outputs.2-J₁| ≤ δ ∧
      2/3 ≤ (grover ω rounds).1^2 ∧
      (rawQueries rounds : ℝ) ≤ 2*√(n : ℝ)+1 ∧
      (4 * totalWork rounds precompute perRound verify oracle < n →
        totalWork rounds precompute perRound verify oracle < q) :=
  rounded_readout_cost_separation n bits precompute perRound verify oracle q
    J₀ J₁ baseline gap δ hn hδ hgap hbits hb hg classical

example (n k : ℕ) (a f y J₀ J₁ kernel : ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hk : kernel ≤ 8192) (hf : 1/16 ≤ f)
    (hmodal : 64*(a-kernel) ≤ 112 * (n : ℝ)^2 * green n + 28)
    (hH : (∑ r ∈ Finset.range n, 1/((r : ℝ)+1)) ≤ (k : ℝ)+1)
    (hy : (16+64*a)*y = 16*f) (hj : J₁ = J₀-(64/16)*f*y) :
    2 * (1 / (2^24 * ((k : ℝ)+2))) < J₀-J₁ :=
  fixed_cubic_gap n k a f y J₀ J₁ kernel hn ha hk hf hmodal hH hy hj

example {E : Type*} {Row Addr S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq Row] [Fintype Row] [Fintype S]
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ) (b d x : E)
    (left right : Addr → Row) (trees : S → QueryTree Addr) (weight : S → ℝ)
    (k bits precompute perRound verify oracle q : ℕ) (kernel baseline gap : ℝ)
    (inverse : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (solve : base x + ((64 : ℝ)/16 * contact x) • d = b)
    (hn : 32 ≤ Fintype.card Row)
    (ha : 0 ≤ contact (inv d)) (hk : kernel ≤ 8192) (hf : 1/16 ≤ contact (inv b))
    (hmodal : 64*(contact (inv d)-kernel) ≤
      112 * (Fintype.card Row : ℝ)^2 * CylinderContact.green (Fintype.card Row) + 28)
    (hH : (∑ r ∈ Finset.range (Fintype.card Row), 1/((r : ℝ)+1)) ≤ (k : ℝ)+1)
    (hbits : 1/(2 : ℝ)^bits ≤ (1 / (2^24 * ((k : ℝ)+2)))/4)
    (hb : |baseline-observe (inv b)| ≤ (1 / (2^24 * ((k : ℝ)+2)))/4)
    (hg : |gap-(observe (inv b)-observe x)| ≤ (1 / (2^24 * ((k : ℝ)+2)))/4)
    (depth : ∀ s, (trees s).depth ≤ q)
    (nonneg : ∀ s, 0 ≤ weight s) (total : ∑ s, weight s = 1)
    (empty : QueryTree.acceptance (fun a => ({left a, right a} : Finset Row)) trees weight none ≤ 1/3)
    (hit : ∀ m, 2/3 ≤ QueryTree.acceptance (fun a => ({left a, right a} : Finset Row)) trees weight (some m)) :
    let n := Fintype.card Row
    let δ : ℝ := 1/(2^24*((k : ℝ)+2))
    let ω := arcsin (1 / √(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    let outputs := roundedOutputs bits baseline gap
    |outputs.1-observe (inv b)| ≤ δ ∧ |outputs.2-observe x| ≤ δ ∧
    2/3 ≤ (grover ω rounds).1^2 ∧
    (rawQueries rounds : ℝ) ≤ 2*√(n : ℝ)+1 ∧
    ((precompute : ℝ) + √(n : ℝ)*perRound + verify + (2*√(n : ℝ)+1)*oracle < (n : ℝ)/4 →
      totalWork rounds precompute perRound verify oracle < q) :=
  fixed_cubic_search_of_solve base inv contact observe b d x left right trees weight
    k bits precompute perRound verify oracle q kernel baseline gap inverse reciprocal solve hn
    ha hk hf hmodal hH hbits hb hg depth nonneg total empty hit

example : |truncate 5 (1/3 : ℝ) - 1/3| ≤ 1/32 := by
  convert truncate_error 5 (1/3 : ℝ) using 1
  norm_num

example : green 32 ≤ 3/(32 : ℝ)^2 * ∑ r ∈ Finset.range 32, 1/((r : ℝ)+1) := by
  exact green_upper (by decide)

#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact.green_upper
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.CylinderContact.wedge_resolvent_sum
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch.schurEntry_error
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch.elimination_precision
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch.rounded_readout_cost_separation
#print axioms QuantumScientificComputing.WetDryQuantumInverseScale.RoundedSearch.fixed_cubic_search_of_solve
