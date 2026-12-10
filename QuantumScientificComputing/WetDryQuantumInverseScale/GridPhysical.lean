module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GridGrover
public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurTrace
public import Mathlib.Data.BitVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

The physical weak solve, public elimination trace and paid raw search use the
same periodic strip and the same accuracy target.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle

open Real RoundedSearch SchurTrace
open scoped BigOperators

noncomputable section

/-- Testing the actual perturbed lattice weak equation on odd potentials
    yields the rank-one equation; there is no supplied rank-one premise. -/
theorem grid_weak_solve {n : ℕ} [NeZero n] {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (hn : 32 ≤ n) (m : ZMod n)
    (base : E →ₗ[ℝ] E) (contact : E →ₗ[ℝ] ℝ)
    (pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (pot : E → Vertex n → ℝ) (b d x : E)
    (odd : ∀ v, Odd (pot v)) (injective : Function.Injective pair)
    (hcontact : ∀ v, contact v = contactGradient m (pot v))
    (hdir : ∀ v, pair d v = contact v)
    (weak : ∀ v, pair (base x) v + 64 *
      (bilinear (some m) (pot x) (pot v) - bilinear none (pot x) (pot v)) = pair b v) :
    base x + ((64 : ℝ)/16 * contact x) • d = b := by
  apply injective
  apply LinearMap.ext
  intro v
  have hu := weak v
  rw [bilinear_contact hn m _ _ (odd x) (odd v), ← hcontact x, ← hcontact v] at hu
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hdir]
  linear_combination hu

/-- Public output records are rounded by the actual pivot trace. Both selected
    cells must survive the prescribed merge, and record values stay linked to
    the exact lattice solve. The emitted circuit has a uniform row-independent
    oracle schedule and uses fewer raw queries than the classical lower bound. -/
theorem grid_readout_certificate {n : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (m : ZMod n)
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (pot : E → Vertex n → ℝ) (b d x : E)
    (odd : ∀ v, Odd (pot v)) (injective : Function.Injective pair)
    (hcontact : ∀ v, contact v = contactGradient m (pot v))
    (hdir : ∀ v, pair d v = contact v)
    (weak : ∀ v, pair (base x) v + 64 *
      (bilinear (some m) (pot x) (pot v) - bilinear none (pot x) (pot v)) = pair b v)
    (inverse : Function.LeftInverse inv base)
    (reciprocal : observe (inv d) = contact (inv b))
    (kernel M : ℝ) (k bits depth q : ℕ) (pivot : ℕ → I) (domain : Finset I)
    (initial : Entries I) (i₀ j₀ i₁ j₁ : I)
    (ha : 0 ≤ contact (inv d)) (hk : kernel ≤ 8192) (hf : 1/16 ≤ contact (inv b))
    (hmodal : 64*(contact (inv d)-kernel) ≤ 112*(n : ℝ)^2 * CylinderContact.green n + 28)
    (hH : (∑ r ∈ Finset.range n, 1/((r : ℝ)+1)) ≤ (k : ℝ)+1)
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
    2/3 ≤ (rowExecution (some m) rounds m)^2 ∧
    (searchTrace k rounds).count .rawXor < q ∧
    (searchTrace k rounds).length = k+rounds*(4+2*k)+2 := by
  let δ : ℝ := 1/(2^24*((k : ℝ)+2))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ/4 ≤ 1/2 := by
    have hk' : 0 ≤ (k : ℝ) := by positivity
    have hden : 0 < (2 : ℝ)^24*((k : ℝ)+2) := by positivity
    have h : δ ≤ 1 := (div_le_iff₀ hden).2 (by norm_num; linarith)
    linarith
  have hgrowth : 1 ≤ (growth M)^depth := by
    apply one_le_pow₀
    change 1 ≤ 2+3*(M+1)+2*(M+1)^2
    nlinarith only [hM, sq_nonneg (M+1)]
  have hround : 1/(2 : ℝ)^bits ≤ δ/4 :=
    (div_le_div_of_nonneg_right hgrowth (by positivity)).trans hbits
  have hbnd := fixedTrace_error bits depth pivot domain initial M hM hpivots hbound
    (hbits.trans hδ') depth le_rfl
  have h₀ := (hbnd i₀ j₀ hi₀ hj₀).trans hbits
  have h₁ := (hbnd i₁ j₁ hi₁ hj₁).trans hbits
  rw [hbaseline] at h₀
  rw [hgap] at h₁
  have ⟨hout₀,hout₁⟩ := roundedOutputs_error bits (observe (inv b)) (observe x)
    (fixedTrace bits pivot initial depth i₀ j₀) (fixedTrace bits pivot initial depth i₁ j₁)
    δ hδ hround h₀ h₁
  have h32 : 32 ≤ n := by omega
  have hsolve := grid_weak_solve h32 m base contact pair pot b d x
    odd injective hcontact hdir weak
  obtain ⟨hy,hj⟩ := CubicReadout.rank_one_equations base inv contact observe b d x
    64 inverse reciprocal hsolve
  have hgap' := fixed_cubic_gap n k _ _ _ _ _ kernel (by omega) ha hk hf hmodal hH hy hj
  obtain ⟨hc,hsep⟩ := grid_search_vs_classical hn k q trees weight hquery nonneg total empty hit
  exact ⟨hout₀, hout₁, (midpoint_decision hgap').1 hout₀,
    (midpoint_decision hgap').2 hout₁, hc m, hsep, searchTrace_length _ _⟩

/-- The actual finite modular row addresses fit exactly in the binary row register. -/
def rowEncoding {n k : ℕ} [NeZero n] (h : n = 2^k) : ZMod n ≃ BitVec k := by
  subst n
  exact (ZMod.finEquiv (2^k)).symm.toEquiv.trans BitVec.equivFin.symm.toEquiv

/-- Doubling the resolution adds at most one to the actual finite harmonic sum. -/
theorem dyadic_harmonic_upper (k : ℕ) :
    (∑ r ∈ Finset.range (2^k), 1/((r : ℝ)+1)) ≤ (k : ℝ)+1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have hpos : (0 : ℝ) < ((2^k : ℕ) : ℝ) := by positivity
    have htail : (∑ r ∈ Finset.range (2^k), 1/((((2^k : ℕ)+r : ℕ) : ℝ)+1)) ≤ 1 := by
      calc
        _ ≤ ∑ _r ∈ Finset.range (2^k), 1/((2^k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact div_le_div_of_nonneg_left zero_le_one hpos (by
            push_cast
            linarith [show 0 ≤ (r : ℝ) by positivity])
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    push_cast
    push_cast at htail
    linarith only [ih, htail]

/-- The raw search and error window on a genuine dyadic row register. -/
theorem dyadic_grid_readout {n : ℕ} [NeZero n] {E I : Type*} {S : Type}
    [AddCommGroup E] [Module ℝ E] [DecidableEq I] [Fintype S]
    (hn : 256 ≤ n) (m : ZMod n)
    (base inv : E →ₗ[ℝ] E) (contact observe : E →ₗ[ℝ] ℝ)
    (pair : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (pot : E → Vertex n → ℝ) (b d x : E)
    (odd : ∀ v, Odd (pot v)) (injective : Function.Injective pair)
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
    (searchTrace k rounds).length = k+rounds*(4+2*k)+2 := by
  have hH : (∑ r ∈ Finset.range n, 1/((r : ℝ)+1)) ≤ (k : ℝ)+1 := by
    rw [dyadic]
    exact dyadic_harmonic_upper k
  simpa only [Equiv.symm_apply_apply] using
    grid_readout_certificate hn m base inv contact observe pair pot b d x odd injective
      hcontact hdir weak inverse reciprocal kernel M k bits depth q pivot domain initial
      i₀ j₀ i₁ j₁ ha hk hf hmodal hH hM hpivots hbound hi₀ hj₀ hi₁ hj₁ hbaseline hgap
      hbits trees weight hquery nonneg total empty hit

end

end QuantumScientificComputing.WetDryQuantumInverseScale.GridOracle
