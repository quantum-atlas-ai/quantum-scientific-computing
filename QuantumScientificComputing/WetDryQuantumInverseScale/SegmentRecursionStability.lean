module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRotationStability

/-!

The actual public recursion preserves a stratified boundary invariant.
The index is its dependence depth: doubling has a translation and one
merge, and the odd leaf needs at most one additional merge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRecursionStability

open PublicStripGenerator
open PublicSegmentSeed (Mode)
open PublicSegmentSchedule (width)
open SegmentGenerator (Table)
open ModalFinalStability (chain_eq)

/-- The local proof obligations for a boundary invariant. A level records
    the worst error accumulated along a dependency path. Two independent
    inputs to a merge may use the same level. -/
structure BoundarySteps (k : ℕ) (m : Mode k) (valid : ℕ → Segment k → Prop) : Prop where
  weaken : ∀ {d e a}, d ≤ e → valid d a → valid e a
  leaf : ∀ x, ∃ a, (leafSegment k m x).value = some a ∧ valid 0 a
  translate : ∀ d a, valid d a →
    ∃ b, (PublicStripGenerator.translate k m a).value = some b ∧ valid (d+1) b
  connect : ∀ d a b, valid d a → valid d b →
    ∃ c, (PublicStripGenerator.connect k m a b).value = some c ∧ valid (d+1) c

theorem double_stable {k : ℕ} {m : Mode k} {valid : ℕ → Segment k → Prop}
    (h : BoundarySteps k m valid) (d : ℕ) (a : Segment k) (ha : valid d a) :
    ∃ grown, (double k m a).value = some grown ∧ valid (d+2) grown := by
  obtain ⟨b,hb,hbv⟩ := h.translate d a ha
  obtain ⟨out,ho,hv⟩ := h.connect (d+1) a b (h.weaken (Nat.le_succ _) ha) hbv
  refine ⟨out,?_,hv⟩
  unfold double
  rwa [chain_eq _ _ _ hb]

/-- The real half-length recursion uses at most three additional levels
    per descent, including the checked connection of the odd last block. -/
theorem uniform_stable {k : ℕ} {m : Mode k} {valid : ℕ → Segment k → Prop}
    (h : BoundarySteps k m valid) (x : ZMod (2^k)) (fuel b : ℕ)
    (hb : 0 < b) (hcap : b ≤ 2^fuel) :
    ∃ out, (uniform k m x fuel b).value = some out ∧ valid (3*fuel) out := by
  induction fuel generalizing b with
  | zero =>
    have he : b=1 := by
      have h₁ : b ≤ 1 := by simpa only [pow_zero] using hcap
      omega
    obtain ⟨a,ha,hav⟩ := h.leaf x
    exact ⟨a,by simpa only [uniform,ite_eq_left he] using ha,hav⟩
  | succ f ih =>
    by_cases hunit : b ≤ 1
    · have he : b=1 := by omega
      obtain ⟨a,ha,hav⟩ := h.leaf x
      exact ⟨a,by simpa only [uniform,ite_eq_left hunit,ite_eq_left he] using ha,
        h.weaken (Nat.zero_le _) hav⟩
    · have hhalf : b/2 ≤ 2^f := by
        rw [pow_succ] at hcap
        omega
      obtain ⟨a,ha,hav⟩ := ih (b/2) (by omega) hhalf
      obtain ⟨grown,hg,hgv⟩ := double_stable h (3*f) a hav
      by_cases he : b%2=0
      · refine ⟨grown,?_,h.weaken (by omega) hgv⟩
        rw [uniform,ite_eq_right hunit,chain_eq _ _ _ ha,chain_eq _ _ _ hg,ite_eq_left he]
      · obtain ⟨b',hb',hbv⟩ := h.leaf (grown.first+(grown.length : ℕ))
        obtain ⟨out,ho,hov⟩ := h.connect (3*f+2) grown b' hgv (h.weaken (Nat.zero_le _) hbv)
        refine ⟨out,?_,h.weaken (by omega) hov⟩
        rwa [uniform,ite_eq_right hunit,chain_eq _ _ _ ha,chain_eq _ _ _ hg,ite_eq_right he,
          chain_eq _ _ _ hb']

/-- The quadrant's two explicit boundary leaves add at most two merge
    levels beyond the homogeneous interior. -/
theorem quadrant_stable {k : ℕ} {m : Mode k} {valid : ℕ → Segment k → Prop}
    (h : BoundarySteps k m valid) (x : ZMod (2^k)) :
    ∃ out, (quadrant k m x).value = some out ∧ valid (3*k+2) out := by
  obtain ⟨a,ha,hav⟩ := h.leaf x
  obtain ⟨b,hb,hbv⟩ := h.leaf (x+(2^(k-2)-8 : ℕ))
  by_cases ht : 2^(k-5) ≤ 2
  · obtain ⟨out,ho,hov⟩ := h.connect 0 a b hav hbv
    refine ⟨out,?_,h.weaken (by omega) hov⟩
    rwa [quadrant,chain_eq _ _ _ ha,chain_eq _ _ _ hb,ite_eq_left ht]
  · have hpow : 2^(k-5) ≤ (2 : ℕ)^k :=
      Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le _ _)
    obtain ⟨mid,hm,hmv⟩ := uniform_stable h (x+8) k (2^(k-5)-2) (by omega) (by omega)
    obtain ⟨am,ham,hamv⟩ := h.connect (3*k) a mid (h.weaken (Nat.zero_le _) hav) hmv
    obtain ⟨out,ho,hov⟩ := h.connect (3*k+1) am b hamv (h.weaken (Nat.zero_le _) hbv)
    refine ⟨out,?_,hov⟩
    rwa [quadrant,chain_eq _ _ _ ha,chain_eq _ _ _ hb,ite_eq_right ht,
      chain_eq _ _ _ hm,chain_eq _ _ _ ham]

/-- All four quadrants and the joins execute with a bound independent of
    the number of represented columns. The supplied finalization rule is
    used only on the joined boundary record. -/
theorem solve_stable {k : ℕ} {m : Mode k} {valid : ℕ → Segment k → Prop}
    (h : BoundarySteps k m valid) (outValid : Table (width k) 15 → Prop)
    (finish : ∀ a, valid (3*k+4) a →
      ∃ out, (finishSegment k m a).value = some out ∧ outValid out) :
    ∃ out, (solveMode k m).value = some out ∧ outValid out := by
  let l : ℕ := 2^(k-2)
  obtain ⟨a,ha,hav⟩ := quadrant_stable h 0
  obtain ⟨b,hb,hbv⟩ := quadrant_stable h (l : ℕ)
  obtain ⟨c,hc,hcv⟩ := quadrant_stable h (2*l : ℕ)
  obtain ⟨d,hd,hdv⟩ := quadrant_stable h (3*l : ℕ)
  obtain ⟨ab,hab,habv⟩ := h.connect (3*k+2) a b hav hbv
  obtain ⟨cd,hcd,hcdv⟩ := h.connect (3*k+2) c d hcv hdv
  obtain ⟨all,hall,hallv⟩ := h.connect (3*k+3) ab cd habv hcdv
  obtain ⟨out,ho,hov⟩ := finish all hallv
  refine ⟨out,?_,hov⟩
  dsimp only [solveMode]
  rwa [chain_eq _ _ _ ha,chain_eq _ _ _ hb,chain_eq _ _ _ hc,chain_eq _ _ _ hd,
    chain_eq _ _ _ hab,chain_eq _ _ _ hcd,chain_eq _ _ _ hall]

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRecursionStability
