module

public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalCoercivity
public import QuantumScientificComputing.WetDryQuantumInverseScale.PhysicalStencil

/-!

The actual cubic stencil can cross an open cut only through its three
ports on each side. On the periodic grid there is also the closing seam.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.CyclicStencilCut

open ModalCoercivity

noncomputable section

/-- An interior address cannot see an exterior address across either
    edge of its interval, including across the periodic seam. -/
theorem interior_exterior {n : ℕ} [NeZero n] (j : ZMod n) (first last a b : ℕ)
    (h₀ : first+3 ≤ a) (h₁ : a+3 < last) (h₂ : last ≤ n)
    (hb : b < n) (he : b < first ∨ last ≤ b) :
    matrix j (a : ZMod n) (b : ZMod n) = 0 ∧
      matrix j (b : ZMod n) (a : ZMod n) = 0 := by
  suffices h : matrix j (a : ZMod n) (b : ZMod n) = 0 from
    ⟨h,(matrix_symmetric j _ _).trans h⟩
  have ha : a < n := by omega
  have hne : (a : ZMod n) ≠ (b : ZMod n) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at hv
    omega
  unfold matrix
  split
  · rfl
  · apply PhysicalStencil.entry_zero
    intro d hd h
    have hd' := abs_le.mp hd
    have hslo : 0 ≤ (a : ℤ)+d := by omega
    have hshi : (a : ℤ)+d < (n : ℤ) := by omega
    have hc : (a : ZMod n)+(d : ZMod n) = ((a : ℤ)+d : ℤ) := by push_cast; rfl
    rw [hc] at h
    have hv := congrArg (fun x : ZMod n => (x.val : ℤ)) h
    change ((↑((↑((a : ℤ)+d) : ZMod n).val) : ℤ)) = ↑((b : ZMod n).val) at hv
    rw [ZMod.val_intCast,ZMod.val_natCast_of_lt hb,Int.emod_eq_of_lt hslo hshi] at hv
    omega

/-- A cell more than three steps from each endpoint vanishes in the
    original gauged matrix. This excludes both possible periodic paths. -/
theorem zero_across {n : ℕ} [NeZero n] (j : ZMod n) (a b : ℕ)
    (hb : b < n) (hgap : a+3 < b) (hwrap : b+3 < n+a) :
    matrix j (a : ZMod n) (b : ZMod n) = 0 ∧ matrix j (b : ZMod n) (a : ZMod n) = 0 := by
  suffices h : matrix j (a : ZMod n) (b : ZMod n) = 0 from
    ⟨h,(matrix_symmetric j _ _).trans h⟩
  have ha : a < n := by omega
  have hne : (a : ZMod n) ≠ (b : ZMod n) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at hv
    omega
  unfold matrix
  split
  · rfl
  · apply PhysicalStencil.entry_zero
    intro d hd h
    have hd' := abs_le.mp hd
    let z : ℤ := (a : ℤ)+d
    have hc : (a : ZMod n)+(d : ZMod n) = (z : ZMod n) := by simp [z]
    rw [hc] at h
    have hv := congrArg (fun x : ZMod n => (x.val : ℤ)) h
    change ((↑((z : ZMod n).val) : ℤ)) = ↑((b : ZMod n).val) at hv
    rw [ZMod.val_intCast,ZMod.val_natCast_of_lt hb] at hv
    by_cases hz : 0 ≤ z
    · have hzn : z < (n : ℤ) := by dsimp [z]; omega
      rw [Int.emod_eq_of_lt hz hzn] at hv
      dsimp [z] at hv
      omega
    · have hz₀ : 0 ≤ z+(n : ℤ) := by dsimp [z]; omega
      have hz₁ : z+(n : ℤ) < (n : ℤ) := by omega
      have he : (z+(n : ℤ)) % n = z % n := by simp
      rw [← he,Int.emod_eq_of_lt hz₀ hz₁] at hv
      dsimp [z] at hv
      omega

/-- Any nonzero coefficient across an ordered cut is in its three
    adjacent slots on both sides or in the three cyclic end slots. -/
theorem cross_mem_ports {n : ℕ} [NeZero n] (j : ZMod n) (cut a b : ℕ)
    (ha : a < cut) (hb : cut ≤ b) (hn : b < n)
    (h : matrix j (a : ZMod n) (b : ZMod n) ≠ 0) :
    (cut ≤ a+3 ∧ b < cut+3) ∨ (a < 3 ∧ n ≤ b+3) := by
  by_cases hnear : b ≤ a+3
  · exact Or.inl ⟨by omega,by omega⟩
  · by_cases hfar : b+3 < n+a
    · exact (h (zero_across j a b hn (by omega) hfar).1).elim
    · exact Or.inr ⟨by omega,by omega⟩

end

end QuantumScientificComputing.WetDryQuantumInverseScale.CyclicStencilCut
