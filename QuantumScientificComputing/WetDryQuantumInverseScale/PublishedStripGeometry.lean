module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicStripGenerator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!

Periodic strip geometry used by the procedural layout. The interiors
of the first and fourth quadrants are wet, and the two middle ones are
dry. Translation preserves the local stencil wherever these tags agree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublishedStripGeometry

open GridOracle PublicGridCoefficients SegmentInitialization CylinderFourier

/-- Express the public height directly in a column's nonwrapped address. -/
theorem height_address {n : ℕ} [NeZero n] (i : ℕ) (h₀ : 0 < i) (hi : i < n) :
    publicHeight ((i : ZMod n),0) =
      decide ((2 ≤ i ∧ i < n/4) ∨ (2 ≤ n-i ∧ n-i < n/4)) := by
  have hval : (i : ZMod n).val = i := ZMod.val_natCast_of_lt hi
  have hn : (i : ZMod n) ≠ 0 := by
    intro hz
    have hh := congrArg ZMod.val hz
    rw [hval,ZMod.val_zero] at hh
    omega
  let _ : NeZero (i : ZMod n) := ⟨hn⟩
  have hg := ZMod.val_neg_of_ne_zero (i : ZMod n)
  rw [hval] at hg
  simp only [publicHeight,hval,hg]

/-- The eight-column boundary blocks contain the changes of height.
    The interior, including a margin for all neighbours of a seam, is uniform. -/
theorem quadrant_height (L q i : ℕ) (hL : 16 ≤ L) (hq : q < 4)
    (hi : q*L+4 ≤ i) (hj : i+4 < (q+1)*L)
    [NeZero (4*L)] :
    publicHeight ((i : ZMod (4*L)),0) = decide (q=0 ∨ q=3) := by
  interval_cases q <;> have hn₀ : 0 < i := by omega
  all_goals have hn : i < 4*L := by omega
  all_goals rw [height_address i hn₀ hn]
  all_goals have hd : 4*L/4 = L := by omega
  all_goals rw [hd]
  all_goals
    rw [decide_eq_decide]
    omega

/-- Horizontal translation preserves the raw grid word whenever the two
    endpoint heights have not changed. -/
theorem horizontal_word_of_heights {n : ℕ} (x y : ZMod n)
    (h₀ : publicHeight (x,0) = publicHeight (y,0))
    (h₁ : publicHeight (x+1,0) = publicHeight (y+1,0)) :
    rawWord none (false,x,0) = rawWord none (false,y,0) := by
  simp [rawWord,head,height,h₀,h₁]

/-- The row-wise vertical word only reads the column height. -/
theorem vertical_word_of_height {n : ℕ} (x y : ZMod n)
    (h₀ : publicHeight (x,0) = publicHeight (y,0)) :
    rawWord none (true,x,0) = rawWord none (true,y,0) := by
  have h₁ : publicHeight (x,1) = publicHeight (y,1) := h₀
  simp [rawWord,head,height,h₀,h₁]

/-- Unweighted coefficients are invariant under cyclic translation. -/
theorem translate_band {n : ℕ} (x y t : ZMod n) :
    bandCoeff (x+t) (y+t) = bandCoeff x y := by
  have ha : x+t+1 = (x+1)+t := by ring
  have hb : x+t-1 = (x-1)+t := by ring
  simp only [bandCoeff,ha,hb,add_left_inj]

/-- A translated wet coefficient only checks the outgoing and incoming
    horizontal words and the single vertical word. -/
theorem translate_wet {n : ℕ} (x y t : ZMod n)
    (h₀ : numerator false (x+t) = numerator false x)
    (h₁ : numerator false ((x-1)+t) = numerator false (x-1))
    (hv : numerator true (x+t) = numerator true x) :
    wetCoeff (x+t) (y+t) = wetCoeff x y := by
  have ha : x+t+1 = (x+1)+t := by ring
  have hb : x+t-1 = (x-1)+t := by ring
  simp only [wetCoeff,ha,hb,h₀,h₁,hv,add_left_inj]

/-- If all three rows used by the stencil have matching edge words,
    all computed modal coefficients of the translated pair coincide. -/
theorem translate_cubic {n : ℕ} (x y t : ZMod n)
    (same : ∀ a : ZMod n, (a=x ∨ a=x+1 ∨ a=x-1) → ∀ b : ZMod n,
      wetCoeff (a+t) (b+t) = wetCoeff a b) :
    cubicCoeff (x+t) (y+t) = cubicCoeff x y := by
  have ha (u : ZMod n) : u+t+1 = (u+1)+t := by ring
  have hb (u : ZMod n) : u+t-1 = (u-1)+t := by ring
  simp only [cubicCoeff,ha,hb]
  simp only [same x (Or.inl rfl),same (x+1) (Or.inr (Or.inl rfl)),
    same (x-1) (Or.inr (Or.inr rfl))]

/-- Shifting the horizontal sample acts on the negative sine and cosine
    in exactly the order used by the paid channel rotation. -/
theorem translate_drive_pair (a x h : ℝ) :
    -a*Real.sin (x+h) = Real.cos h*(-a*Real.sin x)-Real.sin h*(a*Real.cos x) ∧
    a*Real.cos (x+h) = Real.cos h*(a*Real.cos x)+Real.sin h*(-a*Real.sin x) := by
  constructor
  · rw [Real.sin_add]
    ring
  · rw [Real.cos_add]
    ring


open PublicStripGenerator PublicSegmentSeed
open ModalRankReadout (chain_some)

/-- A generated leaf accounts for exactly its eight original columns. -/
theorem leaf_extent (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (a : Segment k)
    (h : (leafSegment k m x).value = some a) : a.first = x ∧ a.length = 8 := by
  dsimp only [leafSegment] at h
  cases ht : (leaf k m x).value with
  | none => simp [ht] at h
  | some tab =>
    have he : (⟨x,8,tab⟩ : Segment k) = a := by
      simpa only [ht,Option.map_some,Option.some.injEq] using h
    rw [← he]
    exact ⟨rfl,rfl⟩

/-- A join preserves the starting address and adds the two lengths. -/
theorem connect_extent (k : ℕ) (m : Mode k) (a b c : Segment k)
    (h : (connect k m a b).value = some c) :
    c.first = a.first ∧ c.length = a.length+b.length := by
  obtain ⟨seam,_,h⟩ := chain_some _ _ _ h
  cases ht : (SegmentGenerator.merge a.table b.table seam).value with
  | none => simp [ht] at h
  | some tab =>
    have he : (⟨a.first,a.length+b.length,tab⟩ : Segment k) = c := by
      simpa only [ht,Option.map_some,Option.some.injEq] using h
    rw [← he]
    exact ⟨rfl,rfl⟩

/-- Reusing a computed record copies precisely its original extent. -/
theorem translate_extent (k : ℕ) (m : Mode k) (a b : Segment k)
    (h : (translate k m a).value = some b) :
    b.first = a.first+(a.length : ℕ) ∧ b.length = a.length := by
  dsimp only [translate] at h
  split at h
  · obtain ⟨rot,_,h⟩ := chain_some _ _ _ h
    cases ht : (SegmentBasisRotation.rotate k rot a.table).value with
    | none => simp [ht] at h
    | some tab =>
      have he : (⟨a.first+(a.length : ℕ),a.length,tab⟩ : Segment k) = b := by
        simpa only [ht,Option.map_some,Option.some.injEq] using h
      rw [← he]
      exact ⟨rfl,rfl⟩
  · have he : {a with first := a.first+(a.length : ℕ)} = b := Option.some.inj h
    rw [← he]
    exact ⟨rfl,rfl⟩

/-- The persistent doubling never omits or repeats a physical block. -/
theorem uniform_extent (k : ℕ) (m : Mode k) (x : ZMod (2^k)) (fuel b : ℕ) (a : Segment k)
    (h : (uniform k m x fuel b).value = some a) :
    a.first = x ∧ a.length = 8*b := by
  induction fuel generalizing b a with
  | zero =>
    dsimp only [uniform] at h
    split at h
    · rename_i hb
      simpa only [hb,mul_one] using leaf_extent k m x a h
    · contradiction
  | succ fuel ih =>
    dsimp only [uniform] at h
    split at h
    · split at h
      · rename_i hb
        simpa only [hb,mul_one] using leaf_extent k m x a h
      · contradiction
    · obtain ⟨half,hhalf,h⟩ := chain_some _ _ _ h
      obtain ⟨grown,hgrown,h⟩ := chain_some _ _ _ h
      obtain ⟨right,hright,hdoubled⟩ := chain_some _ _ _ hgrown
      have he := connect_extent k m half right grown hdoubled
      have ht := translate_extent k m half right hright
      have hh := ih (b/2) half hhalf
      have hy : grown.first = x := he.1.trans hh.1
      have hl : grown.length = 16*(b/2) := by rw [he.2,ht.2,hh.2]; omega
      have hj := Nat.div_add_mod b 2
      have hm := Nat.mod_lt b (by decide : 0 < 2)
      split at h
      · have ha : grown = a := Option.some.inj h
        rw [← ha]
        exact ⟨hy,by omega⟩
      · obtain ⟨last,hlast,h⟩ := chain_some _ _ _ h
        have hleaf := leaf_extent _ _ _ _ hlast
        have hjoin := connect_extent _ _ _ _ _ h
        exact ⟨hjoin.1.trans hy,by omega⟩

/-- Each successful quadrant has its exact public dyadic extent. -/
theorem quadrant_extent (k : ℕ) (hk : 6 ≤ k) (m : Mode k) (x : ZMod (2^k)) (a : Segment k)
    (h : (quadrant k m x).value = some a) :
    a.first = x ∧ a.length = 2^(k-2) := by
  obtain ⟨start,hs,h⟩ := chain_some _ _ _ h
  obtain ⟨last,ht,h⟩ := chain_some _ _ _ h
  have hs' := leaf_extent k m x start hs
  have ht' := leaf_extent k m (x+(2^(k-2)-8 : ℕ)) last ht
  have hp : (2 : ℕ)^(k-2) = 8*2^(k-5) := by
    rw [show k-2 = 3+(k-5) by omega,pow_add]
    rfl
  have htwo : 2 ≤ (2 : ℕ)^(k-5) := Nat.pow_le_pow_right (n := 2)
    (by decide) (by omega : 1 ≤ k-5)
  split at h
  · have hc := connect_extent k m start last a h
    exact ⟨hc.1.trans hs'.1,by omega⟩
  · obtain ⟨mid,hm,h⟩ := chain_some _ _ _ h
    obtain ⟨j,hj,h⟩ := chain_some _ _ _ h
    have hl := uniform_extent k m (x+8) k (2^(k-5)-2) mid hm
    have h₀ := connect_extent k m start mid j hj
    have h₁ := connect_extent k m j last a h
    exact ⟨h₁.1.trans (h₀.1.trans hs'.1),by omega⟩

end QuantumScientificComputing.WetDryQuantumInverseScale.PublishedStripGeometry
