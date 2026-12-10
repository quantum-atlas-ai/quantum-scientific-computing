module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedPhaseTotal
public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentMergeStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Both passes of the public sine/cosine translation are checked against
their exact linear action. Each paid row and column has two rounded
products and one signed sum with enough headroom to write its result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRotationStability

open PublicFixedPoint SegmentBasisRotation PublicSegmentSeed
open PublicSegmentSchedule (width)
open PublicStripGenerator (Segment)
open PublicGridCoefficients (precision)
open BoundedSchurWord (Slot)
open SizedSignedRuntime (evaluate)
open SegmentGenerator
open SegmentMergeStability (agrees)
open CheckedSchurStability (fill_exists)
open ModalFinalStability (add_fits chain_eq)
noncomputable section

def combine (c s u v : ℝ) (reverse : Bool) : ℝ :=
  c*u+(if reverse then -(s*v) else s*v)

private theorem fits_int (w : ℕ) (x : ℤ) (h : |x| < (2 : ℤ)^w) :
    x.natAbs < 2^w := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The actual rotated cell returns a value, and the two rounded dot
    products amplify the incoming entry error by at most two. -/
theorem rotationCell_stable (k : ℕ) (rot : PublicRotor.Pair (width k)) (u v : Code k)
    (c s x y ε η M : ℝ) (D L : ℤ) (reverse : Bool)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hwc : |evaluate rot.cosine.code| ≤ D) (hws : |evaluate rot.sine.code| ≤ D)
    (hwu : |evaluate u.code| ≤ L) (hwv : |evaluate v.code| ≤ L)
    (cap : 2*D*L < (2 : ℤ)^(width k))
    (_hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hc : |number (precision k) rot.cosine-c| ≤ η)
    (hs : |number (precision k) rot.sine-s| ≤ η)
    (hc₁ : |number (precision k) rot.cosine| ≤ 1) (hs₁ : |number (precision k) rot.sine| ≤ 1)
    (hx : |number (precision k) u-x| ≤ ε) (hy : |number (precision k) v-y| ≤ ε)
    (hxb : |x| ≤ M) (hyb : |y| ≤ M) :
    ∃ out, (rotationCell k rot u v reverse).value = some out ∧
      |number (precision k) out-combine c s x y reverse| ≤
        2*(ε+η*M+1/(2 : ℝ)^(precision k+1)) := by
  let p := precision k
  have hcap : D*L < (2 : ℤ)^(width k) := by
    linarith only [cap,mul_nonneg hD hL]
  obtain ⟨a,ha,hav⟩ := GeneratedPhaseTotal.fixed_fits p rot.cosine u D L hwc hwu hL hD hcap
  obtain ⟨b,hb,hbv⟩ := GeneratedPhaseTotal.fixed_fits p rot.sine v D L hws hwv hL hD hcap
  let b' := if reverse then negate b else b
  have hbn : |evaluate b'.code| ≤ D*L := by
    unfold b'
    cases reverse <;> simp [negate,SizedSignedRuntime.negate_correct,hbv]
  have hsum : |evaluate a.code+evaluate b'.code| ≤ 2*D*L :=
    (abs_add_le _ _).trans (by linarith only [hav,hbn])
  obtain ⟨out,ho,hev⟩ := add_fits a b' (fits_int _ _ (hsum.trans_lt cap))
  refine ⟨out,?_,?_⟩
  · unfold rotationCell
    rw [chain_eq _ _ _ ha,chain_eq _ _ _ hb]
    exact ho
  have local_product (t a o : Code k) (A x : ℝ)
      (ht : (fixedProduct p t a).value = some o)
      (hq : |number p t-A| ≤ η) (hq' : |number p t| ≤ 1)
      (hax : |number p a-x| ≤ ε) (hxb : |x| ≤ M) :
      |number p o-A*x| ≤ ε+η*M+1/(2 : ℝ)^(p+1) := by
    have hf := product_interval p t a o ht
    have her : |number p o-number p t*number p a| ≤ 1/(2 : ℝ)^(p+1) := by
      exact abs_le.mpr ⟨by linarith only [hf.2],by linarith only [hf.1,show 0 ≤ 1/(2 : ℝ)^(p+1) by positivity]⟩
    have he := abs_add_le (number p o-number p t*number p a)
      (number p t*(number p a-x)+(number p t-A)*x)
    have h₁ : |number p t*(number p a-x)| ≤ ε := by
      rw [abs_mul]
      exact (mul_le_mul hq' hax (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₂ : |(number p t-A)*x| ≤ η*M := by
      rw [abs_mul]
      exact mul_le_mul hq hxb (abs_nonneg _) hη
    have h₃ := (abs_add_le (number p t*(number p a-x)) ((number p t-A)*x)).trans
      (add_le_add h₁ h₂)
    rw [show number p o-A*x =
       (number p o-number p t*number p a)+(number p t*(number p a-x)+(number p t-A)*x) by ring]
    exact he.trans (by linarith only [her,h₃])
  have hcu := local_product rot.cosine u a c x ha hc hc₁ hx hxb
  have hsv := local_product rot.sine v b s y hb hs hs₁ hy hyb
  have heq : number p out = number p a+number p b' := by
    unfold number
    rw [hev,Int.cast_add,add_div]
  rw [heq]
  unfold combine b'
  cases reverse
  · simp only [Bool.false_eq_true,ite_false]
    rw [show number p a+number p b-(c*x+s*y) = (number p a-c*x)+(number p b-s*y) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hcu,hsv])
  · simp only [ite_true,negate_number]
    rw [show number p a+-number p b-(c*x+-(s*y)) = (number p a-c*x)+(-(number p b-s*y)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    linarith only [hcu,hsv]


/-- Exact action on the sine and cosine rows. -/
def exactRows (c s : ℝ) (a : Fin 9 → Fin 9 → ℝ) (i j : Fin 9) : ℝ :=
  if i=6 then combine c s (a 6 j) (a 8 j) true
  else if i=8 then combine c s (a 8 j) (a 6 j) false
  else a i j

/-- Exact action on the sine and cosine columns after the row pass. -/
def exactColumns (c s : ℝ) (a : Fin 9 → Fin 9 → ℝ) (i j : Fin 9) : ℝ :=
  if j=6 then combine c s (a i 6) (a i 8) true
  else if j=8 then combine c s (a i 8) (a i 6) false
  else a i j

/-- The two real-arithmetic amplification terms for the actual passes. -/
def rotationError (k : ℕ) (ε η M : ℝ) : ℝ :=
  2*(ε+η*M+1/(2 : ℝ)^(precision k+1))

private theorem error_increases (k : ℕ) (ε η M : ℝ) (he : 0 ≤ ε)
    (hη : 0 ≤ η) (hM : 0 ≤ M) : ε ≤ rotationError k ε η M := by
  unfold rotationError
  have hm := mul_nonneg hη hM
  have hr : 0 ≤ (1 : ℝ)/(2 : ℝ)^(precision k+1) := by positivity
  linarith only [he,hm,hr]

/-- The exact sine-cosine row pass doubles the entry envelope at most. -/
theorem row_bound (c s : ℝ) (a : Fin 9 → Fin 9 → ℝ) (M : ℝ)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M) (ha : ∀ i j, |a i j| ≤ M) :
    ∀ i j, |exactRows c s a i j| ≤ 2*M := by
  have h (x y : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) (rev : Bool) :
      |combine c s x y rev| ≤ 2*M := by
    have h₀ := mul_le_mul hc hx (abs_nonneg _) zero_le_one
    have h₁ := mul_le_mul hs hy (abs_nonneg _) zero_le_one
    unfold combine
    apply (abs_add_le _ _).trans
    cases rev <;> simp only [ite_true,Bool.false_eq_true,ite_false,abs_neg,abs_mul,one_mul] at *
    all_goals linarith only [h₀,h₁]
  intro i j
  unfold exactRows
  split
  · exact h _ _ (ha _ _) (ha _ _) true
  · split
    · exact h _ _ (ha _ _) (ha _ _) false
    · exact (ha _ _).trans (by linarith only [hM])

private theorem fill_close (k : ℕ)
    (op : Fin 9 → Fin 9 → MeteredBitRuntime.Run (Option (Code k)))
    (a : Fin 9 → Fin 9 → ℝ) (ε : ℝ)
    (h : ∀ i j, ∃ out, (op i j).value = some out ∧
      |number (precision k) out-a i j| ≤ ε) :
    ∃ b, (fill op (cells 9) (blank (width k) 9)).value = some b ∧
      agrees (precision k+1) b a ε := by
  obtain ⟨b,hb⟩ := fill_exists op (cells 9) (blank (width k) 9)
    (fun i j _ => by obtain ⟨out,ho,_⟩ := h i j; exact ⟨out,ho⟩)
  refine ⟨b,hb,fun i j => ?_⟩
  obtain ⟨out,ho,he⟩ := h i j
  have hf := fill_spec op (cells 9) _ b i j hb (mem_cells 9 i j)
  rw [ho] at hf
  rw [Option.some.inj hf] at he
  exact he

/-- Both filled tables are from the actual metered two-pass program.
    The second pass is compared to the exact first pass, so its bound
    includes both the first-pass error and fresh rounding. -/
theorem rotate_stable (k : ℕ) (rot : PublicRotor.Pair (width k)) (tab : Table (width k) 9)
    (a : Fin 9 → Fin 9 → ℝ) (c s ε η M : ℝ) (D L L' : ℤ)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hwc : |evaluate rot.cosine.code| ≤ D) (hws : |evaluate rot.sine.code| ≤ D)
    (hword : ∀ i j, |evaluate (look tab i j).code| ≤ L)
    (hnext : ∀ z : Code k, ∀ i j, |number (precision k) z-exactRows c s a i j| ≤
      rotationError k ε η M → |evaluate z.code| ≤ L')
    (cap : 2*D*L < (2 : ℤ)^(width k)) (cap' : 2*D*L' < (2 : ℤ)^(width k))
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hM : 0 ≤ M)
    (hc : |number (precision k) rot.cosine-c| ≤ η)
    (hs : |number (precision k) rot.sine-s| ≤ η)
    (hc₁ : |number (precision k) rot.cosine| ≤ 1) (hs₁ : |number (precision k) rot.sine| ≤ 1)
    (hc₂ : |c| ≤ 1) (hs₂ : |s| ≤ 1)
    (ha : agrees (precision k+1) tab a ε) (ha₁ : ∀ i j, |a i j| ≤ M) :
    ∃ out, (rotate k rot tab).value = some out ∧
      agrees (precision k+1) out (exactColumns c s (exactRows c s a))
        (rotationError k (rotationError k ε η M) η (2*M)) := by
  let E := rotationError k ε η M
  let A := exactRows c s a
  have hE : 0 ≤ E := hε.trans (error_increases k ε η M hε hη hM)
  have hcols : ∀ i j, |A i j| ≤ 2*M := row_bound c s a M hc₂ hs₂ hM ha₁
  have hrows (i j : Fin 9) : ∃ out, (rowCell k rot tab i j).value = some out ∧
      |number (precision k) out-A i j| ≤ E := by
    unfold rowCell A exactRows
    split
    · exact rotationCell_stable k rot _ _ c s _ _ ε η M D L true hD hL hwc hws
        (hword _ _) (hword _ _) cap hε hη hc hs hc₁ hs₁ (ha _ _) (ha _ _) (ha₁ _ _) (ha₁ _ _)
    · split
      · exact rotationCell_stable k rot _ _ c s _ _ ε η M D L false hD hL hwc hws
          (hword _ _) (hword _ _) cap hε hη hc hs hc₁ hs₁ (ha _ _) (ha _ _) (ha₁ _ _) (ha₁ _ _)
      · exact ⟨_,rfl,(ha i j).trans (error_increases k ε η M hε hη hM)⟩
  obtain ⟨r,hr,har⟩ := fill_close k _ A E hrows
  have hw (i j : Fin 9) : |evaluate (look r i j).code| ≤ L' := hnext _ i j (har i j)
  have hcols' (i j : Fin 9) : ∃ out, (columnCell k rot r i j).value = some out ∧
      |number (precision k) out-exactColumns c s A i j| ≤ rotationError k E η (2*M) := by
    unfold columnCell exactColumns
    split
    · exact rotationCell_stable k rot _ _ c s _ _ E η (2*M) D L' true hD hL' hwc hws
        (hw _ _) (hw _ _) cap' hE hη hc hs hc₁ hs₁ (har _ _) (har _ _) (hcols _ _) (hcols _ _)
    · split
      · exact rotationCell_stable k rot _ _ c s _ _ E η (2*M) D L' false hD hL' hwc hws
          (hw _ _) (hw _ _) cap' hE hη hc hs hc₁ hs₁ (har _ _) (har _ _) (hcols _ _) (hcols _ _)
      · exact ⟨_,rfl,(har i j).trans (error_increases k E η (2*M) hE hη (by positivity))⟩
  obtain ⟨out,ho,he⟩ := fill_close k _ (exactColumns c s A) _ hcols'
  refine ⟨out,?_,he⟩
  unfold rotate
  rw [chain_eq _ _ _ hr]
  exact ho


/-- A positive-frequency boundary readout is exactly the table returned
    by the checked wrap elimination. -/
theorem finish_other_mode (k : ℕ) (m : Mode k) (a : Segment k) (hm : m.j≠0)
    (wrap out : Table (width k) 15)
    (hw : (fill (PublicStripGenerator.wrapCell k m a) (cells 15) (blank (width k) 15)).value =
      some wrap) (ho : (close a.table wrap).value = some out) :
    (PublicStripGenerator.finishSegment k m a).value = some out := by
  rw [PublicStripGenerator.finishSegment,chain_eq _ _ _ hw,chain_eq _ _ _ ho,ite_eq_right hm]

/-- The zero-mode readout includes the actual paid signed product used
    for the mixed channel. The drive and contact cells are preserved. -/
theorem finish_zero_mode (k : ℕ) (m : Mode k) (a : Segment k) (hm : m.j=0)
    (wrap tab : Table (width k) 15)
    (hw : (fill (PublicStripGenerator.wrapCell k m a) (cells 15) (blank (width k) 15)).value =
      some wrap) (ht : (close a.table wrap).value = some tab)
    (B X εβ εx M : ℝ) (L R : ℤ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hβ : |evaluate m.beta.code| ≤ L)
    (hx : |evaluate (look tab 12 13).code| ≤ R) (cap : L*R < (2 : ℤ)^(width k))
    (_hεx : 0 ≤ εx)
    (hβreal : |number (precision k) m.beta-B| ≤ εβ)
    (hxreal : |number (precision k) (look tab 12 13)-X| ≤ εx)
    (hB : |number (precision k) m.beta| ≤ M) (hX : |X| ≤ M) :
    ∃ out, (PublicStripGenerator.finishSegment k m a).value = some out ∧
      look out 12 12 = look tab 12 12 ∧ look out 13 13 = look tab 13 13 ∧
      |number (precision k) (look out 14 13)-B*X| ≤
        M*(εx+εβ)+1/(2 : ℝ)^(precision k+1) := by
  let p := precision k
  let b := look tab 12 13
  obtain ⟨prod,hp,_⟩ := GeneratedPhaseTotal.fixed_fits p m.beta b L R hβ hx hR hL cap
  let out := put tab 14 13 prod
  have hput := look_put_same tab (14 : Fin 15) (13 : Fin 15) prod
  refine ⟨out,?_,?_,?_,?_⟩
  · rw [PublicStripGenerator.finishSegment,chain_eq _ _ _ hw,chain_eq _ _ _ ht,
      ite_eq_left hm,chain_eq _ _ _ hp]
  · exact look_put_ne tab 14 13 12 12 prod (by decide)
  · exact look_put_ne tab 14 13 13 13 prod (by decide)
  · have hround := product_interval p m.beta b prod hp
    have hlocal : |number p prod-number p m.beta*number p b| ≤ 1/(2 : ℝ)^(p+1) := by
      exact abs_le.mpr ⟨by linarith only [hround.2],by
        linarith only [hround.1,show 0 ≤ 1/(2 : ℝ)^(p+1) by positivity]⟩
    have hu : |number p m.beta*(number p b-X)| ≤ M*εx := by
      rw [abs_mul]
      exact mul_le_mul hB hxreal (abs_nonneg _) (le_trans (abs_nonneg _) hB)
    have hv : |(number p m.beta-B)*X| ≤ εβ*M := by
      rw [abs_mul]
      exact mul_le_mul hβreal hX (abs_nonneg _) (le_trans (abs_nonneg _) hβreal)
    have hmp := abs_add_le (number p m.beta*(number p b-X)) ((number p m.beta-B)*X)
    change |number p (look (put tab 14 13 prod) 14 13)-B*X| ≤ _
    rw [hput]
    rw [show number p prod-B*X = (number p prod-number p m.beta*number p b)+
      (number p m.beta*(number p b-X)+(number p m.beta-B)*X) by ring]
    apply (abs_add_le _ _).trans
    nlinarith only [hlocal,hmp,hu,hv]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SegmentRotationStability
