module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SchurBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

Schur entries stay bounded through eliminations of any depth when the
physical matrix has a positive quadratic extension. A test row and
load column may use different added coordinates of that extension.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.SchurEnvelope

open scoped BigOperators
open SchurTrace SchurBlocks
open RoundedSearch (schurEntry)
noncomputable section

/-- Positivity and bounded diagonal control off-diagonal entries in
    the whole active set. -/
theorem bounded_entries {I : Type*} [DecidableEq I] (a : Entries I) (s : Finset I) (M : ℝ)
    (_hM : 0 ≤ M) (symm : ∀ i j, i ∈ s → j ∈ s → a i j=a j i)
    (pos : ∀ x, 0 ≤ quadratic a s x)
    (diag : ∀ i ∈ s, a i i ≤ M) (i j : I) (hi : i ∈ s) (hj : j ∈ s) :
    |a i j| ≤ M := by
  by_cases h : i=j
  · subst j
    have h₀ := pos (fun x => if x=i then 1 else 0)
    have hd : 0 ≤ a i i := by
      simpa [quadratic,apply_ite (fun z : ℝ => z^2),mul_ite,ite_mul,hi] using h₀
    rw [abs_of_nonneg hd]
    exact diag i hi
  have hx (t : ℝ) :
      quadratic a s (fun x => if x=i then 1 else if x=j then t else 0) =
        a i i+2*t*a i j+t^2*a j j := by
    let z : I → ℝ := fun x => if x=i then 1 else if x=j then t else 0
    have hsum (g : I → ℝ) :
        ∑ x ∈ s, g x*z x = g i+t*g j := by
      have hr (x : I) : g x*z x = (if x=i then g x else 0)+(if x=j then t*g x else 0) := by
        by_cases ha : x=i
        · subst x
          simp [z,h]
        · by_cases hb : x=j
          · subst x
            simp [z,ha,mul_comm]
          · simp [z,ha,hb]
      simp only [hr,Finset.sum_add_distrib,Finset.sum_ite_eq',hi,hj,ite_true]
    change ∑ x ∈ s, ∑ y ∈ s, a x y*z x*z y = _
    simp_rw [hsum]
    have he (x : I) : a x i*z x+t*(a x j*z x) = (a x i+t*a x j)*z x := by ring
    simp_rw [he]
    rw [hsum,symm j i hj hi]
    ring
  have hplus := pos (fun x => if x=i then (1:ℝ) else if x=j then 1 else 0)
  have hminus := pos (fun x => if x=i then (1:ℝ) else if x=j then -1 else 0)
  rw [hx] at hplus hminus
  exact abs_le.mpr ⟨by nlinarith only [hplus,diag i hi,diag j hj],
    by nlinarith only [hminus,diag i hi,diag j hj]⟩


/-- The positive quadratic property persists on the live set. This
    uses the same completed-square identity as the unit pivot bound. -/
theorem step_positive {I : Type*} [DecidableEq I] (a : Entries I) (s : Finset I) (p : I)
    (hp : p ∈ s) (hdiag : 0 < a p p)
    (symm : ∀ i j, i ∈ s → j ∈ s → a i j=a j i)
    (pos : ∀ x, 0 ≤ quadratic a s x) :
    (∀ i j, i ∈ s.erase p → j ∈ s.erase p → step p a i j=step p a j i) ∧
    ∀ x, 0 ≤ quadratic (step p a) (s.erase p) x := by
  let r := s.erase p
  have inc (i : I) (hi : i ∈ r) : i ∈ s := (Finset.mem_erase.mp hi).2
  constructor
  · intro i j hi hj
    unfold step schurEntry
    rw [symm i j (inc i hi) (inc j hj),symm i p (inc i hi) hp,symm p j hp (inc j hj)]
    ring
  · intro x
    let c := ∑ i ∈ r, a p i*x i
    let t := -c/a p p
    let y := Function.update x p t
    have hy (i : I) (hi : i ∈ r) : y i=x i :=
      Function.update_of_ne (Finset.mem_erase.mp hi).1 ..
    have hpy : y p=t := Function.update_self ..
    have old : quadratic a s y = quadratic a r x+2*t*c+a p p*t^2 := by
      unfold quadratic
      rw [← Finset.sum_erase_add _ _ hp]
      have row (i : I) (hi : i ∈ r) :
          (∑ j ∈ s, a i j*y i*y j) =
            (∑ j ∈ r, a i j*x i*x j)+t*(a p i*x i) := by
        rw [← Finset.sum_erase_add _ _ hp,hy _ hi,hpy,symm i p (inc i hi) hp]
        have hr : (∑ j ∈ r, a i j*x i*y j) = ∑ j ∈ r, a i j*x i*x j :=
          Finset.sum_congr rfl fun j hj => by rw [hy _ hj]
        rw [hr]
        ring
      have edge : (∑ j ∈ s, a p j*y p*y j) = t*c+a p p*t^2 := by
        rw [← Finset.sum_erase_add _ _ hp,hpy]
        have hr : (∑ j ∈ r, a p j*t*y j) = t*c := by
          unfold c
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j hj => by rw [hy _ hj]; ring
        rw [hr]
        ring
      rw [edge,Finset.sum_congr rfl row,Finset.sum_add_distrib,← Finset.mul_sum]
      dsimp only [c]
      ring
    have new : quadratic (step p a) r x = quadratic a r x - c^2/(a p p) := by
      unfold quadratic
      simp only [step,schurEntry,sub_mul,Finset.sum_sub_distrib]
      have h (i : I) (hi : i ∈ r) :
          (∑ j ∈ r, a i p*a p j/(a p p)*x i*x j) = (a p i*x i)/(a p p)*c := by
        unfold c
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [symm i p (inc i hi) hp]; ring
      rw [Finset.sum_congr rfl h,← Finset.sum_mul,← Finset.sum_div]
      dsimp only [c]
      ring
    have same : quadratic a s y = quadratic (step p a) r x := by
      rw [old,new]
      unfold t
      field_simp
      ring
    exact same ▸ pos y

/-- The exact Schur trace of a positive extension inherits an entry
    bound from the original diagonal, independent of the number of pivots. -/
theorem trace_bound {I : Type*} [DecidableEq I] (a : Entries I) (s : Finset I)
    (p : ℕ → I) (m : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (symm : ∀ i j, i ∈ s → j ∈ s → a i j=a j i)
    (pos : ∀ x, 0 ≤ quadratic a s x) (diag : ∀ i ∈ s, a i i ≤ M)
    (hp : ∀ t < m, p t ∈ live p s t ∧ 0 < exactTrace p a t (p t) (p t)) :
    ∀ t ≤ m, ∀ i j, i ∈ live p s t → j ∈ live p s t → |exactTrace p a t i j| ≤ M := by
  have invariant (t : ℕ) (ht : t ≤ m) :
      (∀ i j, i ∈ live p s t → j ∈ live p s t → exactTrace p a t i j = exactTrace p a t j i) ∧
      (∀ x, 0 ≤ quadratic (exactTrace p a t) (live p s t) x) ∧
      ∀ i ∈ live p s t, exactTrace p a t i i ≤ M := by
    induction t with
    | zero => exact ⟨symm,pos,diag⟩
    | succ t ih =>
      have hlt : t < m := by omega
      obtain ⟨hs,hq,hd⟩ := ih hlt.le
      obtain ⟨hmem,hpos⟩ := hp t hlt
      obtain ⟨hsg,hg⟩ := step_positive (exactTrace p a t) (live p s t) (p t) hmem hpos hs hq
      refine ⟨hsg,hg,fun i hi => ?_⟩
      have h_i := (Finset.mem_erase.mp (show i ∈ (live p s t).erase (p t) from hi)).2
      have ht := hd i h_i
      change schurEntry (exactTrace p a t i i) (exactTrace p a t i (p t))
        (exactTrace p a t (p t) i) (exactTrace p a t (p t) (p t)) ≤ M
      unfold schurEntry
      rw [hs (p t) i hmem h_i,← pow_two]
      exact (sub_le_self _ (div_nonneg (sq_nonneg _) hpos.le)).trans ht
  intro t ht i j hi hj
  obtain ⟨hs,hp,hd⟩ := invariant t ht
  exact bounded_entries _ _ M hM hs hp hd i j hi hj


/-- Auxiliary observation and load columns can be put into a symmetric
    enlargement. Off-diagonal couplings between the added channels are
    zero before elimination; their diagonal is chosen from the bound. -/
def extension {P A : Type*} [DecidableEq A] (m : Entries P) (c : P → A → ℝ)
    (D : ℝ) : Entries (P ⊕ A)
  | .inl i,.inl j => m i j
  | .inl i,.inr j => c i j
  | .inr i,.inl j => c j i
  | .inr i,.inr j => if i=j then D else 0

/-- Explicit diagonal padding gives a positive extension for uniformly
    bounded load and testing columns. -/
theorem extension_positive {P A : Type*} [Fintype P] [Fintype A] [DecidableEq A]
    (m : Entries P) (c : P → A → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hm : ∀ x, (∑ i : P, (x i)^2) ≤ quadratic m Finset.univ x)
    (hc : ∀ i j, |c i j| ≤ M) :
    ∀ x, 0 ≤ quadratic
      (extension m c (2*(Fintype.card P : ℝ)*((Fintype.card A : ℝ)+1)*M^2))
      Finset.univ x := by
  intro x
  let u := fun i : P => x (.inl i)
  let v := fun j : A => x (.inr j)
  let q : ℝ := (Fintype.card A : ℝ)+1
  let D : ℝ := 2*(Fintype.card P : ℝ)*q*M^2
  have hq : 0 < q := by unfold q; positivity
  have hex : quadratic (extension m c D) Finset.univ x =
      quadratic m Finset.univ u + (∑ i : P, ∑ j : A, 2*c i j*u i*v j)+D*(∑ j : A, (v j)^2) := by
    unfold quadratic
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type,extension,Finset.sum_add_distrib]
    have hsum : (∑ j : A, ∑ i : P, c i j*x (.inr j)*x (.inl i)) =
        ∑ i : P, ∑ j : A, c i j*u i*v j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only [u,v]; ring
    have hdiag (i : A) :
        (∑ j : A, (if i=j then D else 0)*x (.inr i)*x (.inr j)) = D*(v i)^2 := by
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      unfold v
      ring
    rw [hsum]
    simp only [hdiag,← Finset.mul_sum]
    have hd : (∑ i : P, ∑ j : A, 2*c i j*u i*v j) =
        2*(∑ i : P, ∑ j : A, c i j*u i*v j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hd]
    dsimp only [u,v]
    ring
  rw [hex]
  have hpoint (i : P) (j : A) :
      -((u i)^2/q) - (q*M^2*(v j)^2) ≤ 2*c i j*u i*v j := by
    have hs : 0 ≤ (u i+q*c i j*v j)^2 := sq_nonneg _
    have hsq : (c i j)^2 ≤ M^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (c i j)) (hc i j) 2
      simpa only [sq_abs] using h
    have hg := mul_le_mul_of_nonneg_left hsq (show 0 ≤ q^2*(v j)^2 by positivity)
    have hp := (div_le_iff₀ hq).2 (show -(u i)^2-(q*M^2*(v j)^2)*q ≤
        (2*c i j*u i*v j)*q by nlinarith only [hs,hg])
    convert hp using 1
    field_simp
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint i j))
  have hrewrite :
      (∑ i : P, ∑ j : A, (-((u i)^2/q) - q*M^2*(v j)^2)) =
        -(Fintype.card A : ℝ)/q*(∑ i : P, (u i)^2)-
        (Fintype.card P : ℝ)*q*M^2*(∑ j : A, (v j)^2) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_neg_distrib,← Finset.sum_div]
    ring
  rw [hrewrite] at hsum
  have hr : (Fintype.card A : ℝ)/q ≤ 1 := (div_le_iff₀ hq).2 (by unfold q; linarith)
  have h1 := mul_le_mul_of_nonneg_right hr (show 0 ≤ ∑ i : P, (u i)^2 from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv : 0 ≤ (Fintype.card P : ℝ)*q*M^2*(∑ j : A, (v j)^2) := by
    have hz : 0 ≤ ∑ j : A, (v j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  change 0 ≤ quadratic m Finset.univ u+(∑ i : P, ∑ j : A, 2*c i j*u i*v j)+
    (2*(Fintype.card P : ℝ)*q*M^2)*(∑ j : A, (v j)^2)
  have h₁ : (∑ i : P, (u i)^2) ≤ quadratic m Finset.univ u := hm u
  have hsum' : -((Fintype.card A : ℝ)/q)*(∑ i : P, (u i)^2) -
      (Fintype.card P : ℝ)*q*M^2*(∑ j : A, (v j)^2) ≤
      ∑ i : P, ∑ j : A, 2*c i j*u i*v j := by simpa only [neg_div] using hsum
  have h₂ : -(∑ i : P, (u i)^2) - (Fintype.card P : ℝ)*q*M^2*(∑ j : A, (v j)^2) ≤
      ∑ i : P, ∑ j : A, 2*c i j*u i*v j := by
    linarith only [h1,hsum']
  linarith only [h₁,h₂,hv]

end

end QuantumScientificComputing.WetDryQuantumInverseScale.SchurEnvelope
