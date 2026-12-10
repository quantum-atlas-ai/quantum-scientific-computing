module

public import QuantumScientificComputing.WetDryQuantumInverseScale.SegmentGenerator
public import QuantumScientificComputing.WetDryQuantumInverseScale.FrequencyBlocks
public import QuantumScientificComputing.WetDryQuantumInverseScale.GridEndToEnd
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The public layout interpreter shares previously emitted segments. Its
finite-width entries are the operands passed to the Schur routine. The
dyadic loop charges every visited bin and the two exceptional modes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.PublicSegmentSchedule

open SegmentGenerator FrequencyBlocks
open MeteredBitRuntime (Run)
open BoundedSchurWord (Slot)

def width (k : ℕ) : ℕ := 65536*(k+2)^2

def instructions (k : ℕ) : ℕ := 32*(k+2)

abbrev Bank (w : ℕ) := Vector (Table w 9) 16

inductive Instruction (w : ℕ) where
  | seed (dst : Fin 16) (table : Table w 9)
  | double (dst src : Fin 16) (levels : ℕ) (seam : Table w 15)
  | attach (dst left right : Fin 16) (seam : Table w 15)

structure Layout (w : ℕ) where
  code : List (Instruction w)
  root : Fin 16
  wrap : Table w 15

def step {w : ℕ} (k : ℕ) (bank : Bank w) : Instruction w → Run (Option (Bank w))
  | .seed dst table => ⟨some (bank.set dst.val table),32⟩
  | .double dst src times seam =>
    let out := grow seam (min times k) bank[src.val]
    ⟨out.value.map (fun table => bank.set dst.val table), out.work+32⟩
  | .attach dst left right seam =>
    let out := merge bank[left.val] bank[right.val] seam
    ⟨out.value.map (fun table => bank.set dst.val table), out.work+32⟩

def stepBound (k w : ℕ) : ℕ := (k+1)*(mergeBound w+1)+33

theorem step_bounded {w : ℕ} (k : ℕ) (bank : Bank w) (op : Instruction w) :
    (step k bank op).work ≤ stepBound k w := by
  cases op with
  | seed dst table => simp only [step,stepBound]; omega
  | double dst src times seam =>
    have h := grow_bounded seam (min times k) bank[src.val]
    have hm := Nat.mul_le_mul_right (mergeBound w+1) (min_le_right times k)
    simp only [step,stepBound,Nat.add_mul,one_mul]
    omega
  | attach dst left right seam =>
    have h := merge_bounded bank[left.val] bank[right.val] seam
    simp only [step,stepBound,Nat.add_mul,one_mul]
    omega

/-- Short-circuit failure is observable. A nonempty tail remaining after
    the last allowed instruction never becomes a successful readout. -/
def runCode {w : ℕ} (k : ℕ) : ℕ → List (Instruction w) → Bank w → Run (Option (Bank w))
  | _, [], bank => ⟨some bank,1⟩
  | 0, _::_, _ => ⟨none,1⟩
  | fuel+1, op::rest, bank =>
    let next := step k bank op
    match next.value with
    | none => ⟨none,next.work+2⟩
    | some bank' =>
      let out := runCode k fuel rest bank'
      ⟨out.value,next.work+out.work+2⟩

theorem runCode_bounded {w : ℕ} (k fuel : ℕ) (ops : List (Instruction w)) (bank : Bank w) :
    (runCode k fuel ops bank).work ≤ 1+fuel*(stepBound k w+2) := by
  induction fuel generalizing ops bank with
  | zero => cases ops <;> simp [runCode]
  | succ fuel ih =>
    cases ops with
    | nil => simp [runCode]
    | cons op rest =>
      have h := step_bounded k bank op
      dsimp only [runCode]
      rw [Nat.succ_mul]
      split
      · dsimp only []
        omega
      · rename_i bank' hb
        have hr := ih rest bank'
        dsimp only []
        omega

def runMode {w : ℕ} (k : ℕ) (layout : Layout w) : Run (Option (Table w 15)) :=
  let program := runCode k (instructions k) layout.code (Vector.replicate 16 (blank w 9))
  match program.value with
  | none => ⟨none,program.work+512⟩
  | some bank =>
    let out := close bank[layout.root.val] layout.wrap
    ⟨out.value,program.work+out.work+512⟩

def modeBound (k w : ℕ) : ℕ :=
  1+instructions k*(stepBound k w+2)+mergeBound w+512

theorem runMode_bounded {w : ℕ} (k : ℕ) (layout : Layout w) :
    (runMode k layout).work ≤ modeBound k w := by
  have h := runCode_bounded k (instructions k) layout.code (Vector.replicate 16 (blank w 9))
  dsimp only [runMode]
  unfold modeBound
  split
  · dsimp only []
    omega
  · rename_i bank hb
    have he := close_bounded bank[layout.root.val] layout.wrap
    dsimp only []
    omega

/-- A stream is indexed by the public order (zero, Nyquist, then the
    positive-frequency bins). It is consumed one entry per scheduled
    mode. No suffix is inspected before it is reached. -/
structure Stream (w : ℕ) where
  pending : List (Layout w)
  completed : List (Bin × Option (Table w 15))
  work : ℕ

def visit {w : ℕ} (k : ℕ) (mode : Bin) (acc : Stream w) : Stream w :=
  match acc.pending with
  | [] => ⟨[],(mode,none)::acc.completed,acc.work+8⟩
  | layout::rest =>
    let out := runMode k layout
    ⟨rest,(mode,out.value)::acc.completed,acc.work+out.work+8⟩

theorem visit_bounded {w : ℕ} (k : ℕ) (mode : Bin) (acc : Stream w) :
    (visit k mode acc).work ≤ acc.work+modeBound k w+8 := by
  cases acc with
  | mk pending ready work =>
    cases pending with
    | nil => simp only [visit]; omega
    | cons top rest =>
      change work+(runMode k top).work+8 ≤ work+modeBound k w+8
      have h := runMode_bounded k top
      omega

theorem band_bounded {w : ℕ} (k n t fuel offset : ℕ) (acc : Stream w) :
    (foldBins (visit k) n t fuel offset acc).work ≤ acc.work+fuel*(modeBound k w+8) := by
  induction fuel generalizing offset acc with
  | zero => simp [foldBins]
  | succ fuel ih =>
    rw [foldBins,Nat.succ_mul]
    have hh := ih (offset+t) (visit k ⟨n+offset,min t (n-offset)⟩ acc)
    have hv := visit_bounded k ⟨n+offset,min t (n-offset)⟩ acc
    omega

theorem levels_bounded {w : ℕ} (k d fuel q : ℕ) (hd : 0 < d) (acc : Stream w) :
    (foldLevels d (visit k) fuel q acc).work ≤
      acc.work+fuel*((2*d)*(modeBound k w+8)) := by
  induction fuel generalizing q acc with
  | zero => simp [foldLevels]
  | succ fuel ih =>
    rw [foldLevels,foldLevel,Nat.succ_mul]
    have h := band_bounded k (span q) (stride d q) (count d q) 0 acc
    have ht := Nat.mul_le_mul_right (modeBound k w+8) (count_le d q hd)
    have hh := ih (q+1)
      (foldBins (visit k) (span q) (stride d q) (count d q) 0 acc)
    omega

def run (k : ℕ) (input : List (Layout (width k))) : Stream (width k) :=
  let start := visit k ⟨0,1⟩ ⟨input,[],0⟩
  let next := visit k ⟨2^(k-1),1⟩ start
  foldLevels (scale k) (visit k) (k-1) 0 next

/-- A size-only expression for the interpreter's concrete paid operations. -/
def batchBound (k : ℕ) : ℕ := (2+k*(2*scale k))*(modeBound k (width k)+8)

theorem run_bounded (k : ℕ) (input : List (Layout (width k))) :
    (run k input).work ≤ batchBound k := by
  have hd : 0 < scale k := by unfold scale; positivity
  let start : Stream (width k) := visit k ⟨0,1⟩ ⟨input,[],0⟩
  let next := visit k ⟨2^(k-1),1⟩ start
  have h₀ := visit_bounded k ⟨0,1⟩ (⟨input,[],0⟩ : Stream (width k))
  have h₁ := visit_bounded k ⟨2^(k-1),1⟩ start
  have h := levels_bounded k (scale k) (k-1) 0 hd next
  have hm := Nat.mul_le_mul_right ((2*scale k)*(modeBound k (width k)+8))
    (Nat.sub_le k 1)
  change start.work ≤ 0+modeBound k (width k)+8 at h₀
  change next.work ≤ start.work+modeBound k (width k)+8 at h₁
  change (foldLevels (scale k) (visit k) (k-1) 0 next).work ≤ batchBound k
  unfold batchBound
  rw [Nat.add_mul,Nat.mul_assoc]
  omega


open Filter
open scoped Topology

theorem pow_succ_shift (d : ℕ) :
    Tendsto (fun k : ℕ => ((k : ℝ)+2)^d/(2 : ℝ)^k) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hshift : Tendsto (fun k : ℕ => k+2) atTop atTop := by
    exact (tendsto_atTop_mono (fun k : ℕ => Nat.le_add_right k 2) tendsto_id)
  have ht := (h.comp hshift).const_mul 4
  rw [mul_zero] at ht
  apply ht.congr
  intro k
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_ofNat,pow_add]
  norm_num
  ring

/-- A fixed polynomial dominates the work certified by the executable
    interpreter, including bounded table writes and carry and borrow
    iterations. -/
theorem batch_poly (k : ℕ) :
    (batchBound k : ℝ) ≤ (2 : ℝ)^104*((k : ℝ)+2)^8 := by
  let t : ℝ := (k : ℝ)+2
  have ht : 1 ≤ t := by
    dsimp only [t]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k : ℝ) ≤ t := by dsimp only [t]; linarith
  have hts : 1 ≤ t^2 := one_le_pow₀ ht
  have ht₄ : 1 ≤ t^4 := one_le_pow₀ ht
  have ht₅ : 1 ≤ t^5 := one_le_pow₀ ht
  have ht₆ : 1 ≤ t^6 := one_le_pow₀ ht
  have h₂₄ : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have h₄₅ : t^4 ≤ t^5 := pow_le_pow_right₀ ht (by decide)
  have h₄₆ : t^4 ≤ t^6 := pow_le_pow_right₀ ht (by decide)
  have hw : (width k : ℝ)+1 ≤ (2 : ℝ)^17*t^2 := by
    unfold width
    push_cast
    change 65536*t^2+1 ≤ _
    norm_num
    linarith
  have hc : (BoundedSchurWord.cellBound (width k) : ℝ) ≤ (2 : ℝ)^45*t^4 := by
    unfold BoundedSchurWord.cellBound
    push_cast
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ (width k : ℝ)+1) hw 2
    have he := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2048)
    refine he.trans_eq ?_
    ring
  have hb : (mergeBound (width k) : ℝ) ≤ (2 : ℝ)^58*t^4 := by
    unfold mergeBound
    push_cast
    have he := mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 512)
    have hh := mul_le_mul_of_nonneg_left h₂₄ (by norm_num : (0 : ℝ) ≤ 512*2^17)
    norm_num at he hh hc ⊢
    linarith only [he,hh,hc,ht₄]
  have hstep : (stepBound k (width k) : ℝ)+2 ≤ (2 : ℝ)^61*t^5 := by
    unfold stepBound
    push_cast
    have hkn : (k : ℝ)+1 ≤ t := by dsimp only [t]; linarith
    have haux : (mergeBound (width k) : ℝ)+1 ≤ (2 : ℝ)^59*t^4 := by
      norm_num at hb ⊢
      linarith
    have hp := mul_le_mul hkn haux (by positivity) (by linarith : 0 ≤ t)
    have hz : t*((2 : ℝ)^59*t^4) = (2 : ℝ)^59*t^5 := by ring
    rw [hz] at hp
    norm_num at hp ⊢
    linarith only [hp,ht₅]
  have hm : (modeBound k (width k) : ℝ)+8 ≤ (2 : ℝ)^68*t^6 := by
    unfold modeBound instructions
    push_cast
    change 1+32*t*((stepBound k (width k) : ℝ)+2)+mergeBound (width k)+512+8 ≤ _
    have he := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 32*t by positivity)
    have hz : 32*t*((2 : ℝ)^61*t^5) = (2 : ℝ)^66*t^6 := by ring
    rw [hz] at he
    have hb' := (hb.trans (mul_le_mul_of_nonneg_left h₄₆ (by positivity : (0 : ℝ) ≤ 2^58)))
    norm_num at he hb' ⊢
    linarith only [he,hb',ht₆]
  have hs : (2 : ℝ)+(k : ℝ)*(2*(scale k : ℝ)) ≤ (2 : ℝ)^35*t^2 := by
    unfold scale
    push_cast
    change 2+(k : ℝ)*(2*((4294967296 : ℝ)*t)) ≤ _
    have he := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*((4294967296 : ℝ)*t))
    have hz : t*(2*((4294967296 : ℝ)*t)) = (2 : ℝ)^33*t^2 := by ring
    rw [hz] at he
    norm_num at he ⊢
    linarith only [he,hts]
  unfold batchBound
  push_cast
  calc
    _ ≤ ((2 : ℝ)^35*t^2)*(2^68*t^6) :=
      mul_le_mul hs hm (by positivity) (by positivity)
    _ = (2 : ℝ)^103*t^8 := by ring
    _ ≤ (2 : ℝ)^104*t^8 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)


theorem eventually_batch_scaled (c : ℕ) :
    ∃ threshold : ℕ, ∀ k ≥ threshold, c*batchBound k < 2^k := by
  have ht := (pow_succ_shift 8).const_mul ((c : ℝ)*(2 : ℝ)^104)
  rw [mul_zero] at ht
  obtain ⟨threshold,h⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨threshold,?_⟩
  intro k hk
  have hh := h k hk
  have hr : ((c : ℝ)*((2 : ℝ)^104*((k : ℝ)+2)^8))/(2 : ℝ)^k < 1 := by
    simpa only [← mul_assoc,mul_div_assoc] using hh
  have hp := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^k)).1 hr
  have hn := (mul_le_mul_of_nonneg_left (batch_poly k) (Nat.cast_nonneg (α := ℝ) c)).trans_lt
    (by simpa only [one_mul] using hp)
  exact_mod_cast hn

theorem eventually_batch_small : ∃ threshold : ℕ, ∀ k ≥ threshold, 8*batchBound k < 2^k :=
  eventually_batch_scaled 8

/-- A uniform threshold applies before either the input or its prepared
    records have been chosen. Costs count the shared blocks and the
    same elementary search circuit that is executed on the grid. -/
theorem eventually_program_work :
    ∃ threshold : ℕ, ∀ k ≥ threshold, ∀ input : List (Layout (width k)),
      4*((run k input).work+(GridCircuit.program k (GridEndToEnd.publicRounds (2^k))).length) <
        2^k := by
  obtain ⟨threshold,h⟩ := eventually_batch_small
  use max threshold 24
  intro k hk input
  have hs := h k (le_trans (le_max_left _ _) hk)
  have hw := run_bounded k input
  have hg := GridEndToEnd.program_length_lt_eighth k (le_trans (le_max_right _ _) hk)
  omega

end QuantumScientificComputing.WetDryQuantumInverseScale.PublicSegmentSchedule
