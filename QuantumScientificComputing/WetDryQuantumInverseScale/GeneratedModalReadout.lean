module

public import QuantumScientificComputing.WetDryQuantumInverseScale.PublicStripGenerator
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-!

The public readout starts with the lattice exponent alone. Initial
angles, coefficient tables, translated copies, the frequency sum and
the rank-one scalar calculation are all part of this charged run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReadout

open MeteredBitRuntime (Run)
open BoundedSchurWord (Slot)
open PublicSegmentSchedule (width)
open PublicGridCoefficients (precision precision_fits shiftRun shift_bounded)
open PublicFixedPoint PublicSegmentSeed PublicStripGenerator
open SegmentGenerator FrequencyBlocks
open ModalRankReadout (chain)
open Filter
open scoped Topology

def phaseSetupBound (k : ℕ) : ℕ :=
  16*(precision k+2)+k*(DyadicHalfAngle.halfBound (precision k)+2)+4+
    1+width k*(MeteredSquareRoot.digitBound (width k)+1)+8*(width k+1)

theorem rootApprox_bounded (k : ℕ) :
    (rootApprox k).work ≤ 1+width k*(MeteredSquareRoot.digitBound (width k)+1)+8*(width k+1) := by
  let b := 2*(precision k+1-k)+1
  let numerator := MeteredSquareRoot.padLow b SizedBitRuntime.one
  have hb : b+1 ≤ width k := by
    have h : precision k+1-k ≤ precision k+1 := Nat.sub_le _ _
    unfold b precision width at *
    have h₂ : 0 < (k+2)^2 := by positivity
    omega
  have hn : numerator.width ≤ width k := by
    dsimp only [numerator]
    rw [MeteredSquareRoot.padLow_width]
    change 1+b ≤ _
    omega
  have h := MeteredSquareRoot.sqrt_bounded numerator (width k) hn
  change (MeteredSquareRoot.sqrt numerator).work+8*(b+1) ≤ _
  omega

theorem setup_bounded (k : ℕ) : (setup k).work ≤ phaseSetupBound k := by
  have h := PublicRotor.prepare_bounded (precision k) k (precision_fits k)
  have ht := rootApprox_bounded k
  change (PublicRotor.prepare (w := width k) (precision k) k (precision_fits k)).work+
    (rootApprox k).work+8*(precision k+2) ≤ _
  unfold phaseSetupBound
  omega

structure Tables (k : ℕ) where
  values : List (Bin × Option (Table (width k) 15))
  work : ℕ

def visit (k : ℕ) (g : Global k) (β : Code k) (mode : Bin) (acc : Tables k) : Tables k :=
  let record := chain (makeMode k g β (mode.first : ZMod (2^k))) (solveMode k)
  ⟨(mode,record.value)::acc.values,acc.work+record.work+16*(width k+1)^2⟩

def visitBound (k : ℕ) : ℕ := symbolBound k+solveBound k+3+16*(width k+1)^2

theorem visit_bounded (k : ℕ) (g : Global k) (β : Code k) (mode : Bin) (acc : Tables k) :
    (visit k g β mode acc).work ≤ acc.work+visitBound k := by
  have hs : (makeMode k g β (mode.first : ZMod (2^k))).work ≤ symbolBound k+2 :=
    Nat.add_le_add_right (symbol_bounded _ _ _) _
  have h := bind_le _ _ hs (solve_bounded k)
  change acc.work+(chain (makeMode k g β (mode.first : ZMod (2^k))) (solveMode k)).work+
    16*(width k+1)^2 ≤ _
  unfold visitBound
  omega

def generated (k : ℕ) (g : Global k) (β : Code k) : Tables k :=
  let start := visit k g β ⟨0,1⟩ ⟨[],0⟩
  let next := visit k g β ⟨2^(k-1),1⟩ start
  foldLevels (scale k) (visit k g β) (k-1) 0 next

def numberOfModes (k : ℕ) : ℕ := 2+k*(2*scale k)

theorem visits_bounded (k : ℕ) (g : Global k) (β : Code k) (n t fuel offset : ℕ)
    (acc : Tables k) :
    let out := foldBins (visit k g β) n t fuel offset acc
    out.work ≤ acc.work+fuel*visitBound k ∧ out.values.length = acc.values.length+fuel := by
  induction fuel generalizing acc offset with
  | zero => simp [foldBins]
  | succ fuel ih =>
    dsimp only
    rw [foldBins,Nat.succ_mul]
    let bin : Bin := ⟨n+offset,min t (n-offset)⟩
    have hv := visit_bounded k g β bin acc
    have hs := ih (offset+t) (visit k g β bin acc)
    have hl : (visit k g β bin acc).values.length = acc.values.length+1 := rfl
    change
      (foldBins (visit k g β) n t fuel (offset+t) (visit k g β bin acc)).work ≤ _ ∧
      (foldBins (visit k g β) n t fuel (offset+t) (visit k g β bin acc)).values.length = _
    exact ⟨by omega,by omega⟩

theorem levels_bounded (k : ℕ) (g : Global k) (β : Code k) (d fuel q : ℕ)
    (hd : 0 < d) (acc : Tables k) :
    let out := foldLevels d (visit k g β) fuel q acc
    out.work ≤ acc.work+fuel*((2*d)*visitBound k) ∧
      out.values.length ≤ acc.values.length+fuel*(2*d) := by
  induction fuel generalizing acc q with
  | zero => simp [foldLevels]
  | succ fuel ih =>
    dsimp only
    rw [foldLevels,foldLevel,Nat.succ_mul fuel ((2*d)*visitBound k),Nat.succ_mul fuel (2*d)]
    have h := visits_bounded k g β (span q) (stride d q) (count d q) 0 acc
    have hs := count_le d q hd
    have hcost := Nat.mul_le_mul_right (visitBound k) hs
    have ht := ih (q+1) (foldBins (visit k g β) (span q) (stride d q) (count d q) 0 acc)
    exact ⟨by omega,by omega⟩

theorem generated_bounded (k : ℕ) (g : Global k) (β : Code k) :
    (generated k g β).work ≤ numberOfModes k*visitBound k ∧
    (generated k g β).values.length ≤ numberOfModes k := by
  let start : Tables k := visit k g β ⟨0,1⟩ ⟨[],0⟩
  let next : Tables k := visit k g β ⟨2^(k-1),1⟩ start
  have h₀ := visit_bounded k g β ⟨0,1⟩ (⟨[],0⟩ : Tables k)
  have h₁ := visit_bounded k g β ⟨2^(k-1),1⟩ start
  have hL : next.values.length = 2 := rfl
  have hpos : 0 < scale k := by unfold scale; positivity
  have h := levels_bounded k g β (scale k) (k-1) 0 hpos next
  have hm := Nat.mul_le_mul_right ((2*scale k)*visitBound k) (Nat.sub_le k 1)
  have hl := Nat.mul_le_mul_right (2*scale k) (Nat.sub_le k 1)
  change start.work ≤ 0+visitBound k at h₀
  change next.work ≤ start.work+visitBound k at h₁
  change (foldLevels (scale k) (visit k g β) (k-1) 0 next).work ≤ (2+k*(2*scale k))*visitBound k ∧
    (foldLevels (scale k) (visit k g β) (k-1) 0 next).values.length ≤ 2+k*(2*scale k)
  rw [Nat.add_mul,Nat.mul_assoc]
  rw [hL] at h
  exact ⟨by omega,by omega⟩

def gathered (k : ℕ) (g : Global k) (β : Code k) : Run (Option (ModalBitReadout.Output (width k))) :=
  let tab := generated k g β
  let collect := ModalBitReadout.collect (2^(k-1)) tab.values (ModalBitReadout.Output.zero _)
  ⟨collect.value,tab.work+collect.work⟩

def gatheredBound (k : ℕ) : ℕ :=
  1+numberOfModes k*(visitBound k+(ModalBitReadout.additionBound (width k)+2))

theorem gathered_bounded (k : ℕ) (g : Global k) (β : Code k) :
    (gathered k g β).work ≤ gatheredBound k := by
  have ⟨h,hL⟩ := generated_bounded k g β
  have ht := ModalBitReadout.collect_bounded (2^(k-1)) (generated k g β).values
    (ModalBitReadout.Output.zero _)
  have he := Nat.mul_le_mul_right (ModalBitReadout.additionBound (width k)+2) hL
  dsimp only [gathered]
  unfold gatheredBound
  rw [Nat.mul_add]
  omega

def execute (k : ℕ) : Run (Option (Code k × Code k)) :=
  if k < 6 then ⟨none,1⟩
  else
    let g := setup k
    let output :=
      chain (symbol k g.value 1) fun ν =>
      chain (shiftRun (2*k) ν) fun β =>
      chain (shiftRun k g.value.one) fun s =>
      chain (gathered k g.value β) (ModalRankReadout.finish s β)
    ⟨output.value,g.work+output.work+32⟩

def totalBound (k : ℕ) : ℕ :=
  phaseSetupBound k+symbolBound k+2*operationBound (width k)+gatheredBound k+
    1+10*(ModalBitReadout.additionBound (width k)+1)+36

theorem execute_bounded (k : ℕ) : (execute k).work ≤ totalBound k := by
  unfold execute
  split
  · unfold totalBound
    dsimp only []
    omega
  · let g := setup k
    have h₀ (β s : Code k) := bind_le _ _ (gathered_bounded k g.value β)
      (ModalRankReadout.finish_bounded s β)
    have h₁ (β : Code k) := bind_le _ _
      (shift_bounded k g.value.one ((by omega : k ≤ 6*k+3).trans (shift_fits k))) (h₀ β)
    have h₂ (ν : Code k) := bind_le _ _
      (shift_bounded (2*k) ν ((by omega : 2*k ≤ 6*k+3).trans (shift_fits k))) h₁
    have h₃ := bind_le (symbol k g.value 1) _ (symbol_bounded k g.value 1) h₂
    have h₄ : g.work ≤ phaseSetupBound k := setup_bounded k
    change g.work+(chain (symbol k g.value 1) (fun ν => chain (shiftRun (2*k) ν)
      (fun β => chain (shiftRun k g.value.one) (fun s =>
        chain (gathered k g.value β) (ModalRankReadout.finish s β))))).work+32 ≤ _
    unfold totalBound
    omega

private def PolynomialWork (f : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ k, f k ≤ c*(k+2)^d

private theorem poly_const (a : ℕ) : PolynomialWork (fun _ => a) :=
  ⟨a,0,fun _ => by simp⟩

private theorem poly_id : PolynomialWork (fun k => k) :=
  ⟨1,1,fun _ => by simp⟩

private theorem poly_add {f g : ℕ → ℕ} (hf : PolynomialWork f) (hg : PolynomialWork g) :
    PolynomialWork (fun k => f k+g k) := by
  obtain ⟨a,e,ha⟩ := hf
  obtain ⟨b,d,hb⟩ := hg
  refine ⟨a+b,max e d,fun k => ?_⟩
  rw [Nat.add_mul]
  have h₀ := Nat.pow_le_pow_right (by omega : 0 < k+2) (le_max_left e d)
  have h₁ := Nat.pow_le_pow_right (by omega : 0 < k+2) (le_max_right e d)
  exact Nat.add_le_add ((ha k).trans (Nat.mul_le_mul_left _ h₀))
    ((hb k).trans (Nat.mul_le_mul_left _ h₁))

private theorem poly_mul {f g : ℕ → ℕ} (hf : PolynomialWork f) (hg : PolynomialWork g) :
    PolynomialWork (fun k => f k*g k) := by
  obtain ⟨a,e,ha⟩ := hf
  obtain ⟨b,d,hb⟩ := hg
  exact ⟨a*b,e+d,fun k => (Nat.mul_le_mul (ha k) (hb k)).trans_eq (by rw [pow_add]; ac_rfl)⟩

private theorem poly_pow {f : ℕ → ℕ} (hf : PolynomialWork f) (n : ℕ) :
    PolynomialWork (fun k => f k^n) := by
  obtain ⟨a,e,ha⟩ := hf
  exact ⟨a^n,e*n,fun k => (Nat.pow_le_pow_left (ha k) _).trans_eq (by rw [mul_pow,pow_mul])⟩


private theorem width_polynomial : PolynomialWork width :=
  poly_mul (poly_const 65536) (poly_pow (poly_add poly_id (poly_const 2)) 2)

private theorem precision_polynomial : PolynomialWork precision :=
  poly_mul (poly_const 4096) (poly_pow (poly_add poly_id (poly_const 2)) 2)

private theorem operation_polynomial : PolynomialWork (fun k => operationBound (width k)) :=
  poly_mul (poly_const 4096) (poly_pow (poly_add width_polynomial (poly_const 1)) 2)

private theorem merge_polynomial : PolynomialWork (fun k => mergeBound (width k)) := by
  have h := poly_add width_polynomial (poly_const 1)
  exact poly_mul (poly_const 4096)
    (poly_add (poly_mul (poly_const 2048) (poly_pow h 2)) (poly_mul (poly_const 512) h))

private theorem phase_polynomial : PolynomialWork phaseBound := by
  have p : PolynomialWork (fun k => PublicRotor.pairBound (width k)) :=
    poly_add (poly_mul (poly_const 8) operation_polynomial) (poly_const 6)
  exact poly_add (poly_const 1) (poly_mul poly_id
    (poly_add (poly_add (poly_mul (poly_const 2) p)
      (poly_mul (poly_const 8) (poly_add width_polynomial (poly_const 1)))) (poly_const 2)))

private theorem setup_polynomial : PolynomialWork phaseSetupBound := by
  have p := poly_add precision_polynomial (poly_const 2)
  have q := poly_add width_polynomial (poly_const 1)
  have half : PolynomialWork (fun k => DyadicHalfAngle.halfBound (precision k)) :=
    poly_mul (poly_const 8192) (poly_pow p 3)
  have sqrt : PolynomialWork (fun k => MeteredSquareRoot.digitBound (width k)) :=
    poly_mul (poly_const 256) (poly_pow q 2)
  have h₀ := poly_add (poly_mul (poly_const 16) p)
    (poly_mul poly_id (poly_add half (poly_const 2)))
  have h₁ := poly_add (poly_add h₀ (poly_const 4)) (poly_const 1)
  have h₂ := poly_add h₁ (poly_mul width_polynomial (poly_add sqrt (poly_const 1)))
  exact poly_add h₂ (poly_mul (poly_const 8) q)

private theorem cell_polynomial : PolynomialWork PublicSegmentSeed.cellBound := by
  have ho : PolynomialWork observationBound :=
    poly_add (poly_add phase_polynomial (poly_mul (poly_const 6) operation_polynomial))
      (poly_const 8)
  exact poly_add (poly_add ho (poly_mul (poly_const 24) operation_polynomial)) (poly_const 64)

private theorem leaf_polynomial : PolynomialWork leafBound :=
  poly_add (poly_add (poly_add (poly_const 2)
    (poly_mul (poly_const 225) (poly_add cell_polynomial (poly_const 68)))) merge_polynomial)
    (poly_const 512)

private theorem seam_polynomial :
    PolynomialWork (fun k => 225*(18*operationBound (width k)+100)) :=
  poly_mul (poly_const 225)
    (poly_add (poly_mul (poly_const 18) operation_polynomial) (poly_const 100))

private theorem connect_polynomial : PolynomialWork connectBound :=
  poly_add (poly_add (poly_add (poly_const 2) seam_polynomial) merge_polynomial) (poly_const 16)

private theorem translate_polynomial : PolynomialWork translateBound := by
  have h : PolynomialWork SegmentBasisRotation.rotateBound :=
    poly_add (poly_const 3) (poly_mul (poly_const 162)
      (poly_add (poly_mul (poly_const 3) operation_polynomial) (poly_const 46)))
  exact poly_add (poly_add phase_polynomial h) (poly_const 17)

private theorem quadrant_polynomial : PolynomialWork quadrantBound := by
  have h : PolynomialWork uniformStep :=
    poly_add
      (poly_add (poly_add translate_polynomial (poly_mul (poly_const 2) connect_polynomial))
        leaf_polynomial) (poly_const 24)
  exact poly_add (poly_add (poly_add (poly_mul (poly_const 3)
    (poly_add leaf_polynomial (poly_const 2))) (poly_mul (poly_const 2) connect_polynomial))
    (poly_mul poly_id h)) (poly_const 4)

private theorem solve_polynomial : PolynomialWork solveBound := by
  have h : PolynomialWork finishBound :=
    poly_add (poly_add (poly_add (poly_add (poly_const 3) seam_polynomial) merge_polynomial)
      operation_polynomial) (poly_const 65)
  exact poly_add (poly_add (poly_add (poly_mul (poly_const 4) quadrant_polynomial)
    (poly_mul (poly_const 3) connect_polynomial)) h) (poly_const 7)

private theorem symbol_polynomial : PolynomialWork symbolBound :=
  poly_add (poly_add phase_polynomial (poly_mul (poly_const 3) operation_polynomial))
    (poly_const 3)

private theorem addition_polynomial : PolynomialWork (fun k => ModalBitReadout.additionBound (width k)) :=
  poly_mul (poly_const 256) (poly_pow (poly_add width_polynomial (poly_const 1)) 2)

private theorem gathered_polynomial : PolynomialWork gatheredBound := by
  have visits : PolynomialWork visitBound :=
    poly_add (poly_add (poly_add symbol_polynomial solve_polynomial) (poly_const 3))
      (poly_mul (poly_const 16) (poly_pow (poly_add width_polynomial (poly_const 1)) 2))
  have size : PolynomialWork numberOfModes :=
    poly_add (poly_const 2) (poly_mul poly_id (poly_mul (poly_const 2)
      (poly_mul (poly_const (2^32)) (poly_add poly_id (poly_const 2)))))
  exact poly_add (poly_const 1) (poly_mul size
    (poly_add visits (poly_add addition_polynomial (poly_const 2))))

private theorem total_polynomial : PolynomialWork totalBound :=
  poly_add (poly_add (poly_add (poly_add (poly_add (poly_add setup_polynomial symbol_polynomial)
    (poly_mul (poly_const 2) operation_polynomial)) gathered_polynomial) (poly_const 1))
    (poly_mul (poly_const 10) (poly_add addition_polynomial (poly_const 1)))) (poly_const 36)

/-- The threshold is chosen before the grid instance. Its quantum side
    includes the layout generation from k and the actual grid circuit. -/
theorem eventual_total :
    ∃ threshold : ℕ, ∀ k ≥ threshold,
      4*((execute k).work+
        (GridCircuit.program k (GridEndToEnd.publicRounds (2^k))).length) < 2^k := by
  obtain ⟨c,d,hd⟩ := total_polynomial
  have ht := (PublicSegmentSchedule.pow_succ_shift d).const_mul (8*(c : ℝ))
  rw [mul_zero] at ht
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max K 24,fun k hk => ?_⟩
  have he := hK k ((le_max_left _ _).trans hk)
  rw [← mul_div_assoc] at he
  have hr := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^k)).1 he
  have htotal := (execute_bounded k).trans (hd k)
  have hc : 8*(execute k).work < 2^k := by
    have hr' : (8*(c : ℝ)*((k : ℝ)+2)^d) < (2 : ℝ)^k := by simpa only [one_mul] using hr
    have hn : (8*c*(k+2)^d : ℕ) < 2^k := by exact_mod_cast hr'
    exact (Nat.mul_le_mul_left 8 htotal).trans_lt (by simpa only [Nat.mul_assoc] using hn)
  have hg := GridEndToEnd.program_length_lt_eighth k ((le_max_right _ _).trans hk)
  omega

end QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReadout
