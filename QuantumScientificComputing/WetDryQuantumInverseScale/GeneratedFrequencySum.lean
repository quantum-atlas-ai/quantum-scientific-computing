module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedModalReadout
public import QuantumScientificComputing.WetDryQuantumInverseScale.ModalFinalStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The generated frequency stream accounts for exactly n Fourier modes
including zero and Nyquist. Its weighted integer sum fits and succeeds
under the same uniform per-table bound for all scheduled modes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedFrequencySum

open FrequencyBlocks ModalBitReadout
open PublicSegmentSchedule (width)
open GeneratedModalReadout (Tables generated visit)
open PublicSegmentSeed (Code Global makeMode)
open SegmentGenerator (Table payload look)
open SizedSignedRuntime (evaluate)
open ModalFinalStability (add_fits mul_fits)

noncomputable def mass {w : ℕ} (nyquist : ℕ) (xs : List (Bin × Option (Table w 15))) : ℕ :=
  (xs.map fun p => ModalBitReadout.multiplicity nyquist p.1).sum

/-- A frequency-bin visit prepends exactly its public weight. -/
theorem visit_mass (k : ℕ) (g : Global k) (β : Code k) (nyquist : ℕ) (bin : Bin) (acc : Tables k) :
    mass nyquist (visit k g β bin acc).values = ModalBitReadout.multiplicity nyquist bin+mass nyquist acc.values := rfl

/-- A positive band carries twice its width when every visited
    representative lies strictly below Nyquist. -/
theorem fold_mass (k : ℕ) (g : Global k) (β : Code k) (q t fuel off N : ℕ) (acc : Tables k)
    (hq : 0 < q) (hn : 2*q ≤ N) (hm : off+fuel*t < q+t) (_ht : 0 < t)
    (hoff : 0 < fuel → off < q) :
    mass N (foldBins (visit k g β) q t fuel off acc).values =
      mass N acc.values+2*min (fuel*t) (q-off) := by
  induction fuel generalizing off acc with
  | zero => simp [foldBins]
  | succ fuel ih =>
    have hl := hoff (by omega)
    have h0 : q+off ≠ 0 := by omega
    have hN : q+off ≠ N := by omega
    have hnext : 0 < fuel → off+t < q := by
      intro hf
      have hmul := Nat.mul_le_mul_right t (show 1 ≤ fuel by omega)
      rw [Nat.succ_mul] at hm
      omega
    have hstep := ih (off+t) (visit k g β ⟨q+off,min t (q-off)⟩ acc) (by
      rw [Nat.succ_mul] at hm
      omega) hnext
    rw [foldBins,hstep,visit_mass,Nat.succ_mul fuel t]
    have he : ModalBitReadout.multiplicity N ⟨q+off,min t (q-off)⟩ = 2*min t (q-off) := by
      unfold ModalBitReadout.multiplicity
      rw [ite_eq_right (by exact not_or_intro h0 hN)]
    rw [he]
    omega

/-- On one actual level, the mass is the exact number of signed modes
    represented by that level's clipped bins. -/
theorem one_level_mass (k : ℕ) (g : Global k) (β : Code k) (d q N : ℕ)
    (hN : 2*span q ≤ N) (acc : Tables k) :
    mass N (foldLevel d q (visit k g β) acc).values = mass N acc.values+2*span q := by
  have ht := stride_pos d q
  have hq := span_pos q
  have hlo : span q ≤ count d q*stride d q := by
    have h := (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self ((span q-1)/stride d q))
    change span q-1 < count d q*stride d q at h
    omega
  have hhi : count d q*stride d q < span q+stride d q := by
    unfold count
    rw [Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self (span q-1) (stride d q)
    omega
  unfold foldLevel
  rw [fold_mass _ _ _ _ _ _ _ _ _ hq hN (by omega) ht (fun _ => hq),Nat.sub_zero,min_eq_right hlo]

/-- The dyadic shell mass telescopes over the levels of the actual loop. -/
theorem levels_mass (k : ℕ) (g : Global k) (β : Code k) (d fuel q N : ℕ)
    (h : span (q+fuel) ≤ N) (acc : Tables k) :
    mass N (foldLevels d (visit k g β) fuel q acc).values =
      mass N acc.values+2*(span (q+fuel)-span q) := by
  induction fuel generalizing q acc with
  | zero => simp [foldLevels]
  | succ fuel ih =>
    have hp : span (q+1) = 2*span q := by unfold span; rw [pow_succ,Nat.mul_comm]
    have hq : q+1+fuel = q+(fuel+1) := by omega
    have hN : 2*span q ≤ N := by
      rw [← hp]
      exact (Nat.pow_le_pow_right (n := 2) (by decide) (show q+1 ≤ q+(fuel+1) by omega)).trans h
    have hi := ih (q+1) (by rwa [hq]) (foldLevel d q (visit k g β) acc)
    rw [foldLevels,hi,one_level_mass _ _ _ _ _ _ hN,hq,hp]
    have hh : span q ≤ span (q+1+fuel) := Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    have ht : 2*span q ≤ span (q+(fuel+1)) := by
      rw [← hp,← hq]
      exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    omega

/-- The two exceptional modes are counted once, so the mass is exactly n. -/
theorem generated_mass (k : ℕ) (hk : 1 ≤ k) (g : Global k) (β : Code k) :
    mass (2^(k-1)) (generated k g β).values = 2^k := by
  unfold generated
  let N : ℕ := 2^(k-1)
  rw [levels_mass _ _ _ _ _ _ N (by simp [N,span]),visit_mass,visit_mass]
  have h₀ : ModalBitReadout.multiplicity N ⟨0,1⟩ = 1 := by unfold ModalBitReadout.multiplicity; rw [ite_eq_left (Or.inl rfl)]
  have hN : ModalBitReadout.multiplicity N ⟨N,1⟩ = 1 := by unfold ModalBitReadout.multiplicity; rw [ite_eq_left (Or.inr rfl)]
  have hpos : 0 < N := Nat.two_pow_pos _
  have hpow : 2^k = 2*N := by
    have hk' : k-1+1=k := by omega
    calc
      2^k = 2^((k-1)+1) := by rw [hk']
      _ = 2*N := by rw [pow_succ,Nat.mul_comm]
  simp only [Nat.zero_add,span,pow_zero]
  change ModalBitReadout.multiplicity N ⟨N,1⟩+
    (ModalBitReadout.multiplicity N ⟨0,1⟩+mass N [])+2*(N-1) = 2^k
  rw [hN,h₀,hpow]
  have hzero : mass N ([] : List (Bin × Option (Table (width k) 15))) = 0 := rfl
  rw [hzero]
  omega

/-- The runtime aggregation succeeds if each of its actual tables is
    present and bounded. The final bound tracks the exact multiplicities. -/
theorem collect_safe {w : ℕ} (N : ℕ) (xs : List (Bin × Option (Table w 15)))
    (a : Output w) (L : ℤ) (hL : 1 ≤ L)
    (hp : ∀ b out, (b,out) ∈ xs → ∃ tab, out=some tab ∧ |payload tab 13 13| ≤ L)
    (hc : |evaluate a.contactSum.code|+(mass N xs : ℤ)*L < (2 : ℤ)^w) :
    ∃ out, (collect N xs a).value = some out ∧
      |evaluate out.contactSum.code| ≤ |evaluate a.contactSum.code|+(mass N xs : ℤ)*L := by
  have cap (z : ℤ) (h : |z| < (2 : ℤ)^w) : z.natAbs < 2^w := by
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  induction xs generalizing a with
  | nil => exact ⟨a,rfl,by simp [mass]⟩
  | cons pair rest ih =>
    obtain ⟨mode,t⟩ := pair
    obtain ⟨tab,ht,hb⟩ := hp mode t List.mem_cons_self
    subst t
    let m := ModalBitReadout.multiplicity N mode
    have hmas : mass N ((mode,some tab)::rest) = m+mass N rest := rfl
    rw [hmas,Nat.cast_add,add_mul] at hc
    have hm₀ : 0 ≤ (m : ℤ) := Int.natCast_nonneg _
    have hrest : 0 ≤ (mass N rest : ℤ)*L := mul_nonneg (Int.natCast_nonneg _) (by omega)
    have hm : m < 2^w := by
      have h₀ := mul_le_mul_of_nonneg_left hL hm₀
      rw [mul_one] at h₀
      have h₁ := abs_nonneg (evaluate a.contactSum.code)
      exact_mod_cast (show (m : ℤ) < (2 : ℤ)^w by linarith only [h₀,h₁,hrest,hc])
    let cnt := natural w m
    have he : evaluate cnt.code = m := natural_correct w m hm
    have hq : |evaluate cnt.code*evaluate (look tab 13 13).code| ≤ (m : ℤ)*L := by
      rw [he,abs_mul,abs_of_nonneg hm₀]
      exact mul_le_mul_of_nonneg_left hb hm₀
    obtain ⟨mul,hmul,hmul'⟩ := mul_fits cnt (look tab 13 13) (cap _ (by
      have h₁ := abs_nonneg (evaluate a.contactSum.code)
      linarith only [hq,h₁,hrest,hc]))
    have hm' : |evaluate mul.code| ≤ (m : ℤ)*L := by rwa [hmul']
    have hs : |evaluate a.contactSum.code+evaluate mul.code| ≤
        |evaluate a.contactSum.code|+(m : ℤ)*L :=
      (abs_add_le _ _).trans (add_le_add_right hm' _)
    obtain ⟨sum,hsum,hsum'⟩ := add_fits a.contactSum mul (cap _ (by linarith only [hs,hrest,hc]))
    let next : Output w := if mode.first=0 then ⟨look tab 12 12,look tab 14 13,sum⟩
      else {a with contactSum := sum}
    have hnext : (addMode N mode tab a).value = some next := by
      dsimp only [addMode]
      change (ModalBitReadout.multiplySlots (natural w (ModalBitReadout.multiplicity N mode)) (look tab 13 13)).value =
        some mul at hmul
      rw [hmul]
      dsimp only []
      rw [hsum,Option.map_some]
    have hsnext : |evaluate next.contactSum.code| ≤ |evaluate a.contactSum.code|+(m : ℤ)*L := by
      unfold next
      split <;> dsimp only [] <;> rw [hsum'] <;> exact hs
    obtain ⟨out,hout,hw⟩ := ih next
      (fun b o hb => hp b o (List.mem_cons_of_mem _ hb)) (by linarith only [hsnext,hc])
    refine ⟨out,?_,?_⟩
    · simpa only [collect,hnext] using hout
    · rw [hmas,Nat.cast_add,add_mul]
      linarith only [hw,hsnext]


/-- The accumulator prepends representative tables and preserves every
    previous suffix, including the zero mode at the end. -/
theorem foldBins_suffix (k : ℕ) (g : Global k) (β : Code k)
    (n t fuel off : ℕ) (start : Tables k) :
    ∃ pre, (foldBins (visit k g β) n t fuel off start).values = pre++start.values := by
  induction fuel generalizing off start with
  | zero => exact ⟨[],rfl⟩
  | succ f ih =>
    let step := visit k g β ⟨n+off,min t (n-off)⟩ start
    obtain ⟨pre,hpre⟩ := ih (off+t) step
    let head : Bin × Option (Table (width k) 15) := (⟨n+off,min t (n-off)⟩,
      (ModalRankReadout.chain (makeMode k g β ((n+off : ℕ) : ZMod (2^k)))
        (PublicStripGenerator.solveMode k)).value)
    refine ⟨pre++[head],?_⟩
    rw [foldBins,hpre,List.append_assoc]
    simp only [step,GeneratedModalReadout.visit,head,Nat.cast_add,List.cons_append,List.nil_append]

theorem foldLevels_suffix (k : ℕ) (g : Global k) (β : Code k)
    (d fuel q : ℕ) (start : Tables k) :
    ∃ pre, (foldLevels d (visit k g β) fuel q start).values = pre++start.values := by
  induction fuel generalizing q start with
  | zero => exact ⟨[],rfl⟩
  | succ f ih =>
    obtain ⟨p,hp⟩ := foldBins_suffix k g β (span q) (stride d q) (count d q) 0 start
    obtain ⟨r,hr⟩ := ih (q+1) (foldLevel d q (visit k g β) start)
    refine ⟨r++p,?_⟩
    rw [foldLevels,hr,foldLevel,hp,List.append_assoc]

/-- The zero mode is the last table consumed by the accumulation.
    Its position is determined by the real runtime schedule. -/
theorem zero_last (k : ℕ) (g : Global k) (β : Code k) :
    ∃ before, (generated k g β).values = before++
      [(⟨0,1⟩,(ModalRankReadout.chain (makeMode k g β 0)
        (PublicStripGenerator.solveMode k)).value)] := by
  let z : Tables k := visit k g β ⟨0,1⟩ ⟨[],0⟩
  let z' : Tables k := visit k g β ⟨2^(k-1),1⟩ z
  obtain ⟨p,hp⟩ := foldLevels_suffix k g β (scale k) (k-1) 0 z'
  let nyq : Bin × Option (Table (width k) 15) := (⟨2^(k-1),1⟩,(ModalRankReadout.chain
    (makeMode k g β (2^(k-1) : ℕ)) (PublicStripGenerator.solveMode k)).value)
  refine ⟨p++[nyq],?_⟩
  change (foldLevels (scale k) (visit k g β) (k-1) 0 z').values = _
  rw [hp,List.append_assoc]
  simp only [z,z',GeneratedModalReadout.visit,nyq,Nat.cast_zero,List.cons_append,List.nil_append]

/-- At zero frequency the accumulator stores the actual drive and
    mixed entries. This property is independent of the incoming sum. -/
theorem add_zero_mode {w : ℕ} (N : ℕ) (mode : Bin) (tab : Table w 15)
    (a out : Output w) (hz : mode.first=0) (h : (addMode N mode tab a).value = some out) :
    out.drive = look tab 12 12 ∧ out.mixed = look tab 14 13 := by
  dsimp only [addMode] at h
  split at h
  · contradiction
  · rename_i term ht
    cases hs : (SegmentGenerator.addSlots a.contactSum term).value with
    | none => simp [hs] at h
    | some sum =>
      simp only [hs,Option.map_some,ite_eq_left hz] at h
      rw [← Option.some.inj h]
      exact ⟨rfl,rfl⟩

/-- The final zero-mode overwrite selects both zero-mode readouts from
    the same successful run. -/
theorem collect_zero_last {w : ℕ} (N : ℕ) (before : List (Bin × Option (Table w 15)))
    (mode : Bin) (t : Option (Table w 15)) (a out : Output w)
    (hz : mode.first=0) (h : (collect N (before++[(mode,t)]) a).value = some out) :
    ∃ tab, t=some tab ∧ out.drive = look tab 12 12 ∧ out.mixed = look tab 14 13 := by
  induction before generalizing a with
  | nil =>
    cases t with
    | none => contradiction
    | some tab =>
      dsimp only [List.nil_append,collect] at h
      split at h
      · contradiction
      · rename_i next ht
        have h' : next=out := Option.some.inj h
        subst out
        exact ⟨tab,rfl,add_zero_mode N mode tab a next hz ht⟩
  | cons p before ih =>
    obtain ⟨m,t'⟩ := p
    cases t' with
    | none => contradiction
    | some tab =>
      dsimp only [List.cons_append,collect] at h
      split at h
      · contradiction
      · exact ih _ h

/-- The whole weighted phase succeeds without a prefix-success witness,
    once the bounded mode tables from the concrete strip are generated. -/
theorem gathered_safe (k : ℕ) (hk : 1 ≤ k) (g : Global k) (β : Code k) (L : ℤ) (hL : 1 ≤ L)
    (hp : ∀ b out, (b,out) ∈ (generated k g β).values →
      ∃ tab, out=some tab ∧ |payload tab 13 13| ≤ L)
    (cap : (2 : ℤ)^k*L < (2 : ℤ)^(width k)) :
    ∃ out, (GeneratedModalReadout.gathered k g β).value = some out ∧
      |evaluate out.contactSum.code| ≤ (2 : ℤ)^k*L ∧
      ∃ tab, (ModalRankReadout.chain (makeMode k g β 0) (PublicStripGenerator.solveMode k)).value =
        some tab ∧ out.drive = look tab 12 12 ∧ out.mixed = look tab 14 13 := by
  let N := 2^(k-1)
  let vals := (generated k g β).values
  let s₀ := Output.zero (width k)
  have hm : mass N vals = 2^k := generated_mass k hk g β
  have hz : evaluate s₀.contactSum.code = 0 := rfl
  have hr : |evaluate s₀.contactSum.code|+(mass N vals : ℤ)*L < (2 : ℤ)^(width k) := by
    simpa only [hz,abs_zero,zero_add,hm,Nat.cast_pow,Nat.cast_ofNat] using cap
  obtain ⟨out,ho,hb⟩ := collect_safe N vals s₀ L hL hp hr
  obtain ⟨p,hp⟩ := zero_last k g β
  have hsel := collect_zero_last N p ⟨0,1⟩ _ s₀ out rfl (by rw [← hp]; exact ho)
  exact ⟨out,ho,by simpa only [hz,abs_zero,zero_add,hm,Nat.cast_pow,Nat.cast_ofNat] using hb,hsel⟩


/-- The real representative sum with the very same multiplicities as
    the generated integer accumulator. -/
noncomputable def representativeSum {w : ℕ} (N : ℕ) (r : Bin → ℝ)
    (xs : List (Bin × Option (Table w 15))) : ℝ :=
  (xs.map fun p => (ModalBitReadout.multiplicity N p.1 : ℝ)*r p.1).sum

private theorem weight_le_mass {w : ℕ} (N : ℕ) (xs : List (Bin × Option (Table w 15)))
    (p : Bin × Option (Table w 15)) (hp : p ∈ xs) :
    ModalBitReadout.multiplicity N p.1 ≤ mass N xs := by
  induction xs with
  | nil => contradiction
  | cons q rest ih =>
    have he : mass N (q::rest) = ModalBitReadout.multiplicity N q.1+mass N rest := rfl
    rw [he]
    rcases List.mem_cons.mp hp with rfl | hr
    · exact Nat.le_add_right _ _
    · exact (ih hr).trans (Nat.le_add_left _ _)

/-- Errors in scheduled cells are averaged by their exact concrete
    multiplicities. No accuracy is lost in checked accumulation. -/
theorem gathered_error (k : ℕ) (hk : 1 ≤ k) (g : Global k) (β : Code k)
    (out : Output (width k)) (bits : ℕ) (E : ℝ) (r : Bin → ℝ)
    (ho : (GeneratedModalReadout.gathered k g β).value = some out)
    (per_cell : ∀ b t, (b,t) ∈ (generated k g β).values →
      ∃ tab, t=some tab ∧ |(payload tab 13 13 : ℝ)/(2 : ℝ)^bits-r b| ≤ E)
    (capacity : (2 : ℕ)^k < 2^(width k)) :
    |(evaluate out.contactSum.code : ℝ)/(2 : ℝ)^bits/(2 : ℝ)^k-
      representativeSum (2^(k-1)) r (generated k g β).values/(2 : ℝ)^k| ≤ E := by
  let N := 2^(k-1)
  let xs := (generated k g β).values
  let start := Output.zero (width k)
  have hrun : (collect N xs start).value = some out := ho
  have hmass : mass N xs = 2^k := generated_mass k hk g β
  have hw (b : Bin) (t : Option (Table (width k) 15)) (hm : (b,t) ∈ xs) :
      ModalBitReadout.multiplicity N b < 2^(width k) := by
    have h := weight_le_mass N xs (b,t) hm
    exact (h.trans_eq hmass).trans_lt capacity
  have hsum := ModalBitReadout.collect_correct N xs start out hrun hw
  have hz : evaluate start.contactSum.code = 0 := rfl
  rw [hz,zero_add] at hsum
  let term := fun p : Bin × Option (Table (width k) 15) =>
    (p.2.map fun tab => (ModalBitReadout.multiplicity N p.1 : ℤ)*payload tab 13 13).getD 0
  change evaluate out.contactSum.code = (xs.map term).sum at hsum
  have hb (ys : List (Bin × Option (Table (width k) 15)))
      (hys : ∀ p, p∈ys → ∃ tab, p.2=some tab ∧
        |(payload tab 13 13 : ℝ)/(2 : ℝ)^bits-r p.1| ≤ E) :
      |(((ys.map term).sum : ℤ) : ℝ)/(2 : ℝ)^bits-representativeSum N r ys| ≤
        (mass N ys : ℝ)*E := by
    induction ys with
    | nil => simp [mass,representativeSum]
    | cons p rest ih =>
      obtain ⟨tab,ht,he⟩ := hys p List.mem_cons_self
      have hr := ih (fun q hq => hys q (List.mem_cons_of_mem _ hq))
      let m := ModalBitReadout.multiplicity N p.1
      have hm : 0 ≤ (m : ℝ) := by positivity
      have hterm : term p = (m : ℤ)*payload tab 13 13 := by simp only [term,m,ht,Option.map_some,Option.getD_some]
      have hmass' : mass N (p::rest) = m+mass N rest := rfl
      have hrep : representativeSum N r (p::rest) = (m : ℝ)*r p.1+representativeSum N r rest := rfl
      rw [List.map_cons,List.sum_cons,hterm,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,
        hrep,hmass',Nat.cast_add,add_mul]
      rw [show (m : ℝ)*(payload tab 13 13 : ℝ)/(2 : ℝ)^bits+
        (↑((rest.map term).sum) : ℝ)/(2 : ℝ)^bits-((m : ℝ)*r p.1+representativeSum N r rest) =
        (m : ℝ)*((payload tab 13 13 : ℝ)/(2 : ℝ)^bits-r p.1)+
          ((↑((rest.map term).sum) : ℝ)/(2 : ℝ)^bits-representativeSum N r rest) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hm]
      exact add_le_add (mul_le_mul_of_nonneg_left he hm) hr
  have he := hb xs (fun p hp => per_cell p.1 p.2 hp)
  rw [← hsum,hmass,Nat.cast_pow,Nat.cast_ofNat] at he
  change |(evaluate out.contactSum.code : ℝ)/(2 : ℝ)^bits/(2 : ℝ)^k-
    representativeSum N r xs/(2 : ℝ)^k| ≤ E
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2 : ℝ)^k)]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm E] using he)


/-- Each table in the generated stream belongs to its actual record
    command at the attached public address. -/
theorem generated_members (k : ℕ) (g : Global k) (β : Code k) :
    ∀ b t, (b,t) ∈ (generated k g β).values →
      t = (ModalRankReadout.chain (makeMode k g β (b.first : ZMod (2^k)))
        (PublicStripGenerator.solveMode k)).value := by
  let good := fun acc : Tables k => ∀ b t, (b,t) ∈ acc.values →
    t = (ModalRankReadout.chain (makeMode k g β (b.first : ZMod (2^k)))
      (PublicStripGenerator.solveMode k)).value
  have step (acc : Tables k) (b : Bin) (ha : good acc) : good (visit k g β b acc) := by
    intro mode out hm
    rcases List.mem_cons.mp hm with he | he
    · exact (congrArg Prod.snd he).trans (congrArg (fun q : Bin =>
        (ModalRankReadout.chain (makeMode k g β (q.first : ZMod (2^k)))
          (PublicStripGenerator.solveMode k)).value) (congrArg Prod.fst he).symm)
    · exact ha _ _ he
  have bins (d t fuel off : ℕ) (a : Tables k) (ha : good a) :
      good (foldBins (visit k g β) d t fuel off a) := by
    induction fuel generalizing off a with
    | zero => exact ha
    | succ fuel ih => exact ih _ _ (step a _ ha)
  have levels (d fuel q : ℕ) (a : Tables k) (ha : good a) :
      good (foldLevels d (visit k g β) fuel q a) := by
    induction fuel generalizing q a with
    | zero => exact ha
    | succ fuel ih => exact ih (q+1) _ (bins _ _ _ _ a ha)
  exact levels (scale k) (k-1) 0 _ (step _ _ (step _ _ (fun _ _ h => by cases h)))

end QuantumScientificComputing.WetDryQuantumInverseScale.GeneratedFrequencySum
