module

public import QuantumScientificComputing.WetDryQuantumInverseScale.GridPhysical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

The zero-address sign in the diffusion operation is compiled to X, Toffoli
and Z on an explicit scratch tape. Sign and scratch are checked on every row.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.WetDryQuantumInverseScale.GridCircuit

/-- Address bits and clean prefix bits have distinct wire addresses. -/
inductive Wire
  | row (index : ℕ)
  | scratch (index : ℕ)
  deriving DecidableEq

/-- Signed computational-basis action, including all scratch bits. -/
structure BasisState where
  bit : Wire → Bool
  negative : Bool

/-- Each costed gate acts on at most three specified wires. -/
inductive Gate
  | x (target : Wire)
  | ccx (control₀ control₁ target : Wire)
  | z (control : Wire)
  deriving DecidableEq

/-- The exact signed basis semantics for X, Toffoli, and Z. -/
def Gate.apply : Gate → BasisState → BasisState
  | .x a, s => {s with bit := Function.update s.bit a (!(s.bit a))}
  | .ccx a b c, s =>
      {s with bit := Function.update s.bit c (s.bit c ^^ (s.bit a && s.bit b))}
  | .z a, s => {s with negative := s.negative ^^ s.bit a}

/-- Sequential composition interprets every instruction of the tape. -/
def execute (run : List Gate) (s : BasisState) : BasisState :=
  run.foldl (fun state gate => gate.apply state) s

theorem execute_append (a b : List Gate) (s : BasisState) :
    execute (a ++ b) s = execute b (execute a s) :=
  List.foldl_append

/-- A negative-control Toffoli, with both X gates in the charged program. -/
def zeroStep (i : ℕ) : List Gate :=
  [.x (.row i), .ccx (.scratch i) (.row i) (.scratch (i+1)), .x (.row i)]

theorem zeroStep_action (i : ℕ) (s : BasisState) :
    execute (zeroStep i) s =
      {s with bit := (Function.update s.bit (.scratch (i+1))
        (s.bit (.scratch (i+1)) ^^ (s.bit (.scratch i) && !(s.bit (.row i)))))} := by
  simp only [execute, zeroStep, List.foldl_cons, List.foldl_nil, Gate.apply]
  congr 1
  funext w
  by_cases hr : w = .row i
  · subst w
    simp
  · by_cases hp : w = .scratch (i+1)
    · subst w
      simp
    · simp [Function.update_of_ne hr, Function.update_of_ne hp]

theorem zeroStep_involution (i : ℕ) : Function.Involutive (execute (zeroStep i)) := by
  intro s
  rw [zeroStep_action, zeroStep_action]
  congr 1
  funext w
  by_cases h : w = .scratch (i+1)
  · subst w
    have hn : Wire.scratch i ≠ Wire.scratch (i+1) := by simp
    simp [hn]
  · simp [Function.update_of_ne h]

/-- Prefix computation starts by setting the empty conjunction to true. -/
def prefixProgram : ℕ → List Gate
  | 0 => [.x (.scratch 0)]
  | i+1 => prefixProgram i ++ zeroStep i

/-- Each gate of a negative control is executed in reverse order on cleanup. -/
def cleanupProgram : ℕ → List Gate
  | 0 => [.x (.scratch 0)]
  | i+1 => zeroStep i ++ cleanupProgram i

theorem cleanupProgram_inverse (k : ℕ) (s : BasisState) :
    execute (cleanupProgram k) (execute (prefixProgram k) s) = s := by
  induction k with
  | zero =>
    simp only [cleanupProgram, prefixProgram, execute, List.foldl_cons, List.foldl_nil, Gate.apply]
    congr 1
    funext w
    by_cases h : w = .scratch 0
    · subst w
      simp
    · simp [Function.update_of_ne h]
  | succ k ih =>
    rw [cleanupProgram, prefixProgram, execute_append, execute_append, zeroStep_involution, ih]

/-- The given row and initially clean scratch, with arbitrary input sign. -/
def input (row : ℕ → Bool) (negative : Bool) : BasisState :=
  ⟨fun w => match w with | .row i => row i | .scratch _ => false, negative⟩

/-- Boolean zero detector for the first `k` wires. -/
def zeroOn (row : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => zeroOn row k && !(row k)

theorem prefixProgram_bits (row : ℕ → Bool) (negative : Bool) (k : ℕ) :
    let out := execute (prefixProgram k) (input row negative)
    (∀ i, out.bit (.row i) = row i) ∧ out.bit (.scratch k) = zeroOn row k ∧
    (∀ i > k, out.bit (.scratch i) = false) := by
  induction k with
  | zero =>
    dsimp only [prefixProgram, execute, List.foldl_cons, List.foldl_nil, Gate.apply]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp [input]
    · simp [input, zeroOn]
    · have hn : Wire.scratch i ≠ Wire.scratch 0 := by simpa using (Nat.ne_of_gt hi)
      simp [input, Function.update_of_ne hn]
  | succ k ih =>
    dsimp only at ih ⊢
    obtain ⟨hrow,hcur,hafter⟩ := ih
    rw [prefixProgram, execute_append, zeroStep_action]
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp [hrow]
    · simp [hrow, hcur, hafter (k+1) (by omega), zeroOn]
    · have hn : Wire.scratch i ≠ Wire.scratch (k+1) := by
        simpa using (Nat.ne_of_gt hi)
      simpa only [Function.update_of_ne hn] using hafter i (by omega)

theorem zeroOn_iff (row : ℕ → Bool) (k : ℕ) :
    zeroOn row k = true ↔ ∀ i < k, row i = false := by
  induction k with
  | zero => simp [zeroOn]
  | succ k ih =>
    rw [zeroOn, Bool.and_eq_true, ih]
    simp only [Bool.not_eq_true']
    constructor
    · rintro ⟨h, hk⟩ i hi
      have : i < k ∨ i = k := by omega
      rcases this with hlt | rfl
      · exact h i hlt
      · exact hk
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Prefix computation, one Z on the final scratch bit, then uncomputation. -/
def zeroPhase (k : ℕ) : List Gate :=
  prefixProgram k ++ [.z (.scratch k)] ++ cleanupProgram k

private theorem zeroStep_sign (i : ℕ) (s : BasisState) (b : Bool) :
    execute (zeroStep i) {s with negative := b} =
      {execute (zeroStep i) s with negative := b} := by
  rw [zeroStep_action, zeroStep_action]

private theorem prefixProgram_sign (k : ℕ) (s : BasisState) (b : Bool) :
    execute (prefixProgram k) {s with negative := b} =
      {execute (prefixProgram k) s with negative := b} := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixProgram, execute_append, execute_append, ih, zeroStep_sign]

private theorem prefixProgram_negative (k : ℕ) (s : BasisState) :
    (execute (prefixProgram k) s).negative = s.negative := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefixProgram, execute_append, zeroStep_action]; exact ih

/-- Exact row preservation, clean scratch, and the required conditional sign. -/
theorem zeroPhase_action (row : ℕ → Bool) (negative : Bool) (k : ℕ) :
    execute (zeroPhase k) (input row negative) = input row (negative ^^ zeroOn row k) := by
  have hbits := (prefixProgram_bits row negative k).2.1
  have hsign := prefixProgram_negative k (input row negative)
  rw [zeroPhase, execute_append, execute_append]
  change execute (cleanupProgram k)
    {execute (prefixProgram k) (input row negative) with
      negative := (execute (prefixProgram k) (input row negative)).negative ^^
        (execute (prefixProgram k) (input row negative)).bit (.scratch k)} = _
  rw [hsign, hbits, ← prefixProgram_sign, cleanupProgram_inverse]
  rfl

/-- The computed scratch and its cleanup are charged, including negative controls. -/
theorem zeroPhase_length (k : ℕ) : (zeroPhase k).length = 6*k+3 := by
  have hprefix (k : ℕ) : (prefixProgram k).length = 3*k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [prefixProgram, List.length_append, ih]; change _ + 3 = _; omega
  have hcleanup (k : ℕ) : (cleanupProgram k).length = 3*k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [cleanupProgram, List.length_append, ih]; change 3 + _ = _; omega
  simp only [zeroPhase, List.length_append, List.length_cons, List.length_nil, hprefix, hcleanup]
  omega

open Real
open scoped BigOperators

/-- Fixed-size row register, ordered from the leading bit downwards. -/
abbrev Row : ℕ → Type
  | 0 => Unit
  | k+1 => Bool × Row k

instance rowFintype (k : ℕ) : Fintype (Row k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI : Fintype (Row k) := ih
    exact inferInstanceAs (Fintype (Bool × Row k))

instance rowDecidableEq (k : ℕ) : DecidableEq (Row k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih =>
    letI : DecidableEq (Row k) := ih
    exact inferInstanceAs (DecidableEq (Bool × Row k))

/-- Convert the leading bit to a choice of the lower or upper half. -/
def splitIndex (A : Type) : (Bool × A) ≃ A ⊕ A where
  toFun p := if p.1 then .inr p.2 else .inl p.2
  invFun := Sum.elim (false, ·) (true, ·)
  left_inv p := by rcases p with ⟨b,a⟩; cases b <;> rfl
  right_inv p := by cases p <;> rfl

/-- Executable binary indexing for the actual modular row labels. -/
def rowFin : (k : ℕ) → Row k ≃ Fin (2^k)
  | 0 => ⟨fun _ => 0, fun _ => (), fun u => by cases u; rfl,
      fun i => Fin.ext (by have hi := i.isLt; omega)⟩
  | k+1 =>
    (Equiv.prodCongr (Equiv.refl Bool) (rowFin k)).trans <|
      (splitIndex (Fin (2^k))).trans <| finSumFinEquiv.trans <|
        finCongr (by rw [pow_succ, mul_two])

/-- The one-bit sign in the Hadamard matrix. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- Apply one Hadamard to each wire. At the recursive step the smaller
    circuit is tensored by the identity on the leading wire, then a single
    Hadamard mixes the two leading-bit amplitudes at each remaining address. -/
noncomputable def had : (k : ℕ) → (Row k → ℝ) → Row k → ℝ
  | 0, f => f
  | k+1, f => fun (b, r) =>
      (had k (fun r => f (false,r)) r + bitSign b * had k (fun r => f (true,r)) r) / √2

theorem had_add (k : ℕ) (f g : Row k → ℝ) :
    had k (fun r => f r + g r) = fun r => had k f r + had k g r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r
    obtain ⟨b,r⟩ := r
    simp only [had, ih]
    ring

theorem had_scale (k : ℕ) (c : ℝ) (f : Row k → ℝ) :
    had k (fun r => c * f r) = fun r => c * had k f r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r
    obtain ⟨b,r⟩ := r
    simp only [had, ih]
    ring

theorem had_involution (k : ℕ) (f : Row k → ℝ) :
    had k (had k f) = f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext a
    obtain ⟨b,r⟩ := a
    have hbranch (j : Bool) :
        (fun t => had (k+1) f (j,t)) = fun t =>
          (1/√2 : ℝ) * (had k (fun s => f (false,s)) t +
            bitSign j * had k (fun s => f (true,s)) t) := by
      funext t
      simp only [had]
      ring
    change (had k (fun t => had (k+1) f (false,t)) r +
      bitSign b * had k (fun t => had (k+1) f (true,t)) r) / √2 = _
    rw [hbranch false, hbranch true, had_scale, had_scale, had_add, had_add,
      had_scale, had_scale, ih, ih]
    have hp : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
    have hs : (√2 : ℝ)^2=2 := sq_sqrt (by norm_num)
    cases b <;> simp only [bitSign, Bool.false_eq_true, ite_false, ite_true] <;>
      field_simp <;> rw [hs] <;> ring

/-- Zero is a basis vector with a false leading bit at every level. -/
def zeroRow : (k : ℕ) → Row k
  | 0 => ()
  | k+1 => (false, zeroRow k)

/-- Every wire of the finite row is readable on the scratch circuit tape. -/
def rowBit : (k : ℕ) → Row k → ℕ → Bool
  | 0, _, _ => false
  | _+1, r, 0 => r.1
  | k+1, r, i+1 => rowBit k r.2 i

theorem rowBit_zero_iff (k : ℕ) (r : Row k) :
    (∀ i < k, rowBit k r i = false) ↔ r = zeroRow k := by
  induction k with
  | zero => cases r; simp [zeroRow]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    constructor
    · intro h
      have hb : b = false := h 0 (Nat.succ_pos _)
      have ht := (ih r).1 (fun i hi => h (i+1) (by omega))
      subst b
      subst r
      rfl
    · rintro ⟨⟩ i hi
      cases i with
      | zero => rfl
      | succ i => exact (ih (zeroRow k)).2 rfl i (by omega)

/-- The delta amplitude at the zero row. -/
noncomputable def atZero (k : ℕ) (r : Row k) : ℝ :=
  if r = zeroRow k then 1 else 0

theorem had_zero (k : ℕ) (r : Row k) :
    had k (atZero k) r = (1/√2 : ℝ)^k := by
  induction k with
  | zero => cases r; simp [atZero, zeroRow, had]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    have hf : (fun a => atZero (k+1) (false,a)) = atZero k := by
      funext a
      simp [atZero, zeroRow, Prod.mk.injEq]
    have ht : (fun a => atZero (k+1) (true,a)) = (fun _ => 0 : Row k → ℝ) := by
      funext a
      simp [atZero, zeroRow, Prod.mk.injEq]
    have hz : had k (fun _ => 0 : Row k → ℝ) = (fun _ => 0) := by
      simpa only [zero_mul] using had_scale k 0 (atZero k)
    simp only [had, hf, ht, hz, ih, mul_zero, add_zero, pow_succ]
    ring

theorem had_read_zero (k : ℕ) (f : Row k → ℝ) :
    had k f (zeroRow k) = (1/√2 : ℝ)^k * ∑ r, f r := by
  induction k with
  | zero =>
    change f () = (1/√2 : ℝ)^0 * ∑ r : Unit, f r
    simp
  | succ k ih =>
    change (had k (fun r => f (false,r)) (zeroRow k) +
      bitSign false * had k (fun r => f (true,r)) (zeroRow k)) / √2 = _
    rw [ih, ih, pow_succ]
    change _ = _ * (∑ r : Bool × Row k, f r)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [bitSign, Bool.false_eq_true, ite_false]
    ring

/-- The emitted signed-basis subcircuit acts on arbitrary real amplitudes by
    the linear extension of its actual conditional sign. -/
noncomputable def amplitudePhase (k : ℕ) (f : Row k → ℝ) : Row k → ℝ :=
  fun r => bitSign (execute (zeroPhase k) (input (rowBit k r) false)).negative * f r

theorem amplitudePhase_eq (k : ℕ) (f : Row k → ℝ) :
    amplitudePhase k f = fun r => f r - 2 * f (zeroRow k) * atZero k r := by
  funext r
  have hz : zeroOn (rowBit k r) k = true ↔ r = zeroRow k :=
    (zeroOn_iff _ _).trans (rowBit_zero_iff _ _)
  rw [amplitudePhase, zeroPhase_action]
  change bitSign (false ^^ zeroOn (rowBit k r) k) * f r = _
  by_cases h : r = zeroRow k
  · rw [hz.2 h]
    simp [h, bitSign, atZero]
    ring
  · have hf : zeroOn (rowBit k r) k = false := by
      cases h' : zeroOn (rowBit k r) k
      · rfl
      · exact (h (hz.1 h')).elim
    simp [h, bitSign, atZero, hf]

/-- The physical sequence H, scratch sign, H realizes the row reflection up
    to a global sign. That sign has no effect on the measurement distribution. -/
theorem had_zeroPhase_had (k : ℕ) (f : Row k → ℝ) (r : Row k) :
    had k (amplitudePhase k (had k f)) r =
      f r - (2/(2 : ℝ)^k)*(∑ j, f j) := by
  rw [amplitudePhase_eq]
  have hfun : (fun r => had k f r - 2 * had k f (zeroRow k) * atZero k r) =
      fun r => had k f r + (-(2 * had k f (zeroRow k))) * atZero k r := by
    funext i
    ring
  rw [hfun, had_add, had_scale, had_involution]
  change f r + (-(2*had k f (zeroRow k))) * had k (atZero k) r = _
  rw [had_read_zero, had_zero]
  have hn : (√2 : ℝ)^2=2 := sq_sqrt (by norm_num)
  have hs : (1/√2 : ℝ)^k * (1/√2 : ℝ)^k = 1/(2 : ℝ)^k := by
    rw [← mul_pow, ← pow_two, div_pow, one_pow, hn, div_pow, one_pow]
  calc
    _ = f r - 2 * ((1/√2 : ℝ)^k * (1/√2 : ℝ)^k) * (∑ j, f j) := by ring
    _ = _ := by rw [hs]; ring

open GridOracle

/-- Connect leading-bit addressing to the physical row of the original XOR
    register. The edge direction and horizontal coordinate are hardwired. -/
def rowAddress {n k : ℕ} [NeZero n] (dyadic : n = 2^k) : Row k ≃ ZMod n :=
  (rowFin k).trans ((finCongr dyadic.symm).trans (ZMod.finEquiv n).toEquiv)

/-- Amplitude produced by raw compute, data-bit Z, and raw uncompute.
    The data word is initially zero, as confirmed in `phase_compute_uncompute`. -/
noncomputable def oracleAmplitude {n k : ℕ} [NeZero n] (h : n = 2^k) (mark : Option (ZMod n))
    (f : Row k → ℝ) (r : Row k) : ℝ :=
  let word := xorCall mark (candidate (rowAddress h r)) (fun _ => false)
  bitSign (word 0) * f r

theorem oracleAmplitude_eq {n k : ℕ} [NeZero n] (h : n = 2^k) (mark : Option (ZMod n))
    (f : Row k → ℝ) (r : Row k) :
    oracleAmplitude h mark f r =
      rawPhase mark (f ∘ (rowAddress h).symm) (rowAddress h r) := by
  simp [oracleAmplitude, xorCall, bitSign, rawPhase]

/-- A single diffusion circuit on the actual address register. -/
theorem diffusion_eq {n k : ℕ} [NeZero n] (h : n = 2^k)
    (f : Row k → ℝ) (r : Row k) :
    had k (amplitudePhase k (had k f)) r =
      -(rowReflection (f ∘ (rowAddress h).symm) (rowAddress h r)) := by
  rw [had_zeroPhase_had, rowReflection, Function.comp_apply, Equiv.symm_apply_apply]
  have hs : (∑ j : ZMod n, f ((rowAddress h).symm j)) = ∑ j : Row k, f j :=
    Equiv.sum_comp (rowAddress h).symm f
  simp only [Function.comp_apply]
  rw [hs, h, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Exact real amplitude interpreter for preparation and all search rounds,
    before the final per-bit measurement and XOR verification. -/
noncomputable def compiledSearch {n k : ℕ} [NeZero n] (h : n = 2^k) (mark : Option (ZMod n)) :
    ℕ → Row k → ℝ
  | 0 => had k (atZero k)
  | j+1 => had k (amplitudePhase k (had k (oracleAmplitude h mark (compiledSearch h mark j))))

theorem compiledSearch_eq {n k : ℕ} [NeZero n] (h : n = 2^k)
    (mark : Option (ZMod n)) (j : ℕ) (r : Row k) :
    compiledSearch h mark j r = (-1 : ℝ)^j * rowExecution mark j (rowAddress h r) := by
  induction j generalizing r with
  | zero =>
    rw [compiledSearch, had_zero, pow_zero, one_mul, rowExecution]
    have hr (m : ℕ) : √((2 : ℝ)^m) = (√2 : ℝ)^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ (2 : ℝ), sqrt_mul (by positivity), ih, pow_succ]
    change (1/√2 : ℝ)^k = 1/√(n : ℝ)
    rw [h, Nat.cast_pow, Nat.cast_ofNat, hr, div_pow, one_pow]
  | succ j ih =>
    rw [compiledSearch, diffusion_eq h]
    have hphase :
        oracleAmplitude h mark (compiledSearch h mark j) ∘ (rowAddress h).symm =
          fun y => (-1 : ℝ)^j * rawPhase mark (rowExecution mark j) y := by
      funext y
      simp only [Function.comp_apply, oracleAmplitude, Equiv.apply_symm_apply, ih]
      rw [rawPhase]
      by_cases hy : rawWord mark (candidate y) 0 = true
      · simp [bitSign, xorCall, hy]
      · have hf : rawWord mark (candidate y) 0 = false := Bool.eq_false_iff.mpr hy
        simp [bitSign, xorCall, hf]
    rw [hphase, rowExecution, rowReflection, rowReflection, ← Finset.mul_sum, pow_succ]
    ring

/-- The paid circuit allocates a gate to each address bit and each scratch
    instruction. The raw XOR is the input-model gate applied to its four-bit
    word, not a netlist for the hidden oracle. -/
inductive Primitive
  | basis (gate : Gate)
  | hadamard (wire : ℕ)
  | rawXor
  | dataZ
  | measure (wire : ℕ)
  deriving DecidableEq

/-- Leading-wire Hadamards follow the tensor product order in `had`. -/
def hadProgram (k : ℕ) : List Primitive :=
  ((List.range k).reverse).map .hadamard

/-- One emitted step, including the full scratch gate sequence. -/
def compiledRound (k : ℕ) : List Primitive :=
  [.rawXor, .dataZ, .rawXor] ++ hadProgram k ++
    (zeroPhase k).map .basis ++ hadProgram k

/-- Preparation, all rounds, each measured address bit, and raw verification. -/
def program (k rounds : ℕ) : List Primitive :=
  hadProgram k ++ (List.replicate rounds (compiledRound k)).flatten ++
    (List.range k).map .measure ++ [.rawXor]

theorem program_length (k rounds : ℕ) :
    (program k rounds).length = 2*k+rounds*(8*k+6)+1 := by
  have he : (compiledRound k).length = 8*k+6 := by
    simp [compiledRound, hadProgram, zeroPhase_length]
    omega
  have hr (r : ℕ) : ((List.replicate r (compiledRound k)).flatten).length = r*(8*k+6) := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, he]
      omega
  simp [program, hadProgram, hr]
  omega

theorem program_raw_count (k rounds : ℕ) :
    (program k rounds).count .rawXor = 2*rounds+1 := by
  have noH : (hadProgram k).count .rawXor = 0 := by
    simp [hadProgram, List.count_eq_zero]
  have noZ : ((zeroPhase k).map Primitive.basis).count .rawXor = 0 := by
    simp [List.count_eq_zero]
  have noM : ((List.range k).map Primitive.measure).count .rawXor = 0 := by
    simp [List.count_eq_zero]
  have he : (compiledRound k).count .rawXor = 2 := by
    simp [compiledRound, List.count_append, noH, noZ]
  have hr (r : ℕ) : ((List.replicate r (compiledRound k)).flatten).count .rawXor = 2*r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.count_append, ih, he]
      omega
  simp [program, List.count_append, hr, noH, noM]

/-- One gate sequence works for the whole promised class. Its final raw bit
    is always false on the empty input and certifies every singleton hit. -/
theorem compiled_search_certificate {n k : ℕ} [NeZero n]
    (hn : 32 ≤ n) (h : n = 2^k) :
    let ω := arcsin (1/√(n : ℝ))
    let rounds := ⌊π/(4*ω)⌋₊
    (∀ m : ZMod n, 2/3 ≤ (compiledSearch h (some m) rounds ((rowAddress h).symm m))^2) ∧
    (∀ r : Row k, rawWord none (candidate (rowAddress h r)) 0 = false) ∧
    (program k rounds).count .rawXor = 2*rounds+1 ∧
    (program k rounds).length = 2*k+rounds*(8*k+6)+1 := by
  dsimp only
  obtain ⟨success, empty, _, _⟩ := raw_search_certificate hn k
  refine ⟨fun m => ?_, fun r => empty _, program_raw_count _ _, program_length _ _⟩
  have hs : (((-1 : ℝ)^⌊π/(4*arcsin (1/√(n : ℝ)))⌋₊)^2) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [compiledSearch_eq, Equiv.apply_symm_apply, mul_pow, hs, one_mul]
  exact success m

end QuantumScientificComputing.WetDryQuantumInverseScale.GridCircuit
