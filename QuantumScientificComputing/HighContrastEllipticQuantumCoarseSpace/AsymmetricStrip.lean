module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.SymmetricStrip
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Exact port decoder for independently weighted crossing edges


Each crossing has its own value. The same decoder assembles the original
edge stiffness and solves the unit point-injection problem on every
positive table. It applies to asymmetric instances and to finite contrast.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- Interior sections have four individually addressable crossings. -/
abbrev StripCrossing (m : ℕ) := Fin m × (Bool × Bool)

/-- Public contacts, interior crossings, and unit rungs. -/
abbrev StripEdge (m : ℕ) := (Bool × Bool) ⊕ (StripCrossing m ⊕ Fin (m+1))

/-- Longitudinal potential drops and rail half differences are independent
coordinates, after removing the common potential gauge. -/
abbrev StripCoordinate (m : ℕ) := StripSection m ⊕ Fin (m+1)

/-- Every independently specified crossing is used at its original address. -/
@[expose] def crossingConductance {m : ℕ} (w : StripCrossing m → ℝ) :
    StripEdge m → ℝ
  | .inl _ => 1
  | .inr (.inl e) => w e
  | .inr (.inr _) => 1

/-- Potential drop on each of the real edges in the strip coordinates. -/
@[expose] def crossingDropValue {m : ℕ} (x : StripCoordinate m → ℝ) : StripEdge m → ℝ
  | .inl (well, rail) =>
    let i : Fin (m+1) := if well then Fin.last m else 0
    let d : StripSection m := if well then some none else none
    x (.inl d) + (if rail then x (.inr i) else -x (.inr i))
  | .inr (.inl (i, leftRail, rightRail)) =>
    x (.inl (some (some i))) + (if rightRail then x (.inr i.succ) else -x (.inr i.succ)) -
      (if leftRail then x (.inr i.castSucc) else -x (.inr i.castSucc))
  | .inr (.inr j) => 2 * x (.inr j)

/-- The actual edge differences form a linear map. -/
@[expose] def crossingDrop (m : ℕ) : (StripCoordinate m → ℝ) →ₗ[ℝ] (StripEdge m → ℝ) where
  toFun := crossingDropValue
  map_add' x y := by
    funext e
    rcases e with ⟨well, rail⟩ | (⟨i, leftRail, rightRail⟩ | j)
    · cases well <;> cases rail <;> simp [crossingDropValue] <;> ring
    · cases leftRail <;> cases rightRail <;> simp [crossingDropValue] <;> ring
    · simp [crossingDropValue, mul_add]
  map_smul' c x := by
    funext e
    rcases e with ⟨well, rail⟩ | (⟨i, leftRail, rightRail⟩ | j)
    · cases well <;> cases rail <;> simp [crossingDropValue] <;> ring
    · cases leftRail <;> cases rightRail <;> simp [crossingDropValue] <;> ring
    · simp [crossingDropValue]
      ring

/-- The original positive energy with independent coefficients. -/
@[expose] noncomputable def asymmetricStripEnergy {m : ℕ} (w : StripCrossing m → ℝ)
    (x : StripCoordinate m → ℝ) : ℝ :=
  ∑ e, crossingConductance w e * (crossingDrop m x e)^2

/-- The coordinate stiffness operator is assembled from the edge differences. -/
@[expose] noncomputable def asymmetricStripStiffness {m : ℕ} (w : StripCrossing m → ℝ) :
    (StripCoordinate m → ℝ) →ₗ[ℝ] (StripCoordinate m → ℝ) where
  toFun x i := ∑ e, (crossingDrop m (Pi.single i 1) e * crossingConductance w e) * crossingDrop m x e
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring

/-- Pairing the assembled stiffness enumerates the actual physical edges. -/
theorem asymmetricStripStiffness_pair {m : ℕ} (w : StripCrossing m → ℝ)
    (x y : StripCoordinate m → ℝ) :
    (∑ i, x i * asymmetricStripStiffness w y i) =
      ∑ e, crossingConductance w e * (crossingDrop m x e * crossingDrop m y e) := by
  have basis (v : StripCoordinate m → ℝ) : (∑ i, v i • Pi.single i 1) = v := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have expand (e : StripEdge m) :
      (∑ i, x i * crossingDrop m (Pi.single i 1) e) = crossingDrop m x e := by
    have hx := congrArg (fun z => crossingDrop m z e) (basis x)
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
  change (∑ i, x i * ∑ e, _ * crossingDrop m y e) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← expand e, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem crossingDrop_injective (m : ℕ) :
    Function.Injective (crossingDrop m) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have zero := LinearMap.mem_ker.mp hx
  have h (e : StripEdge m) : crossingDropValue x e = 0 := congrFun zero e
  have vertical (j : Fin (m+1)) : x (.inr j) = 0 := by
    have a := h (.inr (.inr j))
    simp only [crossingDropValue] at a
    linarith
  funext i
  rcases i with (- | (- | j)) | j
  · have a := h (.inl (false, true))
    simpa [crossingDropValue, vertical] using a
  · have a := h (.inl (true, true))
    simpa [crossingDropValue, vertical] using a
  · have a := h (.inr (.inl (j, true, true)))
    simpa [crossingDropValue, vertical] using a
  · exact vertical j

private theorem crossingConductance_pos {m : ℕ} (w : StripCrossing m → ℝ)
    (pos : ∀ e, 0 < w e) (e : StripEdge m) : 0 < crossingConductance w e := by
  rcases e with e | (e | e)
  · norm_num [crossingConductance]
  · exact pos e
  · norm_num [crossingConductance]

/-- Strictly positive edge weights give a nonsingular stiffness operator
on the public longitudinal and transverse coordinates. -/
theorem asymmetricStripStiffness_bijective {m : ℕ} (w : StripCrossing m → ℝ)
    (pos : ∀ e, 0 < w e) : Function.Bijective (asymmetricStripStiffness w) := by
  have injective : Function.Injective (asymmetricStripStiffness w) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have zero : asymmetricStripStiffness w x = 0 := LinearMap.mem_ker.mp hx
    have pair := asymmetricStripStiffness_pair w x x
    simp only [zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ← pow_two] at pair
    have drop0 (e : StripEdge m) : crossingDrop m x e = 0 := by
      have he := Finset.single_le_sum (f := fun e => crossingConductance w e * (crossingDrop m x e)^2)
        (fun e (_ : e ∈ Finset.univ) => mul_nonneg (crossingConductance_pos w pos e).le
          (sq_nonneg _)) (Finset.mem_univ e)
      rw [← pair] at he
      by_contra hn
      exact (not_lt_of_ge he) (mul_pos (crossingConductance_pos w pos e) (sq_pos_of_ne_zero hn))
    apply crossingDrop_injective m
    funext e
    simpa using drop0 e
  exact ⟨injective, LinearMap.surjective_of_injective injective⟩

/-- The point injection source pairs with the sum of longitudinal drops. -/
@[expose] def stripPortSource (m : ℕ) : StripCoordinate m → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Solve the actual full strip by one uniform decoder after obtaining its
crossing table. The decoder depends on the oracle only through that table. -/
@[expose] noncomputable def asymmetricStripSolve {m : ℕ} (w : StripCrossing m → ℝ)
    (pos : ∀ e, 0 < w e) : StripCoordinate m → ℝ :=
  (LinearEquiv.ofBijective (asymmetricStripStiffness w)
    (asymmetricStripStiffness_bijective w pos)).symm (stripPortSource m)

/-- The total port voltage drop in the public coordinates. -/
@[expose] noncomputable def stripPortDrop {m : ℕ} (x : StripCoordinate m → ℝ) : ℝ :=
  ∑ i : StripSection m, x (.inl i)

/-- The uniform decoder's resistance and reciprocal conductance, and
their two exact variational characterizations on the original edges. -/
theorem asymmetric_strip_exact_ports {m : ℕ} (w : StripCrossing m → ℝ) (pos : ∀ e, 0 < w e) :
    let u := asymmetricStripSolve w pos
    let I := stripPortDrop u
    let v := fun i => u i / I
    0 < I ∧
      2 * stripPortDrop u - asymmetricStripEnergy w u = I ∧
      (∀ x, 2*stripPortDrop x - asymmetricStripEnergy w x ≤ I) ∧
      stripPortDrop v = 1 ∧ asymmetricStripEnergy w v = 1/I ∧
      ∀ x, stripPortDrop x = 1 → 1/I ≤ asymmetricStripEnergy w x := by
  let u := asymmetricStripSolve w pos
  let I := stripPortDrop u
  let v : StripCoordinate m → ℝ := fun i => u i / I
  have solve : asymmetricStripStiffness w u = stripPortSource m :=
    (LinearEquiv.ofBijective (asymmetricStripStiffness w)
      (asymmetricStripStiffness_bijective w pos)).apply_symm_apply (stripPortSource m)
  have cross (x : StripCoordinate m → ℝ) :
      (∑ e, crossingConductance w e * (crossingDrop m x e * crossingDrop m u e)) =
        stripPortDrop x := by
    rw [← asymmetricStripStiffness_pair w, solve]
    simp only [stripPortDrop, Fintype.sum_sum_type, stripPortSource, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
  have eU : asymmetricStripEnergy w u = I := by
    simpa only [asymmetricStripEnergy, pow_two] using cross u
  have hnon (x : StripCoordinate m → ℝ) : 0 ≤ asymmetricStripEnergy w x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (crossingConductance_pos w pos e).le (sq_nonneg _)
  have hp : 0 < I := by
    by_contra! hi
    have hzero : asymmetricStripEnergy w u = 0 := le_antisymm (eU ▸ hi) (hnon u)
    have hz (e : StripEdge m) : crossingDrop m u e = 0 := by
      have he := Finset.single_le_sum (f := fun e => crossingConductance w e * (crossingDrop m u e)^2)
        (fun e (_ : e ∈ Finset.univ) => mul_nonneg (crossingConductance_pos w pos e).le
          (sq_nonneg _)) (Finset.mem_univ e)
      change _ ≤ asymmetricStripEnergy w u at he
      rw [hzero] at he
      by_contra hn
      exact (not_lt_of_ge he) (mul_pos (crossingConductance_pos w pos e) (sq_pos_of_ne_zero hn))
    have hu0 : u = 0 := crossingDrop_injective m (by funext e; simpa using hz e)
    have bad := congrFun solve (.inl none)
    norm_num [hu0, stripPortSource] at bad
  have gap (x : StripCoordinate m → ℝ) :
      asymmetricStripEnergy w (x-u) = asymmetricStripEnergy w x - 2*stripPortDrop x + I := by
    have expand (e : StripEdge m) :
        crossingConductance w e * (crossingDrop m (x-u) e)^2 =
          crossingConductance w e * (crossingDrop m x e)^2 -
            2*(crossingConductance w e * (crossingDrop m x e * crossingDrop m u e)) +
            crossingConductance w e * (crossingDrop m u e)^2 := by
      simp only [map_sub, Pi.sub_apply]
      ring
    simp only [asymmetricStripEnergy, expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, cross]
    rw [← eU]
    rfl
  have scale (c : ℝ) (x : StripCoordinate m → ℝ) :
      asymmetricStripEnergy w (c • x) = c^2 * asymmetricStripEnergy w x := by
    unfold asymmetricStripEnergy
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  refine ⟨hp, by rw [eU]; ring, fun x => by linarith only [gap x, hnon (x-u)], ?_, ?_, ?_⟩
  · change (∑ i : StripSection m, u (.inl i)/I) = 1
    rw [← Finset.sum_div]
    exact div_self hp.ne'
  · have hv : v = I⁻¹ • u := by
      funext i
      change u i / I = I⁻¹ * u i
      rw [div_eq_mul_inv, mul_comm]
    change asymmetricStripEnergy w v = 1/I
    rw [hv, scale, eU]
    field_simp [hp.ne']
  · intro x hx
    have h := hnon (I • x - u)
    rw [gap, scale] at h
    have hv : stripPortDrop (I • x) = I := by
      simp only [stripPortDrop, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [show (∑ i : StripSection m, x (.inl i)) = 1 from hx, mul_one]
    rw [hv] at h
    apply (div_le_iff₀ hp).mpr
    have h₀ : I*1 ≤ I * (asymmetricStripEnergy w x * I) := by nlinarith only [h]
    have hh := le_of_mul_le_mul_left h₀ hp
    nlinarith

/-- The paid scan queries one coefficient at each supplied address. -/
@[expose] def scanStripCrossings {m : ℕ} {Value : Type*} (oracle : StripCrossing m → Value) :
    List (StripCrossing m) → List (StripCrossing m × Value) × ℕ
  | [] => ([],0)
  | i :: rest =>
    let result := scanStripCrossings oracle rest
    ((i, oracle i) :: result.1, result.2 + 1)

/-- Reading the public address list returns its actual values and costs
exactly one raw lookup per listed crossing. -/
theorem scanStripCrossings_run {m : ℕ} {Value : Type*} (oracle : StripCrossing m → Value)
    (addresses : List (StripCrossing m)) :
    scanStripCrossings oracle addresses =
      (addresses.map fun i => (i, oracle i), addresses.length) := by
  induction addresses with
  | nil => rfl
  | cons i rest ih => simp [scanStripCrossings, ih]

/-- A full table scan uses exactly four queries per interior section,
uniformly over finite encoded crossing values. -/
theorem scanStripCrossings_all (m : ℕ) {Value : Type*} (oracle : StripCrossing m → Value)
    (addresses : List (StripCrossing m)) (unique : addresses.Nodup)
    (covers : ∀ i, i ∈ addresses) :
    scanStripCrossings oracle addresses =
      (addresses.map fun i => (i, oracle i), 4*m) := by
  rw [scanStripCrossings_run]
  congr 1
  have h : addresses.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using covers)
  have length := congrArg Finset.card h
  rw [List.toFinset_card_of_nodup unique, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at length
  omega

/-- The crossing addresses are derived from the public dimensions, with
one slot for each of the four rail pairs in each section. -/
@[expose] def stripAddressEquiv (m : ℕ) : Fin (m*4) ≃ StripCrossing m :=
  (finProdFinEquiv.symm : Fin (m*4) ≃ Fin m × Fin 4).trans
    (Equiv.prodCongr (Equiv.refl _) (((finProdFinEquiv (m := 2) (n := 2)).symm).trans
      (Equiv.prodCongr finTwoEquiv finTwoEquiv)))

/-- The deterministic, input-independent schedule for a complete scan. -/
@[expose] def stripCrossingAddresses (m : ℕ) : List (StripCrossing m) :=
  List.ofFn (stripAddressEquiv m)

/-- Every physical crossing occurs in the schedule. -/
theorem stripCrossingAddresses_contains (m : ℕ) (i : StripCrossing m) :
    i ∈ stripCrossingAddresses m := by
  exact List.mem_ofFn.mpr ⟨(stripAddressEquiv m).symm i, Equiv.apply_symm_apply _ _⟩

private theorem lookupStripCrossing {m : ℕ} {Value : Type*} (oracle : StripCrossing m → Value)
    (addresses : List (StripCrossing m)) (i : StripCrossing m) (hi : i ∈ addresses) :
    ((addresses.map fun j => (j,oracle j)).find? fun p => decide (p.1 = i)) =
      some (i,oracle i) := by
  induction addresses with
  | nil => simp at hi
  | cons j rest ih =>
    by_cases h : j = i
    · subst j
      simp
    · have tail : i ∈ rest := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simpa [h] using ih tail

/-- Recover all input crossing values from the one executed scan.
Only its result list is needed by the subsequent exact port decoder. -/
theorem scanStripCrossings_decode (m : ℕ) {Value : Type*} (oracle : StripCrossing m → Value) :
    let result := scanStripCrossings oracle (stripCrossingAddresses m)
    result.2 = 4*m ∧ ∀ i, (result.1.find? fun p => decide (p.1 = i)) = some (i, oracle i) := by
  dsimp only
  rw [scanStripCrossings_all m oracle (stripCrossingAddresses m)
    (List.nodup_ofFn_ofInjective (stripAddressEquiv m).injective)
    (stripCrossingAddresses_contains m)]
  exact ⟨rfl, fun i => lookupStripCrossing oracle _ i (stripCrossingAddresses_contains m i)⟩

/-- The assembled conductance table is decoded from returned values. The
default is unreachable for the public complete address schedule. -/
@[expose] def decodedCrossingScan (m : ℕ) {Value : Type*} (oracle : StripCrossing m → Value)
    (unpack : Value → ℝ) (i : StripCrossing m) : ℝ :=
  (((scanStripCrossings oracle (stripCrossingAddresses m)).1.find? fun p =>
    decide (p.1 = i)).map fun p => unpack p.2).getD 0

/-- All conductances used by the solver match their input values. -/
theorem decodedCrossingScan_eq (m : ℕ) {Value : Type*} (oracle : StripCrossing m → Value)
    (unpack : Value → ℝ) (i : StripCrossing m) :
    decodedCrossingScan m oracle unpack i = unpack (oracle i) := by
  rw [decodedCrossingScan, (scanStripCrossings_decode m oracle).2 i]
  rfl

/-- A rail-symmetric table, expressed at the original edge addresses, has
exactly the energy of the two-coordinate strip model. -/
theorem asymmetric_strip_reference_energy {m : ℕ} (a : Fin m → ℝ)
    (x : StripCoordinate m → ℝ) :
    asymmetricStripEnergy (fun e => a e.1) x =
      stripDirichletEnergy a (fun i => x (.inl i)) (fun j => x (.inr j)) := by
  have cross (i : Fin m) :
      (∑ p : Bool × Bool, a i * (crossingDrop m x (.inr (.inl (i, p))))^2) =
      a i * ((x (.inl (some (some i))) + x (.inr i.succ) - x (.inr i.castSucc))^2 +
        (x (.inl (some (some i))) - x (.inr i.succ) - x (.inr i.castSucc))^2 +
        (x (.inl (some (some i))) + x (.inr i.succ) + x (.inr i.castSucc))^2 +
        (x (.inl (some (some i))) - x (.inr i.succ) + x (.inr i.castSucc))^2) := by
    simp [Fintype.sum_prod_type, crossingDrop, crossingDropValue]
    ring
  simp only [asymmetricStripEnergy, Fintype.sum_sum_type, crossingConductance, one_mul,
    stripDirichletEnergy]
  rw [Fintype.sum_prod_type (fun e : StripCrossing m => a e.1 *
    (crossingDrop m x (.inr (.inl e)))^2)]
  simp only [cross]
  simp [Fintype.sum_prod_type, crossingDrop, crossingDropValue]
  ring

/-- A fixed common scale per section gives rigorous intervals for both
physical outputs, for arbitrary independent weights inside its bounds. -/
theorem asymmetric_strip_reference_ports {m : ℕ} (a : Fin m → ℝ)
    (w : StripCrossing m → ℝ) (pos : ∀ i, 0 < a i)
    (lo : ∀ e, (3/4 : ℝ) * a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1) :
    let S := 1 + ∑ i, 1/(4*a i)
    let hw : ∀ e, 0 < w e := fun e => lt_of_lt_of_le (by positivity [pos e.1]) (lo e)
    let I := stripPortDrop (asymmetricStripSolve w hw)
    0 < I ∧ (3/4 : ℝ)/S ≤ 1/I ∧ 1/I ≤ 1/S ∧ S ≤ I ∧ I ≤ (4/3 : ℝ)*S := by
  dsimp only
  let hw : ∀ e, 0 < w e := fun e => lt_of_lt_of_le (by positivity [pos e.1]) (lo e)
  let I := stripPortDrop (asymmetricStripSolve w hw)
  let S := 1+ ∑ i, 1/(4*a i)
  have hS : 0 < S := by
    apply add_pos_of_pos_of_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _ => by positivity [pos i]
  have energy (x : StripCoordinate m → ℝ) :
      (3/4 : ℝ) * asymmetricStripEnergy (fun e => a e.1) x ≤ asymmetricStripEnergy w x ∧
        asymmetricStripEnergy w x ≤ asymmetricStripEnergy (fun e => a e.1) x := by
    unfold asymmetricStripEnergy
    rw [Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun e _ => ?_, Finset.sum_le_sum fun e _ => ?_⟩
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rcases e with e | (e | e)
      · norm_num [crossingConductance]
      · exact lo e
      · norm_num [crossingConductance]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rcases e with e | (e | e)
      · rfl
      · exact hi e
      · rfl
  obtain ⟨d, hd, hdval, dmin⟩ := strip_full_minimum a pos
  obtain ⟨hI, _, _, hV, hVval, vmin⟩ := asymmetric_strip_exact_ports w hw
  let x : StripCoordinate m → ℝ := Sum.elim d (fun _ => 0)
  have xval : asymmetricStripEnergy (fun e => a e.1) x = 1/S := by
    simpa only [asymmetric_strip_reference_energy, x, Sum.elim_inl, Sum.elim_inr] using hdval
  have gUpper : 1/I ≤ 1/S := (vmin x hd).trans ((energy x).2.trans_eq xval)
  let v := fun i => asymmetricStripSolve w hw i / I
  have vlow : 1/S ≤ asymmetricStripEnergy (fun e => a e.1) v := by
    rw [asymmetric_strip_reference_energy]
    exact dmin _ hV _
  have gLower : (3/4 : ℝ)/S ≤ 1/I := by
    rw [div_eq_mul_one_div, ← hVval]
    exact (mul_le_mul_of_nonneg_left vlow (by norm_num)).trans (energy v).1
  refine ⟨hI, gLower, gUpper, ?_, ?_⟩
  · exact (one_div_le_one_div hI hS).mp gUpper
  · change I ≤ (4/3 : ℝ)*S
    have h := (div_le_div_iff₀ hS hI).mp gLower
    linarith only [h]

/-- The common reciprocal decoder uses the midpoint of the possible
resistance scales in relative-error coordinates and returns its reciprocal.
It works simultaneously for both ports at relative error 1/6. -/
theorem asymmetric_strip_reference_decoder (S I : ℝ) (hS : 0 < S)
    (low : S ≤ I) (high : I ≤ (4/3 : ℝ)*S) :
    |(7/6 : ℝ)*S - I| ≤ (1/6 : ℝ)*I ∧
      |1/((7/6 : ℝ)*S) - 1/I| ≤ (1/6 : ℝ)*(1/I) := by
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · have hI := hS.trans_le low
    have h : 0 < ((7/6 : ℝ)*S) := by positivity
    rw [abs_le]
    constructor
    · apply (le_of_mul_le_mul_right _ (mul_pos h hI))
      field_simp [h.ne', hI.ne']
      linarith
    · apply (le_of_mul_le_mul_right _ (mul_pos h hI))
      field_simp [h.ne', hI.ne']
      linarith

/-- On a rail-symmetric table the exact asymmetric decoder agrees with the
reference resistance, with every crossing still addressed individually. -/
theorem asymmetric_strip_symmetric_port {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i) :
    stripPortDrop (asymmetricStripSolve (fun e => a e.1) (fun e => pos e.1)) =
      1 + ∑ i, 1/(4*a i) := by
  let w : StripCrossing m → ℝ := fun e => a e.1
  let u := asymmetricStripSolve w (fun e => pos e.1)
  let I := stripPortDrop u
  let S := 1 + ∑ i, 1/(4*a i)
  have hS : 0 < S :=
    add_pos_of_pos_of_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity [pos i])
  obtain ⟨hI, _, _, hv, hval, hmin⟩ := asymmetric_strip_exact_ports w (fun e => pos e.1)
  obtain ⟨x, hx, hxval, hxmin⟩ := strip_full_minimum a pos
  have upper : 1/I ≤ 1/S := by
    have h := hmin (Sum.elim x (fun _ => 0)) hx
    simpa only [w, asymmetric_strip_reference_energy, Sum.elim_inl, Sum.elim_inr, hxval] using h
  have lower : 1/S ≤ 1/I := by
    let v := fun i => u i / I
    have h := hxmin (fun i => v (.inl i)) hv (fun j => v (.inr j))
    rw [← asymmetric_strip_reference_energy] at h
    change asymmetricStripEnergy w v = 1/I at hval
    rw [← hval]
    exact h
  exact le_antisymm ((one_div_le_one_div hS hI).mp lower)
    ((one_div_le_one_div hI hS).mp upper)

/-- The rail-symmetric reference energy is diagonal in longitudinal
drops and rail half differences. -/
@[expose] noncomputable def stripReferenceDiagonal {m : ℕ} (a : Fin m → ℝ) :
    StripCoordinate m → ℝ
  | .inl none => 2
  | .inl (some none) => 2
  | .inl (some (some i)) => 4*a i
  | .inr j => 4 + (if j = 0 then 2 else 0) + (if j = Fin.last m then 2 else 0) +
      ∑ i : Fin m, ((if j = i.castSucc then 4*a i else 0) +
        (if j = i.succ then 4*a i else 0))

/-- Positive reference conductances make every diagonal coordinate positive. -/
theorem strip_reference_diagonal_pos {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i)
    (j : StripCoordinate m) : 0 < stripReferenceDiagonal a j := by
  rcases j with (- | (- | i)) | j
  · norm_num [stripReferenceDiagonal]
  · norm_num [stripReferenceDiagonal]
  · simp only [stripReferenceDiagonal]
    positivity [pos i]
  · have crosses : 0 ≤ ∑ i : Fin m, ((if j = i.castSucc then 4*a i else 0) +
        (if j = i.succ then 4*a i else 0)) := by
      apply Finset.sum_nonneg
      intro i _
      split_ifs <;> positivity [pos i]
    simp only [stripReferenceDiagonal]
    split_ifs <;> linarith

/-- Summing each crossing's two transverse contributions yields the
full diagonal form with the original contact and rung weights. -/
theorem strip_reference_diagonal_form {m : ℕ} (a : Fin m → ℝ) (x : StripCoordinate m → ℝ) :
    asymmetricStripEnergy (fun e => a e.1) x = ∑ j, stripReferenceDiagonal a j * (x j)^2 := by
  let v := fun j : Fin (m+1) => x (.inr j)
  let d := fun i : StripSection m => x (.inl i)
  rw [asymmetric_strip_reference_energy]
  change stripDirichletEnergy a d v = _
  simp only [stripDirichletEnergy, Fintype.sum_sum_type, Fintype.sum_option, stripReferenceDiagonal]
  have cross :
      (∑ i : Fin m, a i * ((d (some (some i)) + v i.succ - v i.castSucc)^2 +
          (d (some (some i)) - v i.succ - v i.castSucc)^2 +
          (d (some (some i)) + v i.succ + v i.castSucc)^2 +
          (d (some (some i)) - v i.succ + v i.castSucc)^2)) =
        (∑ i : Fin m, 4*a i*(d (some (some i)))^2) +
          ∑ i : Fin m, 4*a i*((v i.castSucc)^2+(v i.succ)^2) := by
    simp only [bridge_energy,Finset.sum_add_distrib]
  rw [cross]
  have pick (i : Fin (m+1)) (c : ℝ) :
      (∑ j : Fin (m+1), (if j = i then c else 0) * (v j)^2) = c * (v i)^2 := by
    simp [ite_mul]
  have hrow (j : Fin (m+1)) :
      ((4 + (if j = 0 then 2 else 0) + (if j = Fin.last m then 2 else 0) +
          ∑ i : Fin m, ((if j = i.castSucc then 4*a i else 0) +
            (if j = i.succ then 4*a i else 0))) * (x (.inr j))^2) =
        (2*v j)^2 + (if j = 0 then 2 else 0)*(v j)^2 +
          (if j = Fin.last m then 2 else 0)*(v j)^2 +
          ∑ i : Fin m, ((if j = i.castSucc then 4*a i else 0) * (v j)^2 +
            (if j = i.succ then 4*a i else 0)*(v j)^2) := by
    simp only [Finset.sum_mul, add_mul]
    dsimp [v]
    ring
  have join :
      (∑ j : Fin (m+1), ∑ i : Fin m, ((if j = i.castSucc then 4*a i else 0)*(v j)^2 +
        (if j = i.succ then 4*a i else 0)*(v j)^2)) =
        ∑ i : Fin m, 4*a i*((v i.castSucc)^2+(v i.succ)^2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_add_distrib,pick,mul_add]
  simp only [hrow]
  rw [Finset.sum_add_distrib, join]
  simp only [Finset.sum_add_distrib, pick]
  dsimp [d]
  ring

/-- The normalization obtained from the public reference and the measured
weak-section certificate scales each coordinate by its own reference energy. -/
@[expose] noncomputable def stripNormalizedPotential {m : ℕ} (a : Fin m → ℝ)
    (x : StripCoordinate m → ℝ) (j : StripCoordinate m) : ℝ :=
  x j / Real.sqrt (stripReferenceDiagonal a j)

/-- Diagonal normalization of the actual full asymmetric stiffness gives
a contrast-independent spectral interval, uniformly over all independent crossings. -/
theorem asymmetric_strip_normalized_rayleigh {m : ℕ} (a : Fin m → ℝ) (w : StripCrossing m → ℝ)
    (pos : ∀ i, 0 < a i)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1)
    (x : StripCoordinate m → ℝ) :
    (3/4 : ℝ) * (∑ j, (x j)^2) ≤ asymmetricStripEnergy w (stripNormalizedPotential a x) ∧
      asymmetricStripEnergy w (stripNormalizedPotential a x) ≤ ∑ j, (x j)^2 := by
  let y := stripNormalizedPotential a x
  have ref : asymmetricStripEnergy (fun e => a e.1) y = ∑ j, (x j)^2 := by
    rw [strip_reference_diagonal_form]
    apply Finset.sum_congr rfl
    intro j _
    simp only [y,stripNormalizedPotential,div_pow,
      Real.sq_sqrt (strip_reference_diagonal_pos a pos j).le]
    field_simp [(strip_reference_diagonal_pos a pos j).ne']
  rw [← ref]
  unfold asymmetricStripEnergy
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun e _ => ?_, Finset.sum_le_sum fun e _ => ?_⟩
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases e with e | (e | e)
    · norm_num [crossingConductance]
    · exact lo e
    · norm_num [crossingConductance]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rcases e with e | (e | e)
    · rfl
    · exact hi e
    · rfl

/-- Every original potential is obtained from one normalized coordinate
vector, so the normalization preserves the physical dual readout. -/
theorem strip_normalized_surjective {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i) :
    Function.Surjective (stripNormalizedPotential a) := by
  intro y
  refine ⟨fun j => y j * Real.sqrt (stripReferenceDiagonal a j), ?_⟩
  funext j
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (strip_reference_diagonal_pos a pos j)).ne'

/-- The positive reference gives an invertible diagonal coordinate change. -/
@[expose] noncomputable def stripDiagonalEquiv {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i) :
    (StripCoordinate m → ℝ) ≃ₗ[ℝ] (StripCoordinate m → ℝ) where
  toFun := stripNormalizedPotential a
  invFun x j := x j * Real.sqrt (stripReferenceDiagonal a j)
  left_inv x := by
    funext j
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (strip_reference_diagonal_pos a pos j)).ne'
  right_inv x := by
    funext j
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (strip_reference_diagonal_pos a pos j)).ne'
  map_add' x y := by
    funext j
    simp [stripNormalizedPotential,add_div]
  map_smul' c x := by
    funext j
    simp [stripNormalizedPotential,mul_div_assoc]

/-- The preconditioned stiffness is the original physical operator with
the same diagonal scaling on its input and output. -/
@[expose] noncomputable def stripNormalizedOperator {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ i, 0 < w i) :
    (StripCoordinate m → ℝ) ≃ₗ[ℝ] (StripCoordinate m → ℝ) :=
  (stripDiagonalEquiv a pos).trans
    ((LinearEquiv.ofBijective (asymmetricStripStiffness w)
      (asymmetricStripStiffness_bijective w pw)).trans (stripDiagonalEquiv a pos))

/-- The diagonal map can be moved between the two factors in a port pairing. -/
private theorem strip_diagonal_pair {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i)
    (x y : StripCoordinate m → ℝ) :
    (∑ i, stripDiagonalEquiv a pos x i * y i) =
      ∑ i, x i * stripDiagonalEquiv a pos y i := by
  apply Finset.sum_congr rfl
  intro i _
  change (x i / _)*y i = x i*(y i / _)
  ring

/-- The physical inverse is exactly the inverse moment of the normalized
operator, with the same input vector on preparation and readout. -/
theorem asymmetric_strip_inverse_pair {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ i, 0 < w i) :
    let A := stripNormalizedOperator a pos w pw
    let e := stripDiagonalEquiv a pos (stripPortSource m)
    (∑ j, e j * A.symm e j) = stripPortDrop (asymmetricStripSolve w pw) := by
  dsimp only
  let S := stripDiagonalEquiv a pos
  let B := LinearEquiv.ofBijective (asymmetricStripStiffness w)
    (asymmetricStripStiffness_bijective w pw)
  let A := stripNormalizedOperator a pos w pw
  let e := S (stripPortSource m)
  let x := A.symm e
  have hx : S x = asymmetricStripSolve w pw := by
    apply B.injective
    apply S.injective
    change A x = S (B (B.symm (stripPortSource m)))
    rw [B.apply_symm_apply]
    exact A.apply_symm_apply e
  change (∑ j, S (stripPortSource m) j * x j) = _
  rw [strip_diagonal_pair a pos]
  change (∑ j, stripPortSource m j * (S x) j) = _
  rw [hx]
  simp [stripPortSource, stripPortDrop, Fintype.sum_sum_type]

/-- The normalized matrix quadratic form is the energy on the original
edges with the normalized potentials substituted. -/
theorem asymmetric_strip_normalized_operator_form {m : ℕ} (a : Fin m → ℝ) (pos : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ i, 0 < w i) (x : StripCoordinate m → ℝ) :
    (∑ j, x j * stripNormalizedOperator a pos w pw x j) =
      asymmetricStripEnergy w (stripNormalizedPotential a x) := by
  let S := stripDiagonalEquiv a pos
  change (∑ j, x j * S (asymmetricStripStiffness w (S x)) j) = _
  rw [← strip_diagonal_pair a pos]
  change (∑ j, S x j * asymmetricStripStiffness w (S x) j) = _
  rw [asymmetricStripStiffness_pair]
  simp only [asymmetricStripEnergy, pow_two]
  rfl

/-- The defect of the normalized physical operator. -/
@[expose] noncomputable def stripInverseDefect {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e) :
    (StripCoordinate m → ℝ) →ₗ[ℝ] (StripCoordinate m → ℝ) :=
  LinearMap.id - (stripNormalizedOperator a pa w pw).toLinearMap

/-- A finite Neumann solve with a public cutoff and recursive arithmetic. -/
@[expose] def stripNeumannIterate {ι : Type*} (K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (e : ι → ℝ) :
    ℕ → (ι → ℝ)
  | 0 => 0
  | k+1 => e + K (stripNeumannIterate K e k)

/-- The finite inverse iteration has the exact residual of powers of the
actual normalized stiffness defect, at every public cutoff. -/
theorem strip_neumann_residual {ι : Type*} (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (e : ι → ℝ) (d : ℕ) :
    let K := LinearMap.id - A.toLinearMap
    A.symm e - stripNeumannIterate K e d = (K ^ d) (A.symm e) := by
  dsimp only
  let K := LinearMap.id - A.toLinearMap
  let y := A.symm e
  have h : y = e + K y := by
    change y = e + (y - A y)
    rw [A.apply_symm_apply]
    abel
  change y - stripNeumannIterate K e d = _
  induction d with
  | zero => simp [stripNeumannIterate,y]
  | succ d ih =>
    rw [stripNeumannIterate, pow_succ', Module.End.mul_apply, ← ih, map_sub]
    conv_lhs => lhs; rw [h]
    abel

/-- The normalized reference has identity energy, including the rungs
and both contacts. -/
private theorem strip_reference_normalized_energy {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (x : StripCoordinate m → ℝ) :
    asymmetricStripEnergy (fun e => a e.1) (stripDiagonalEquiv a pa x) = ∑ j, (x j)^2 := by
  have h := asymmetric_strip_normalized_rayleigh a (fun e => a e.1) pa
    (fun e => mul_le_of_le_one_left (pa e.1).le (by norm_num)) (fun _ => le_rfl) x
  have eq (j : StripCoordinate m) :
      stripReferenceDiagonal a j * (stripDiagonalEquiv a pa x j)^2 = (x j)^2 := by
    change _ * ((x j)/Real.sqrt (stripReferenceDiagonal a j))^2 = _
    rw [div_pow,Real.sq_sqrt (strip_reference_diagonal_pos a pa j).le]
    field_simp [(strip_reference_diagonal_pos a pa j).ne']
  rw [strip_reference_diagonal_form]
  simp only [eq]

/-- The defect bilinear form is the energy difference on the original
edges, so its weights are small even at high contrast. -/
theorem strip_inverse_defect_pair {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e) (x y : StripCoordinate m → ℝ) :
    let S := stripDiagonalEquiv a pa
    let K := stripInverseDefect a pa w pw
    (∑ j, x j * K y j) =
      ∑ e, (crossingConductance (fun i => a i.1) e-crossingConductance w e) *
        (crossingDrop m (S x) e * crossingDrop m (S y) e) := by
  dsimp only
  let S := stripDiagonalEquiv a pa
  let r := fun e : StripEdge m => crossingConductance (fun i => a i.1) e
  let A := stripNormalizedOperator a pa w pw
  let D := crossingDrop m
  have quad (v : StripCoordinate m → ℝ) :
      (∑ e, r e*(D (S v) e)^2) = ∑ j, (v j)^2 :=
    strip_reference_normalized_energy a pa v
  have cross :
      (∑ e, r e * (D (S x) e * D (S y) e)) = ∑ j, x j * y j := by
    have h := quad (x+y)
    simp only [map_add,Pi.add_apply] at h
    have square (s t : ℝ) : (s+t)^2 = s^2+2*(s*t)+t^2 := by ring
    simp only [square,mul_add,Finset.sum_add_distrib] at h
    have term (e : StripEdge m) :
        r e * (2 * (D (S x) e * D (S y) e)) = 2 * (r e * (D (S x) e * D (S y) e)) := by ring
    simp only [term,← Finset.mul_sum,quad x,quad y] at h
    linarith
  have stiffness :
      (∑ j, x j * A y j) =
        ∑ e, crossingConductance w e * (D (S x) e * D (S y) e) := by
    change (∑ j, x j * S (asymmetricStripStiffness w (S y)) j) = _
    rw [← strip_diagonal_pair a pa]
    exact asymmetricStripStiffness_pair w (S x) (S y)
  change (∑ j, x j * (y j - A y j)) = _
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,stiffness,← cross]
  rfl

/-- Uniform one-quarter contraction in the squared Euclidean coordinate
norm, derived from the actual edge residual and positive reference. -/
theorem strip_inverse_defect_contraction {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1)
    (y : StripCoordinate m → ℝ) :
    let K := stripInverseDefect a pa w pw
    (∑ j, (K y j)^2) ≤ (1/4 : ℝ)^2 * ∑ j, (y j)^2 := by
  dsimp only
  let S := stripDiagonalEquiv a pa
  let K := stripInverseDefect a pa w pw
  let r := fun e : StripEdge m => crossingConductance (fun i => a i.1) e
  let d := fun e => r e - crossingConductance w e
  let D := crossingDrop m
  have d0 (e : StripEdge m) : 0 ≤ d e := by
    rcases e with e | e | e
    · simp [d,r,crossingConductance]
    · exact sub_nonneg.mpr (hi e)
    · simp [d,r,crossingConductance]
  have d1 (e : StripEdge m) : d e ≤ (1/4 : ℝ)*r e := by
    rcases e with e | e | e
    · norm_num [d,r,crossingConductance]
    · change a e.1 - w e ≤ (1/4 : ℝ)*a e.1
      linarith only [lo e]
    · norm_num [d,r,crossingConductance]
  let g (x : StripCoordinate m → ℝ) (e : StripEdge m) := Real.sqrt (d e) * D (S x) e
  have pair (x z : StripCoordinate m → ℝ) (e : StripEdge m) :
      g x e * g z e = d e * (D (S x) e * D (S z) e) := by
    dsimp only [g]
    calc
      _ = (Real.sqrt (d e))^2 * (D (S x) e * D (S z) e) := by ring
      _ = _ := by rw [Real.sq_sqrt (d0 e)]
  have small (x : StripCoordinate m → ℝ) : (∑ e, (g x e)^2) ≤
      (1/4 : ℝ) * ∑ j, (x j)^2 := by
    rw [← strip_reference_normalized_energy a pa x]
    change (∑ e, (g x e)^2) ≤ (1/4 : ℝ) * ∑ e, r e * (D (S x) e)^2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [pow_two, pair x x, ← pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (d1 e) (sq_nonneg _)
  have nonneg (x : StripCoordinate m → ℝ) : 0 ≤ ∑ e, (g x e)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cauchy := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g (K y)) (g y)).trans
    (mul_le_mul (small (K y)) (small y) (nonneg y) (by positivity))
  have eq := strip_inverse_defect_pair a pa w pw (K y) y
  change (∑ j, K y j * K y j) = ∑ e, d e * (D (S (K y)) e * D (S y) e) at eq
  simp only [pair, ← eq, ← pow_two] at cauchy
  let X : ℝ := ∑ j, (K y j)^2
  let Y : ℝ := ∑ j, (y j)^2
  change X ≤ (1/4 : ℝ)^2 * Y
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : X = 0
  · rw [hz]
    dsimp [Y]
    positivity
  exact le_of_mul_le_mul_right
    (show X*X ≤ ((1/4 : ℝ)^2*Y)*X by nlinarith only [cauchy])
    (lt_of_le_of_ne hX (Ne.symm hz))

/-- A quarter contraction gives the squared residual decay of the
public-cutoff Neumann iterate. -/
private theorem strip_neumann_squared_tail {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (e : ι → ℝ) (d : ℕ)
    (contract : ∀ x : ι → ℝ, let K := LinearMap.id - A.toLinearMap
      (∑ j, (K x j)^2) ≤ (1/4 : ℝ)^2 * ∑ j, (x j)^2) :
    let K := LinearMap.id - A.toLinearMap
    (∑ j, ((A.symm e - stripNeumannIterate K e d) j)^2) ≤
      ((1/4 : ℝ)^d)^2 * ∑ j, (A.symm e j)^2 := by
  dsimp only
  rw [strip_neumann_residual]
  let K := LinearMap.id - A.toLinearMap
  change (∑ j, ((K ^ d) (A.symm e) j)^2) ≤ _
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ (1/4 : ℝ) d, mul_pow]
    exact (contract ((K^d) (A.symm e))).trans
      (by
        have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ (1/4 : ℝ)^2 from by positivity)
        convert h using 1
        ring)

/-- The finite inverse moment gives a uniform relative approximation to the
original asymmetric resistance. The truncation bound depends only on the
public degree and is independent of geometry size and contrast. -/
theorem strip_neumann_relative_tail {m : ℕ} (a : Fin m → ℝ) (pa : ∀ i, 0 < a i)
    (w : StripCrossing m → ℝ) (pw : ∀ e, 0 < w e)
    (lo : ∀ e, (3/4 : ℝ)*a e.1 ≤ w e) (hi : ∀ e, w e ≤ a e.1) (d : ℕ) :
    let e := stripDiagonalEquiv a pa (stripPortSource m)
    let K := stripInverseDefect a pa w pw
    let I := stripPortDrop (asymmetricStripSolve w pw)
    |(∑ j, e j * stripNeumannIterate K e d j) - I| ≤ (4/3 : ℝ)*(1/4 : ℝ)^d * I := by
  dsimp only
  let S := stripDiagonalEquiv a pa
  let A := stripNormalizedOperator a pa w pw
  let e := S (stripPortSource m)
  let K := stripInverseDefect a pa w pw
  let y := A.symm e
  let z := stripNeumannIterate K e d
  let I := stripPortDrop (asymmetricStripSolve w pw)
  let B : ℝ := ∑ j, (e j)^2
  let X : ℝ := ∑ j, (y j)^2
  have Bnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have Xnn : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRay := (asymmetric_strip_normalized_rayleigh a w pa lo hi y).1
  rw [← asymmetric_strip_normalized_operator_form a pa w pw] at hRay
  change (3/4 : ℝ)*X ≤ ∑ j, y j * A y j at hRay
  have sol : A y = e := A.apply_symm_apply e
  rw [sol] at hRay
  have normSol : X ≤ (4/3 : ℝ)^2 * B := by
    by_cases hz : X = 0
    · rw [hz]
      positivity
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y e
    have hs := (sq_le_sq₀ (show 0 ≤ (3/4 : ℝ)*X by positivity)
      (le_trans (by positivity) hRay)).2 hRay
    have h := hs.trans cs
    change ((3/4 : ℝ)*X)^2 ≤ X*B at h
    apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne Xnn (Ne.symm hz))).1
    nlinarith only [h]
  have tail := strip_neumann_squared_tail A e d (strip_inverse_defect_contraction a pa w pw lo hi)
  change (∑ j, ((y-z) j)^2) ≤ ((1/4 : ℝ)^d)^2*X at tail
  have cal : (∑ j, e j * y j) = I := asymmetric_strip_inverse_pair a pa w pw
  have loaded : stripPortDrop (S e) = B := by
    calc
      _ = ∑ j, stripPortSource m j * S e j := by
        simp [stripPortDrop,stripPortSource,Fintype.sum_sum_type]
      _ = B := by
        have pair := (strip_diagonal_pair a pa (stripPortSource m) e).symm
        simpa only [S,e,← pow_two] using pair
  have port : B ≤ I := by
    have opt := (asymmetric_strip_exact_ports w pw).2.2.1 (S e)
    rw [loaded] at opt
    have h := (asymmetric_strip_normalized_rayleigh a w pa lo hi e).2
    change asymmetricStripEnergy w (S e) ≤ B at h
    linarith only [opt,h]
  have errEq : (∑ j, e j * (y-z) j) = I - ∑ j, e j*z j := by
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,cal]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e (y-z)
  rw [errEq] at cs
  have hsq :
      ((∑ j, e j*z j) - I)^2 ≤ ((4/3 : ℝ) * (1/4 : ℝ)^d * B)^2 := by
    have h := cs.trans (mul_le_mul_of_nonneg_left (tail.trans
      (mul_le_mul_of_nonneg_left normSol (sq_nonneg _))) Bnn)
    nlinarith only [h]
  exact (abs_le_of_sq_le_sq hsq (by positivity)).trans
    (mul_le_mul_of_nonneg_left port (by positivity))

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
