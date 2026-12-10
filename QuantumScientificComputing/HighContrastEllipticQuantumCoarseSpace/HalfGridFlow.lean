module

public import QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace.HalfGridImpedance
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Physical unit flow on the grounded half grid


The original row flux is separated into a uniform axial current and a
zero-mean correction. They are orthogonal in the physical edge energy.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
namespace QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace

/-- The free divergence produced by screen and exterior injections, with
the sign corresponding to current flowing from the screen to the well. -/
@[expose] noncomputable def halfBoundaryLoad {W L : ℕ} (ground : HalfVertex W L → Bool)
    (screen well : Fin W → ℝ) (v : HalfFree ground) : ℝ :=
  (if v.val.1 = Fin.last L then screen v.val.2 else 0) -
    (if v.val.1 = 0 then well v.val.2 else 0)

/-- The load pairing evaluates the potential on the actual two faces. -/
theorem halfBoundaryLoad_pair {W L : ℕ} (ground : HalfVertex W L → Bool)
    (screen well : Fin W → ℝ) (u : HalfFree ground → ℝ) :
    (∑ v, u v * halfBoundaryLoad ground screen well v) =
      (∑ j, halfExtend ground u (halfScreen j) * screen j) -
        ∑ j, halfExtend ground u (halfWell j) * well j := by
  have eval (i : Fin (L+1)) (x : Fin W → ℝ) :
      (∑ v : HalfFree ground, u v * (if v.val.1 = i then x v.val.2 else 0)) =
      ∑ j, halfExtend ground u (i,j) * x j := by
    have row (v : HalfFree ground) :
        (if v.val.1 = i then x v.val.2 else 0) =
          ∑ j, if (i,j) = v.val then x j else 0 := by
      rw [Finset.sum_eq_single v.val.2]
      · rcases v with ⟨⟨depth,j⟩, _⟩
        simp [eq_comm]
      · intro j _ hj
        have hn : (i,j) ≠ v.val := fun h => hj (congrArg Prod.snd h)
        simp [hn]
      · simp
    simp_rw [row, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hf : ground (i,j) = false
    · rw [halfExtend, dite_eq_left hf, Finset.sum_eq_single (⟨(i,j),hf⟩ : HalfFree ground)]
      · simp
      · intro z _ hz
        have hn : (i,j) ≠ z.val := fun h => hz (Subtype.ext h.symm)
        simp [hn]
      · simp
    · rw [halfExtend, dite_eq_right hf, zero_mul]
      apply Finset.sum_eq_zero
      intro z _
      have hn : (i,j) ≠ z.val := fun h => hf (h ▸ z.property)
      simp [hn]
  unfold halfBoundaryLoad
  simp only [mul_sub, Finset.sum_sub_distrib, eval]
  rfl

/-- The physical uniform-mode potential grows by 1/W per axial step. -/
@[expose] noncomputable def halfAxialPotential {W L : ℕ} (ground : HalfVertex W L → Bool)
    (v : HalfFree ground) : ℝ := (v.val.1.val : ℝ) / W

private theorem halfAxialPotential_extend {W L : ℕ} (ground : HalfVertex W L → Bool)
    (exterior : ∀ v, ground v = true → v.1 = 0) (v : HalfVertex W L) :
    halfExtend ground (halfAxialPotential ground) v = (v.1.val : ℝ) / W := by
  cases h : ground v
  · simp [halfExtend, halfAxialPotential, h]
  · simp [halfExtend, h, exterior v h]

/-- Every axial edge has the same current and every transverse edge has
zero current in the uniform mode. -/
theorem halfAxialCurrent_apply {W L : ℕ} (ground : HalfVertex W L → Bool)
    (exterior : ∀ v, ground v = true → v.1 = 0) (e : HalfEdge W L) :
    halfGradient ground (halfAxialPotential ground) e =
      e.elim (fun _ => -1/(W : ℝ)) (fun _ => 0) := by
  change halfExtend ground (halfAxialPotential ground) (halfEnds e).1 -
    halfExtend ground (halfAxialPotential ground) (halfEnds e).2 = _
  simp only [halfAxialPotential_extend ground exterior]
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · change (i.val : ℝ)/W - (↑(i.val+1 : ℕ) : ℝ)/W = -1/(W : ℝ)
    push_cast
    ring
  · change (i.val : ℝ)/W - (i.val : ℝ)/W = 0
    exact sub_self _

/-- The axial current supplies equal flux at both ends of each row. -/
theorem halfAxialCurrent_divergence {W L : ℕ} (ground : HalfVertex W L → Bool)
    (exterior : ∀ v, ground v = true → v.1 = 0) :
    halfLaplacian ground (halfAxialPotential ground) =
      halfBoundaryLoad ground (fun _ => 1/(W : ℝ)) (fun _ => 1/(W : ℝ)) := by
  let C := halfGradient ground (halfAxialPotential ground)
  have hPair (u : HalfFree ground → ℝ) :
      (∑ v, u v * halfLaplacian ground (halfAxialPotential ground) v) =
        ∑ v, u v * halfBoundaryLoad ground (fun _ => 1/(W : ℝ)) (fun _ => 1/(W : ℝ)) v := by
    change (∑ v, u v * halfDivergence ground C v) = _
    rw [half_green_identity, halfBoundaryLoad_pair]
    simp only [C, halfAxialCurrent_apply ground exterior, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let v (i : Fin (L+1)) := halfExtend ground u (i,j)
    have htel : (∑ i : Fin L, (v i.succ - v i.castSucc)) = v (Fin.last L) - v 0 := by
      have a := Fin.sum_univ_succ v
      have b := Fin.sum_univ_castSucc v
      rw [Finset.sum_sub_distrib]
      linarith
    change (∑ i : Fin L, (v i.castSucc - v i.succ) * (-1/(W : ℝ))) = _
    have he (i : Fin L) : (v i.castSucc - v i.succ) * (-1/(W : ℝ)) =
        (v i.succ - v i.castSucc) * (1/(W : ℝ)) := by ring
    rw [show halfExtend ground u (halfScreen j) = v (Fin.last L) from rfl,
      show halfExtend ground u (halfWell j) = v 0 from rfl, ← sub_mul]
    simp only [he, ← Finset.sum_mul, htel]
  funext v
  have h := hPair (Pi.single v 1)
  simpa [Pi.single_apply, ite_mul] using h

private theorem halfCenteredLoad_boundary {W L : ℕ} (ground : HalfVertex W L → Bool)
    (f : Fin W → ℝ) :
    halfCenteredLoad ground f =
      halfBoundaryLoad ground (fun j => f j - (∑ k, f k) / (W : ℝ)) (fun _ => 0) := by
  funext v
  change (if v.val.1 = Fin.last L then f v.val.2 - (∑ k, f k) / (W : ℝ) else 0) = _
  simp [halfBoundaryLoad, ite_self]

/-- In physical edge energy the uniform flow is orthogonal to every
centered screen response. -/
theorem half_centered_orthogonal {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true)
    (exterior : ∀ v, ground v = true → v.1 = 0) (f : Fin W → ℝ) :
    (∑ e, halfGradient ground (halfAxialPotential ground) e *
      halfCenteredCurrent ground j₀ hg f e) = 0 := by
  rw [← half_green_identity]
  have hd : halfDivergence ground (halfCenteredCurrent ground j₀ hg f) = halfCenteredLoad ground f :=
    (half_grid_thomson ground j₀ hg (halfCenteredLoad ground f)).1
  rw [hd, halfCenteredLoad_boundary, halfBoundaryLoad_pair]
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j₀.isLt)
  simp only [halfAxialPotential_extend ground exterior, halfScreen, mul_zero,
    Finset.sum_const_zero, sub_zero, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hW.ne']
  ring

/-- The exact uniform energy on one of the physical halves. -/
theorem half_axial_energy {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (exterior : ∀ v, ground v = true → v.1 = 0) :
    (∑ e, (halfGradient ground (halfAxialPotential ground) e)^2) = (L : ℝ)/W := by
  have hW : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j₀.isLt)
  simp only [halfAxialCurrent_apply ground exterior, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  field_simp [hW.ne']

/-- The free-divergence problem for a unit screen profile has the exact
uniform background plus the assembled half-grid impedance. Grounding the
well face or fixing one gauge vertex gives the two boundary conventions. -/
theorem half_physical_thomson {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true)
    (exterior : ∀ v, ground v = true → v.1 = 0) (f : Fin W → ℝ) (mass : ∑ j, f j = 1) :
    let load := halfBoundaryLoad ground f (fun _ => 1/(W : ℝ))
    let value := (L : ℝ)/W + screenForm (halfScreenImpedance ground j₀ hg) f f / 2
    ∃ flow : HalfEdge W L → ℝ, halfDivergence ground flow = load ∧
      (∑ e, (flow e)^2) = value ∧
      ∀ g : HalfEdge W L → ℝ, halfDivergence ground g = load → value ≤ ∑ e, (g e)^2 := by
  let A := halfAxialPotential ground
  let C := halfSolve ground j₀ hg (halfCenteredLoad ground f)
  let load := halfBoundaryLoad ground f (fun _ => 1/(W : ℝ))
  let flow := halfGradient ground (A+C)
  have hC : halfLaplacian ground C = halfCenteredLoad ground f :=
    (half_grid_thomson ground j₀ hg (halfCenteredLoad ground f)).1
  have hd : halfLaplacian ground (A+C) = load := by
    rw [map_add, hC, halfAxialCurrent_divergence ground exterior, halfCenteredLoad_boundary]
    funext v
    simp only [load, halfBoundaryLoad, Pi.add_apply, mass]
    split_ifs <;> ring
  have hsolve : halfSolve ground j₀ hg load = A+C := by
    apply (half_laplacian_bijective ground j₀ hg).1
    rw [hd]
    exact (half_grid_thomson ground j₀ hg load).1
  have energy : (∑ e, (flow e)^2) =
      (L : ℝ)/W + screenForm (halfScreenImpedance ground j₀ hg) f f / 2 := by
    have square (e : HalfEdge W L) : (flow e)^2 =
        (halfGradient ground A e)^2 + (halfCenteredCurrent ground j₀ hg f e)^2 +
          2*(halfGradient ground A e * halfCenteredCurrent ground j₀ hg f e) := by
      simp only [flow, map_add, Pi.add_apply]
      change (halfGradient ground A e + halfCenteredCurrent ground j₀ hg f e)^2 = _
      ring
    have ha : (∑ e, (halfGradient ground A e)^2) = (L : ℝ)/W := half_axial_energy ground j₀ exterior
    have ho : (∑ e, halfGradient ground A e * halfCenteredCurrent ground j₀ hg f e) = 0 :=
      half_centered_orthogonal ground j₀ hg exterior f
    simp only [square, Finset.sum_add_distrib, ← Finset.mul_sum, ha, ho, mul_zero, add_zero]
    rw [halfScreenImpedance_form]
    simp only [← pow_two]
    ring
  refine ⟨flow, hd, energy, fun g hg' => ?_⟩
  have result := (half_grid_thomson ground j₀ hg load).2.2 g hg'
  rw [hsolve] at result
  exact energy ▸ result

/-- Restrict a full-grid flow to the half with the indicated side, and use
the sign convention of a load entering from the screen. -/
@[expose] def restrictHalfFlow {W L : ℕ} (side : Bool) (g : GridEdge W L → ℝ) :
    HalfEdge W L → ℝ
  | .inl a => -g (halfEdgeEmbed side (.inl a))
  | .inr a => if side then g (halfEdgeEmbed side (.inr a)) else -g (halfEdgeEmbed side (.inr a))

/-- Assemble an actual flow with a common signed screen profile. -/
@[expose] def glueHalfFlows {W L : ℕ} (left right : HalfEdge W L → ℝ)
    (f : Fin W → ℝ) : GridEdge W L → ℝ
  | .inl (side,i,j) => if side then -right (.inl (i,j)) else -left (.inl (i,j))
  | .inr (.inl (side,i,j)) => if side then right (.inr (i,j)) else -left (.inr (i,j))
  | .inr (.inr j) => f j

/-- Restriction of an assembled flow recovers its signed half flow. -/
theorem restrictHalfFlow_glue {W L : ℕ} (left right : HalfEdge W L → ℝ) (f : Fin W → ℝ)
    (side : Bool) :
    restrictHalfFlow side (glueHalfFlows left right f) = if side then right else left := by
  funext e
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> cases side <;>
    simp [restrictHalfFlow, glueHalfFlows, halfEdgeEmbed]

/-- The physical energy separates into two exact signed half energies and
the original screen resistance energy. -/
theorem grid_energy_half_profiles {W L : ℕ} (R : ℝ) (openRow : Fin W → Bool)
    (g : GridEdge W L → ℝ) :
    gridEnergy R openRow g =
      (∑ e, (restrictHalfFlow false g e)^2) + (∑ e, (restrictHalfFlow true g e)^2) +
        ∑ j, (if openRow j then 1 else R) * (g (.inr (.inr j)))^2 := by
  rw [grid_energy_split]
  simp only [Fintype.sum_sum_type, restrictHalfFlow, halfEdgeEmbed, Bool.false_eq_true,
    ite_false, ite_true, neg_sq, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- At every prescribed screen trace of mass one, the edge-level grid
minimum agrees with the actual assembled screen energy. -/
theorem grid_fixed_screen_thomson {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true)
    (exterior : ∀ v, ground v = true → v.1 = 0)
    (R : ℝ) (openRow : Fin W → Bool) (f : Fin W → ℝ) (mass : ∑ j, f j = 1) :
    let load := halfBoundaryLoad ground f (fun _ => 1/(W : ℝ))
    let H := halfScreenImpedance ground j₀ hg
    let K := screenImpedance H (fun j => if openRow j then 1 else R)
    let value := 2 * L / (W : ℝ) + screenForm K f f
    ∃ flow : GridEdge W L → ℝ,
      (∀ j, flow (.inr (.inr j)) = f j) ∧
      (∀ side, halfDivergence ground (restrictHalfFlow side flow) = load) ∧
      gridEnergy R openRow flow = value ∧
      ∀ other : GridEdge W L → ℝ, (∀ j, other (.inr (.inr j)) = f j) →
        (∀ side, halfDivergence ground (restrictHalfFlow side other) = load) →
        value ≤ gridEnergy R openRow other := by
  dsimp only
  obtain ⟨a, ha, energy, lower⟩ := half_physical_thomson ground j₀ hg exterior f mass
  let H := halfScreenImpedance ground j₀ hg
  let r : Fin W → ℝ := fun j => if openRow j then 1 else R
  have screen : screenForm (screenImpedance H r) f f =
      screenForm H f f + ∑ j, r j * (f j)^2 := by
    change (∑ j, f j * screenAction (screenImpedance H r) f j) = _
    rw [screenForm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [screenImpedance_action, screenAction]
    ring
  refine ⟨glueHalfFlows a a f, fun _ => rfl, ?_, ?_, ?_⟩
  · intro side
    rw [restrictHalfFlow_glue, ite_self]
    exact ha
  · rw [grid_energy_half_profiles, restrictHalfFlow_glue, restrictHalfFlow_glue, ite_self, ite_self,
      energy]
    change _ = 2 * L / (W : ℝ) + screenForm (screenImpedance H r) f f
    rw [screen]
    simp only [glueHalfFlows, H, r]
    ring
  · intro other trace compatible
    rw [grid_energy_half_profiles]
    change 2 * L / (W : ℝ) + screenForm (screenImpedance H r) f f ≤
      _ + _ + ∑ j, r j * (other (.inr (.inr j)))^2
    simp only [screen, trace, H]
    calc
      _ = ((L : ℝ)/W + screenForm (halfScreenImpedance ground j₀ hg) f f / 2) +
          ((L : ℝ)/W + screenForm (halfScreenImpedance ground j₀ hg) f f / 2) +
            ∑ j, r j * (f j)^2 := by ring
      _ ≤ _ := add_le_add_left (add_le_add (lower _ (compatible false))
        (lower _ (compatible true))) _

/-- The edge-level Kirchhoff equations, as written on the two grounded
halves of the original grid. The screen trace is shared by the two loads. -/
@[expose] noncomputable def gridPortFeasible {W L : ℕ} (ground : HalfVertex W L → Bool)
    (g : GridEdge W L → ℝ) : Prop :=
  let profile := fun j => g (.inr (.inr j))
  (∑ j, profile j) = 1 ∧
    ∀ side, halfDivergence ground (restrictHalfFlow side g) =
      halfBoundaryLoad ground profile (fun _ => 1/(W : ℝ))

/-- The stabilized screen solve also minimizes the original full-grid
resistance energy, with the boundary equations imposed at real vertices. -/
theorem grid_thin_screen_schur {W L : ℕ} [Nonempty (Fin W)]
    (ground : HalfVertex W L → Bool) (j₀ : Fin W) (hg : ground (halfWell j₀) = true)
    (exterior : ∀ v, ground v = true → v.1 = 0)
    (R : ℝ) (hR : 1 < R) (openRow : Fin W → Bool)
    (z y : Fin W → ℝ) (support : ∀ i, openRow i = false → z i = 0) :
    let H := halfScreenImpedance ground j₀ hg
    let c := (W : ℝ)/R + ∑ i, z i
    (∀ i, R * y i + screenAction H y i = z i) →
    (∀ i, openRow i = true → R / (R - 1) * z i + R * (z i - R * y i) = 1) →
    0 < c ∧ ∃ flow : GridEdge W L → ℝ, gridPortFeasible ground flow ∧
      gridEnergy R openRow flow = 2 * L / (W : ℝ) + 1/c ∧
      ∀ g : GridEdge W L → ℝ, gridPortFeasible ground g →
        2 * L / (W : ℝ) + 1/c ≤ gridEnergy R openRow g := by
  dsimp only
  intro response reduced
  have hs : ∀ i, ¬ (openRow i = true) → z i = 0 := by
    intro i hi
    exact support i (Bool.eq_false_iff.mpr hi)
  obtain ⟨positive, f, mass, value, minimum⟩ := grounded_thin_screen_schur ground j₀ hg R hR
    (fun i => openRow i = true) z y hs response reduced
  obtain ⟨flow, profile, equations, energy, _⟩ :=
    grid_fixed_screen_thomson ground j₀ hg exterior R openRow f mass
  have pf : (fun j => flow (.inr (.inr j))) = f := funext profile
  refine ⟨positive, flow, ?_, energy.trans value, fun g hg' => ?_⟩
  · unfold gridPortFeasible
    rw [pf]
    exact ⟨mass, equations⟩
  · let gTrace := fun j => g (.inr (.inr j))
    obtain ⟨massG, eqG⟩ := hg'
    obtain ⟨_, _, _, _, hmin⟩ :=
      grid_fixed_screen_thomson ground j₀ hg exterior R openRow gTrace massG
    exact (minimum gTrace massG).trans (hmin g (fun _ => rfl) eqG)

/-- The accumulated transverse load to the left of a row boundary. -/
@[expose] noncomputable def halfPrefix {W : ℕ} (d : Fin W → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin W => j.val < k), d j

/-- A prefix increases by the load of the newly included row. -/
private theorem halfPrefix_step {W : ℕ} (d : Fin W → ℝ) (j : Fin W) :
    halfPrefix d (j.val+1) = halfPrefix d j.val + d j := by
  have ht : Finset.univ.filter (fun i : Fin W => i.val < j.val+1) =
      insert j (Finset.univ.filter (fun i : Fin W => i.val < j.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases eq : i.val = j.val
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr (by omega)
    · rintro (rfl | hi) <;> omega
  rw [halfPrefix, ht, Finset.sum_insert (by simp), add_comm]
  rfl

/-- The transverse currents of the prefix profile pair with the specified
zero-sum row load. -/
private theorem half_transverse_pair {n : ℕ} (d v : Fin (n+1) → ℝ)
    (mass : ∑ j, d j = 0) :
    (∑ j : Fin n, (v j.castSucc - v j.succ) * halfPrefix d (j.val+1)) =
      ∑ j, v j * d j := by
  let f : Fin (n+1) → ℝ := fun j => v j * halfPrefix d (j.val+1)
  let g : Fin (n+1) → ℝ := fun j => v j * halfPrefix d j.val
  have h0 : g 0 = 0 := by simp [g, halfPrefix]
  have hlast : f (Fin.last n) = 0 := by
    have all : Finset.univ.filter (fun j : Fin (n+1) => j.val < n+1) = Finset.univ :=
      Finset.filter_true_of_mem (fun j _ => j.isLt)
    change v (Fin.last n) * (∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => j.val < n+1), d j) = 0
    rw [all, mass, mul_zero]
  have hf := Fin.sum_univ_castSucc f
  have hg := Fin.sum_univ_succ g
  rw [h0, zero_add] at hg
  rw [hlast, add_zero] at hf
  calc
    _ = (∑ j : Fin n, f j.castSucc) - ∑ j : Fin n, g j.succ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, g, Fin.val_succ, Fin.val_castSucc]
      ring
    _ = (∑ j, f j) - ∑ j, g j := by rw [← hf, ← hg]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, g, halfPrefix_step]
      ring

/-- Linear weights on the axial edges deliver the screen load minus its
uniform distribution over all axial layers. -/
private theorem half_axial_pair {n : ℕ} (v : Fin (n+1) → ℝ) :
    (∑ i : Fin n, (v i.castSucc - v i.succ) * (-(i.val+1 : ℝ))) =
      (n+1 : ℝ) * v (Fin.last n) - ∑ i, v i := by
  let f : Fin (n+1) → ℝ := fun i => v i * (i.val+1 : ℝ)
  let g : Fin (n+1) → ℝ := fun i => v i * (i.val : ℝ)
  have h0 : g 0 = 0 := by simp [g]
  have hf := Fin.sum_univ_castSucc f
  have hg := Fin.sum_univ_succ g
  rw [h0, zero_add] at hg
  calc
    _ = (∑ i : Fin n, g i.succ) - ∑ i : Fin n, f i.castSucc := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, g, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    _ = (∑ i, g i) - (∑ i, f i) + f (Fin.last n) := by linarith only [hf,hg]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      have h : (∑ i, (g i - f i)) = -(∑ i, v i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [g,f]
        ring
      rw [h]
      simp only [f, Fin.val_last]
      ring

/-- Distribute a centered screen profile over the depth of the half and
redistribute it transversely in every column. -/
@[expose] noncomputable def halfDistributedCurrent {W L : ℕ} (d : Fin W → ℝ) :
    HalfEdge W L → ℝ
  | .inl (i,j) => -(i.val+1 : ℝ) * d j / (L+1 : ℝ)
  | .inr (_,j) => halfPrefix d (j.val+1) / (L+1 : ℝ)

/-- The distributed trial current has the same free divergence as the
physical centered response, for either well ground convention. -/
theorem half_distributed_feasible {n L : ℕ} (ground : HalfVertex (n+1) L → Bool)
    (d : Fin (n+1) → ℝ) (mass : ∑ j, d j = 0) :
    halfDivergence ground (halfDistributedCurrent d) = halfCenteredLoad ground d := by
  have hPair (u : HalfFree ground → ℝ) :
      (∑ v, u v * halfDivergence ground (halfDistributedCurrent d) v) =
        ∑ v, u v * halfCenteredLoad ground d v := by
    rw [half_green_identity, halfCenteredLoad_boundary, halfBoundaryLoad_pair]
    simp only [mass, zero_div, sub_zero, mul_zero, Finset.sum_const_zero,
      Fintype.sum_sum_type, Fintype.sum_prod_type, halfDistributedCurrent]
    let v (i : Fin (L+1)) (j : Fin (n+1)) := halfExtend ground u (i,j)
    change ((∑ i : Fin L, ∑ j, (v i.castSucc j - v i.succ j) *
      (-(i.val+1 : ℝ) * d j / (L+1 : ℝ))) +
      ∑ i : Fin (L+1), ∑ j : Fin n, (v i j.castSucc - v i j.succ) *
        (halfPrefix d (j.val+1) / (L+1 : ℝ))) =
      ∑ j, v (Fin.last L) j * d j
    have ax (j : Fin (n+1)) :
        (∑ i : Fin L, (v i.castSucc j - v i.succ j) *
          (-(i.val+1 : ℝ) * d j / (L+1 : ℝ))) =
        v (Fin.last L) j * d j - ((∑ i, v i j) * d j)/(L+1 : ℝ) := by
      have eq (i : Fin L) :
          (v i.castSucc j - v i.succ j) * (-(i.val+1 : ℝ) * d j / (L+1 : ℝ)) =
            ((v i.castSucc j - v i.succ j) * (-(i.val+1 : ℝ))) * d j / (L+1 : ℝ) := by ring
      simp_rw [eq]
      rw [← Finset.sum_div, ← Finset.sum_mul, half_axial_pair (fun i => v i j)]
      have hL : (L : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have tr (i : Fin (L+1)) :
        (∑ j : Fin n, (v i j.castSucc - v i j.succ) *
          (halfPrefix d (j.val+1) / (L+1 : ℝ))) =
        (∑ j, v i j * d j) / (L+1 : ℝ) := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, half_transverse_pair d (v i) mass]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))]
    simp only [ax, tr, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (L+1))))]
    ring
  funext v
  simpa [Pi.single_apply, ite_mul] using hPair (Pi.single v 1)

/-- A prefix square is bounded by the row count times the total square
mass, by finite Cauchy–Schwarz. -/
private theorem halfPrefix_sq {W : ℕ} (d : Fin W → ℝ) (k : ℕ) :
    halfPrefix d k ^ 2 ≤ (W : ℝ) * ∑ j, (d j)^2 := by
  let s := Finset.univ.filter (fun j : Fin W => j.val < k)
  have hc : (s.card : ℝ) ≤ W := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin W)
  have hs : (∑ j ∈ s, (d j)^2) ≤ ∑ j, (d j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg (d i))
  have bound : halfPrefix d k ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (d j)^2 := by
    simpa [halfPrefix, s] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) d
  exact bound.trans
    (mul_le_mul hc hs (Finset.sum_nonneg fun i _ => sq_nonneg (d i)) (Nat.cast_nonneg W))

/-- A linear-in-width bound on the eigenvalues of the actual physical
impedance at depth twice the width. It holds for both ground conventions,
including the point ground used to fix the gauge of uniform injection. -/
theorem half_screen_spectral_upper {n : ℕ}
    (ground : HalfVertex (n+1) (2*(n+1)) → Bool)
    (j₀ : Fin (n+1)) (hg : ground (halfWell j₀) = true)
    (d : Fin (n+1) → ℝ) (mass : ∑ j, d j = 0) :
    screenForm (halfScreenImpedance ground j₀ hg) d d ≤
      5 * (n+1 : ℝ) * ∑ j, (d j)^2 := by
  let W := n+1
  let L := 2*W
  let E := ∑ j, (d j)^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  have hL : 0 < (L : ℝ) + 1 := by positivity
  let flow : HalfEdge W L → ℝ := halfDistributedCurrent d
  have feasible : halfDivergence ground flow = halfCenteredLoad ground d :=
    half_distributed_feasible ground d mass
  have ax (i : Fin L) (j : Fin W) :
      (flow (.inl (i,j)))^2 ≤ (d j)^2 := by
    have hn : (i.val+1 : ℝ) ≤ (L : ℝ)+1 := by norm_cast; omega
    have hp : 0 ≤ (i.val+1 : ℝ) := by positivity
    change (-(i.val+1 : ℝ) * d j / (L+1 : ℝ))^2 ≤ (d j)^2
    rw [show -(i.val+1 : ℝ) * d j / (L+1 : ℝ) =
      -((i.val+1 : ℝ) / (L+1 : ℝ)) * d j by ring, mul_pow, neg_sq]
    have hr₁ : (i.val+1 : ℝ) / (L+1 : ℝ) ≤ 1 := (div_le_one hL).2 hn
    have hr₀ := div_nonneg hp hL.le
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr₁)])
  have tr (i : Fin (L+1)) (j : Fin (W-1)) :
      (flow (.inr (i,j)))^2 ≤ (W : ℝ)*E / ((L : ℝ)+1)^2 := by
    change (halfPrefix d (j.val+1) / (L+1 : ℝ))^2 ≤ _
    rw [div_pow]
    exact div_le_div_of_nonneg_right (halfPrefix_sq d _) (sq_nonneg _)
  have cost : (∑ e, (flow e)^2) ≤ (L : ℝ)*E +
      ((L+1 : ℕ) : ℝ) * ((W-1 : ℕ) : ℝ) * ((W : ℝ)*E / ((L : ℝ)+1)^2) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply add_le_add
    · simpa only [E, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => ax i j)
    · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => tr i j)
  have card : ((W-1 : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.sub_le W 1
  have hWL : ((W-1 : ℕ) : ℝ) ≤ ((L : ℝ)+1)/2 := by
    have h : (L : ℝ) = 2*(W : ℝ) := by simp [L]
    linarith
  have tail : ((L+1 : ℕ) : ℝ) * ((W-1 : ℕ) : ℝ) *
      ((W : ℝ)*E / ((L : ℝ)+1)^2) ≤ (W : ℝ)*E/2 := by
    rw [Nat.cast_add, Nat.cast_one]
    calc
      _ = (((W-1 : ℕ) : ℝ) / ((L : ℝ)+1)) * ((W : ℝ)*E) := by
        have hn := hL.ne'
        field_simp
      _ ≤ (1/2 : ℝ) * ((W : ℝ)*E) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).2 (by linarith)) (by positivity)
      _ = _ := by ring
  rw [halfScreenImpedance_form]
  simp only [← pow_two]
  have minFlow := (half_grid_thomson ground j₀ hg (halfCenteredLoad ground d)).2.2 flow feasible
  change (∑ e, (halfCenteredCurrent ground j₀ hg d e)^2) ≤ _ at minFlow
  have hW : (W : ℝ) = n+1 := by simp [W]
  have hLL : (L : ℝ) = 2*(W : ℝ) := by simp [L]
  change 2 * _ ≤ 5 * (n+1 : ℝ) * E
  have baseEnergy : (L : ℝ)*E = 2*(W : ℝ)*E := by rw [hLL]
  rw [← hW]
  linarith only [minFlow, cost, tail, baseEnergy]

/-- The mean of a single transverse slice. -/
private noncomputable def halfMean {n : ℕ} (v : Fin (n+1) → ℝ) : ℝ :=
  (∑ j, v j) / (n+1 : ℝ)

/-- Removing the mean minimizes squared distance from a constant. -/
private theorem half_mean_min {n : ℕ} (v : Fin (n+1) → ℝ) (c : ℝ) :
    (∑ j, (v j - halfMean v)^2) ≤ ∑ j, (v j - c)^2 := by
  let μ := halfMean v
  have hm : (∑ j, v j) = (n+1 : ℝ)*μ := by
    dsimp [μ,halfMean]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have square (j : Fin (n+1)) :
      (v j-c)^2 = (v j-μ)^2 + 2*(μ-c)*v j + (c^2-μ^2) := by ring
  simp only [square, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, hm]
  have h : 0 ≤ (n+1 : ℝ)*(μ-c)^2 := by positivity
  nlinarith only [h]

/-- A transverse slice has a path energy with one term per adjacent pair. -/
private noncomputable def halfRowEnergy {n : ℕ} (v : Fin (n+1) → ℝ) : ℝ :=
  ∑ j : Fin n, (v j.castSucc - v j.succ)^2

/-- Path telescoping and the optimal mean give the transverse Poincare
bound used to suppress the well trace. -/
private theorem half_row_poincare {n : ℕ} (v : Fin (n+1) → ℝ) :
    (∑ j, (v j-halfMean v)^2) ≤ (n+1 : ℝ)*(n : ℝ)*halfRowEnergy v := by
  let diff : Fin n → ℝ := fun j => v j.succ - v j.castSucc
  have tel : ∀ k (hk : k < n+1), v ⟨k,hk⟩ - v 0 = halfPrefix diff k := by
    intro k
    induction k with
    | zero =>
      intro h
      have eq : (⟨0,h⟩ : Fin (n+1)) = 0 := Fin.ext rfl
      simp [eq,halfPrefix]
    | succ k ih =>
      intro h
      let j : Fin n := ⟨k,by omega⟩
      have e := halfPrefix_step diff j
      change halfPrefix diff (k+1) = halfPrefix diff k + (v ⟨k+1,h⟩- v ⟨k,by omega⟩) at e
      rw [← ih (by omega)] at e
      linarith
  have sumSq : (∑ j, (diff j)^2) = halfRowEnergy v := by
    unfold halfRowEnergy
    apply Finset.sum_congr rfl
    intro j _
    dsimp [diff]
    ring
  refine (half_mean_min v (v 0)).trans ?_
  have h (j : Fin (n+1)) : (v j - v 0)^2 ≤ (n : ℝ)*halfRowEnergy v := by
    obtain ⟨k,hk⟩ := j
    rw [tel k hk, ← sumSq]
    exact halfPrefix_sq diff k
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_assoc]
    using (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j)

/-- A mean-zero screen profile couples only to the screen potential. -/
private noncomputable def halfScreenPair {W L : ℕ} (d : Fin W → ℝ)
    (u : HalfVertex W L → ℝ) : ℝ :=
  ∑ j, u (halfScreen j) * d j

/-- Physical potential energy on the original half-grid edges. -/
private noncomputable def halfPotentialEnergy {W L : ℕ} (u : HalfVertex W L → ℝ) : ℝ :=
  ∑ e, (u (halfEnds e).1 - u (halfEnds e).2)^2

/-- For centered screen data, the impedance quadratic form is twice the
maximum of the potential dual on the grounded half. -/
private theorem half_impedance_dual {W L : ℕ} (ground : HalfVertex W L → Bool)
    (j₀ : Fin W) (hg : ground (halfWell j₀) = true) (d : Fin W → ℝ)
    (mass : ∑ j, d j = 0) :
    let sol := halfExtend ground (halfSolve ground j₀ hg (halfCenteredLoad ground d))
    let H := screenForm (halfScreenImpedance ground j₀ hg) d d / 2
    halfScreenPair d sol = H ∧ halfPotentialEnergy sol = H ∧
      ∀ u : HalfFree ground → ℝ,
        2 * halfScreenPair d (halfExtend ground u) - halfPotentialEnergy (halfExtend ground u) ≤ H := by
  dsimp only
  let s := halfSolve ground j₀ hg (halfCenteredLoad ground d)
  let flow := halfCenteredCurrent ground j₀ hg d
  let H := screenForm (halfScreenImpedance ground j₀ hg) d d / 2
  have charge : halfDivergence ground flow = halfCenteredLoad ground d :=
    (half_grid_thomson ground j₀ hg (halfCenteredLoad ground d)).1
  have pairing (u : HalfFree ground → ℝ) :
      (∑ e, halfGradient ground u e * flow e) = halfScreenPair d (halfExtend ground u) := by
    rw [← half_green_identity, charge, halfCenteredLoad_boundary, halfBoundaryLoad_pair]
    simp [halfScreenPair,mass]
  have energy : (∑ e, (flow e)^2) = H := by
    dsimp [H]
    rw [halfScreenImpedance_form]
    simp only [← pow_two]
    ring
  refine ⟨?_, energy, ?_⟩
  · change halfScreenPair d (halfExtend ground s) = H
    rw [← pairing s, ← energy]
    simp only [pow_two]
    rfl
  · intro u
    have nn : 0 ≤ ∑ e, (halfGradient ground u e - flow e)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have term (e : HalfEdge W L) :
        (halfGradient ground u e - flow e)^2 = (halfGradient ground u e)^2 -
          2 * (halfGradient ground u e * flow e) + (flow e)^2 := by ring
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      pairing, energy] at nn
    change 2 * halfScreenPair d (halfExtend ground u) - ∑ e, (halfGradient ground u e)^2 ≤ H
    linarith only [nn]

/-- Split the physical half-grid potential energy into the axial and row
parts at their original addresses. -/
private theorem half_potential_split {n L : ℕ} (u : HalfVertex (n+1) L → ℝ) :
    halfPotentialEnergy u =
      (∑ i : Fin L, ∑ j : Fin (n+1), (u (i.castSucc,j) - u (i.succ,j))^2) +
        ∑ i : Fin (L+1), halfRowEnergy (fun j => u (i,j)) := by
  simp only [halfPotentialEnergy, Fintype.sum_sum_type, Fintype.sum_prod_type, halfRowEnergy]
  rfl

/-- A ramp of the centered slices preserves the centered screen pairing
and enforces zero potential on the whole well face. -/
private noncomputable def halfWellRamp {n L : ℕ} (u : HalfVertex (n+1) L → ℝ)
    (v : HalfVertex (n+1) L) : ℝ :=
  (v.1.val : ℝ) / L * (u v - halfMean (fun j => u (v.1,j)))

/-- The ramp annihilates the well face. -/
private theorem half_well_ramp_zero {n L : ℕ} (u : HalfVertex (n+1) L → ℝ)
    (v : HalfVertex (n+1) L) (hv : v.1 = 0) : halfWellRamp u v = 0 := by
  simp [halfWellRamp,hv]

/-- The screen factor is one, and subtracting the transverse mean does
not change a centered load pairing. -/
private theorem half_well_ramp_pair {n L : ℕ} (u : HalfVertex (n+1) L → ℝ)
    (hL : 0 < L) (d : Fin (n+1) → ℝ) (mass : ∑ j, d j = 0) :
    halfScreenPair d (halfWellRamp u) = halfScreenPair d u := by
  have h : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  simp only [halfScreenPair,halfWellRamp,halfScreen,div_self h,one_mul,
    sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,mass,mul_zero,sub_zero]

/-- Centering and tapering reduce the transverse energy and increase the
total half-grid energy by at most two at depth twice the width. -/
private theorem half_well_ramp_energy {n : ℕ}
    (u : HalfVertex (n+1) (2*(n+1)) → ℝ) :
    halfPotentialEnergy (halfWellRamp u) ≤ 2*halfPotentialEnergy u := by
  let L := 2*(n+1)
  let v (i : Fin (L+1)) (j : Fin (n+1)) := u (i,j) - halfMean (fun k => u (i,k))
  let s (i : Fin (L+1)) : ℝ := (i.val : ℝ) / L
  let a (i : Fin L) := ∑ j : Fin (n+1), (u (i.castSucc,j)-u (i.succ,j))^2
  let t (i : Fin (L+1)) := halfRowEnergy (fun j => u (i,j))
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have s0 (i : Fin (L+1)) : 0 ≤ s i := div_nonneg (Nat.cast_nonneg _) hL.le
  have s1 (i : Fin (L+1)) : s i ≤ 1 := by
    apply (div_le_one hL).2
    exact_mod_cast (show i.val ≤ L by omega)
  have ss (i : Fin (L+1)) : s i ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (s0 i) (s1 i) 2
    simpa only [one_pow] using h
  have meanDiff (i : Fin L) :
      halfMean (fun j => u (i.castSucc,j) - u (i.succ,j)) =
        halfMean (fun j => u (i.castSucc,j)) - halfMean (fun j => u (i.succ,j)) := by
    simp only [halfMean, Finset.sum_sub_distrib, sub_div]
  have axcenter (i : Fin L) :
      (∑ j, (v i.castSucc j - v i.succ j)^2) ≤ a i := by
    have hc := half_mean_min (fun j => u (i.castSucc,j) - u (i.succ,j)) 0
    rw [meanDiff] at hc
    convert hc using 2
    · dsimp only [v]
      ring
    · simp
  have axnorm (i : Fin L) :
      (∑ j, (v i.castSucc j)^2) ≤ (n+1 : ℝ)*n*t i.castSucc :=
    half_row_poincare (fun j => u (i.castSucc,j))
  have axpoint (i : Fin L) (j : Fin (n+1)) :
      (halfWellRamp u (i.castSucc,j)-halfWellRamp u (i.succ,j))^2 ≤
        2*(v i.castSucc j - v i.succ j)^2 + (2/(L : ℝ)^2)*(v i.castSucc j)^2 := by
    have shift : s i.castSucc = s i.succ - 1/(L : ℝ) := by
      simp only [s,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_div]
      ring
    change (s i.castSucc * v i.castSucc j - s i.succ * v i.succ j)^2 ≤ _
    rw [shift]
    let A := s i.succ * (v i.castSucc j - v i.succ j)
    let B := v i.castSucc j / (L : ℝ)
    have eq : (s i.succ - 1/(L : ℝ))*v i.castSucc j - s i.succ*v i.succ j = A-B := by
      dsimp [A,B]
      ring
    rw [eq]
    have ha : A^2 ≤ (v i.castSucc j - v i.succ j)^2 := by
      dsimp [A]
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (ss i.succ)
    have hb : B^2 = (v i.castSucc j)^2 / (L : ℝ)^2 := div_pow _ _ _
    calc
      (A-B)^2 ≤ 2*A^2 + 2*B^2 := by nlinarith only [sq_nonneg (A+B)]
      _ ≤ _ := by
        rw [hb]
        have eq : 2*((v i.castSucc j)^2 / (L : ℝ)^2) =
            (2/(L : ℝ)^2)*(v i.castSucc j)^2 := by ring
        rw [eq]
        linarith only [ha]
  have ax (i : Fin L) :
      (∑ j : Fin (n+1), (halfWellRamp u (i.castSucc,j)-halfWellRamp u (i.succ,j))^2) ≤
        2*a i + (2/(L : ℝ)^2) * ((n+1 : ℝ)*n*t i.castSucc) := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => axpoint i j)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (axcenter i) (by norm_num))
      (mul_le_mul_of_nonneg_left (axnorm i) (by positivity)))
  have transverse (i : Fin (L+1)) :
      halfRowEnergy (fun j => halfWellRamp u (i,j)) ≤ t i := by
    unfold halfRowEnergy t
    apply Finset.sum_le_sum
    intro j _
    change (s i * v i j.castSucc - s i * v i j.succ)^2 ≤ _
    rw [← mul_sub, mul_pow]
    have h : v i j.castSucc - v i j.succ = u (i,j.castSucc)-u (i,j.succ) := by
      dsimp [v]
      ring
    rw [h]
    exact mul_le_of_le_one_left (sq_nonneg _) (ss i)
  have allRows : (∑ i : Fin L, t i.castSucc) ≤ ∑ i, t i := by
    rw [Fin.sum_univ_castSucc t]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have adv : (2/(L : ℝ)^2) * ((n+1 : ℝ)*n) ≤ 1 := by
    have hLL : (L : ℝ) = 2*(n+1 : ℝ) := by norm_num [L]
    rw [hLL]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (2*(n+1 : ℝ))^2 by positivity)).2
    nlinarith
  have rowNonneg : 0 ≤ ∑ i, t i :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have axtotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ax i)
  have trtotal := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => transverse i)
  have rowmul : (2/(L : ℝ)^2)*((n+1 : ℝ)*n) * (∑ i : Fin L, t i.castSucc) ≤ ∑ i, t i :=
    (mul_le_mul_of_nonneg_left allRows (by positivity)).trans
      (mul_le_of_le_one_left rowNonneg adv)
  rw [half_potential_split, half_potential_split]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_assoc] at axtotal
  change (∑ i : Fin L, ∑ j, _) + (∑ i, _) ≤ 2*((∑ i, a i)+(∑ i, t i))
  linarith only [axtotal,trtotal,rowmul]

/-- A full potential that vanishes on the grounded set is the extension
of its restriction to the free coordinates. -/
private theorem half_extend_restrict {W L : ℕ} (ground : HalfVertex W L → Bool)
    (u : HalfVertex W L → ℝ) (vanish : ∀ v, ground v = true → u v = 0) :
    halfExtend ground (fun v => u v.val) = u := by
  funext v
  cases h : ground v
  · simp [halfExtend,h]
  · simp [halfExtend,h,vanish v h]

/-- Scaling the physical potential scales its screen pairing linearly
and its edge energy quadratically. -/
private theorem half_dual_scale {W L : ℕ} (d : Fin W → ℝ) (u : HalfVertex W L → ℝ) (c : ℝ) :
    halfScreenPair d (c • u) = c*halfScreenPair d u ∧
      halfPotentialEnergy (c • u) = c^2 * halfPotentialEnergy u := by
  have mulSub (e : HalfEdge W L) :
      c*u (halfEnds e).1-c*u (halfEnds e).2 =
        c*(u (halfEnds e).1-u (halfEnds e).2) := by ring
  constructor
  · simp only [halfScreenPair, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  · simp only [halfPotentialEnergy, Pi.smul_apply, smul_eq_mul, mulSub, mul_pow, Finset.mul_sum]

/-- On every centered boundary mode, the equipotential impedance lies
between one half and all of the fixed-injection impedance. Both forms
are computed from the same physical half-grid edges at depth twice its width. -/
theorem half_screen_boundary_comparison (n : ℕ) (d : Fin (n+1) → ℝ) (mass : ∑ j, d j = 0) :
    let L := 2*(n+1)
    let j₀ : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
    let N : HalfVertex (n+1) L → Bool := injectionGround j₀
    let D : HalfVertex (n+1) L → Bool := equipotentialGround
    let HN := screenForm (halfScreenImpedance N j₀ (by simp [N,injectionGround])) d d
    let HD := screenForm (halfScreenImpedance D j₀ (by simp [D,equipotentialGround,halfWell])) d d
    HN/2 ≤ HD ∧ HD ≤ HN := by
  dsimp only
  let L := 2*(n+1)
  let j₀ : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
  let N : HalfVertex (n+1) L → Bool := injectionGround j₀
  let D : HalfVertex (n+1) L → Bool := equipotentialGround
  have hN : N (halfWell j₀) = true := by simp [N,injectionGround]
  have hD : D (halfWell j₀) = true := by simp [D,equipotentialGround,halfWell]
  let uN := halfExtend N (halfSolve N j₀ hN (halfCenteredLoad N d))
  let uD := halfExtend D (halfSolve D j₀ hD (halfCenteredLoad D d))
  obtain ⟨pN,eN,maxN⟩ := half_impedance_dual N j₀ hN d mass
  obtain ⟨pD,eD,maxD⟩ := half_impedance_dual D j₀ hD d mass
  change halfScreenPair d uN = _ at pN
  change halfPotentialEnergy uN = _ at eN
  change halfScreenPair d uD = _ at pD
  change halfPotentialEnergy uD = _ at eD
  have restriction : halfExtend N (fun v => uD v.val) = uD := by
    apply half_extend_restrict
    intro v hv
    have same : v = halfWell j₀ := by simpa [N,injectionGround] using hv
    subst v
    simp [uD,halfExtend,hD]
  let v := (1/2 : ℝ) • halfWellRamp uN
  have taper : halfExtend D (fun w => v w.val) = v := by
    apply half_extend_restrict
    intro w hw
    have h₀ : w.1 = 0 := by simpa [D,equipotentialGround] using hw
    simp only [v,Pi.smul_apply,smul_eq_mul,half_well_ramp_zero uN w h₀,mul_zero]
  have hdMax := maxD (fun w => v w.val)
  rw [taper] at hdMax
  have hnMax := maxN (fun w => uD w.val)
  rw [restriction,pD,eD] at hnMax
  obtain ⟨pv,ev⟩ := half_dual_scale d (halfWellRamp uN) (1/2)
  have hL : 0 < L := by omega
  rw [half_well_ramp_pair uN hL d mass,pN] at pv
  have cost := half_well_ramp_energy uN
  rw [eN] at cost
  change halfScreenPair d v = _ at pv
  change halfPotentialEnergy v = _ at ev
  rw [pv,ev] at hdMax
  exact ⟨by linarith only [hdMax,cost], by linarith only [hnMax]⟩

end QuantumScientificComputing.HighContrastEllipticQuantumCoarseSpace
