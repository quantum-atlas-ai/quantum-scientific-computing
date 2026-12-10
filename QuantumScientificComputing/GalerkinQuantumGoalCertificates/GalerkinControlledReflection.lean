module

public import QuantumScientificComputing.GalerkinQuantumGoalCertificates.GalerkinNativeReflection
public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.TokenPreservingGrover

/-!
# Controlled reflection with clean work wires


The control occupies the last data wire. The phase on that wire
corrects the sign of the larger zero reflection on the inactive lane.
-/

public section

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Matrix
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Foundations.PureStateMath hiding Ket
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

namespace QuantumScientificComputing.GalerkinQuantumGoalCertificates

local notation "qket" => Qatlib.Foundations.PureStateMath.Ket

/-- The active lane reflects about its zero data string. The inactive
lane has phase one on every string, including the zero string. -/
@[expose] def galControlledSeedSign (n : ℕ) (x : Reg (n+1)) : ℂ :=
  if x (Fin.last n) then
    if Function.update x (Fin.last n) false = (fun _ => false) then 1 else -1
  else 1

/-- Produce a controlled reflection with three extra one-wire gates.
The body uses the actual native seed reflection on the enlarged data
register, so it does not require a controlled version of each body gate. -/
@[expose] def galNativeControlledZero (n : ℕ) :
    List (GalReflectionOpcode ((n+1)+((n+1)-1))) :=
  let c := reflectionDataWire (n+1) (Fin.last n)
  GalReflectionOpcode.flip c :: (galNativeZeroReflection (n+1) ++
    [GalReflectionOpcode.phasePi c, GalReflectionOpcode.flip c])

private theorem gal_wire_flip (m : ℕ) (w : Fin m) (x : Reg m) :
    ApplyGate (wireGate m w PauliX) (qket x) = qket (Function.update x w (!(x w))) := by
  rw [applyGate_wireGate_ket]
  cases hx : x w <;> simp [PauliX,permMatrix]

private theorem gal_wire_phase (m : ℕ) (w : Fin m) (x : Reg m) :
    ApplyGate (wireGate m w (Rz Real.pi)) (qket x) = (if x w then (-1 : ℂ) else 1) • qket x := by
  have z : Rz Real.pi = PauliZ := by
    ext a b
    simp only [Rz,PauliZ,Matrix.diagonal_apply,Complex.exp_pi_mul_I]
  rw [z, applyGate_wireGate_ket]
  have hup := Function.update_eq_self w x
  cases hx : x w <;>
    simp only [PauliZ, Matrix.diagonal_apply, ite_true, ite_false, Bool.false_eq_true,
      Bool.true_eq_false, zero_smul, add_zero, zero_add] <;> rw [hx] at hup <;> rw [hup]

private theorem gal_flip_data_embedding (m : ℕ) (c : Fin m) (x : Reg m) :
    ApplyGate (wireGate (m+(m-1)) (reflectionDataWire m c) PauliX) (reflectionEmbed m (qket x)) =
      reflectionEmbed m (qket (Function.update x c (!(x c)))) := by
  rw [reflectionEmbed_ket, gal_wire_flip, reflectionEmbed_ket]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · change Function.update ((reflectionSplit m).symm (x,fun _ => false))
      (reflectionDataWire m c) (!((reflectionSplit m).symm (x,fun _ => false)
        (reflectionDataWire m c))) (reflectionDataWire m i) = _
    by_cases eq : i = c
    · subst i
      simp
    · have neq : reflectionDataWire m i ≠ reflectionDataWire m c := fun h =>
        eq (Fin.ext (congrArg (fun j : Fin (m+(m-1)) => j.val) h))
      simp [Function.update_of_ne, eq, neq]
  · have neq : reflectionWorkWire m i ≠ reflectionDataWire m c := by
      intro h
      have eq := congrArg Fin.val h
      simp only [reflectionWorkWire, reflectionDataWire, Fin.val_natAdd, Fin.val_castAdd] at eq
      omega
    simp [Function.update_of_ne, neq, reflectionJoin_work]

private theorem gal_phase_data_embedding (m : ℕ) (c : Fin m) (x : Reg m) :
    ApplyGate (wireGate (m+(m-1)) (reflectionDataWire m c) (Rz Real.pi)) (reflectionEmbed m (qket x)) =
      (if x c then (-1 : ℂ) else 1) • reflectionEmbed m (qket x) := by
  rw [reflectionEmbed_ket, gal_wire_phase, reflectionJoin_data]

private theorem gal_zero_seed_basis {m : ℕ} (x : Reg m) :
    ApplyGate (ReflectionAbout (outerProduct (qket (fun _ : Fin m => false)))) (qket x) =
      (if x = (fun _ => false) then (1 : ℂ) else -1) • qket x := by
  rw [applyGate_reflectionAbout]
  change (2 : ℂ) • ((outerProduct (qket (fun _ : Fin m => false))) *ᵥ qket x) - qket x = _
  rw [outerProduct_mulVec, inner_ket_ket]
  by_cases h : x = (fun _ => false)
  · subst x
    simp
    module
  · rw [ite_eq_right (Ne.symm h), zero_smul, smul_zero, zero_sub, ite_eq_right h]
    simp

private theorem gal_gate_smul {X : Type} [Fintype X] (U : Matrix X X ℂ) (a : ℂ) (ψ : QState X) :
    ApplyGate U (a • ψ) = a • ApplyGate U ψ := by
  simp only [ApplyGate, Matrix.mulVec_smul]

/-- The concrete controlled word gives the correct relative phase on
every clean basis input and returns every auxiliary bit to zero. -/
theorem gal_native_controlled_zero_basis (n : ℕ) (x : Reg (n+1)) :
    Run (1 : Matrix (Reg ((n+1)+((n+1)-1))) (Reg ((n+1)+((n+1)-1))) ℂ)
      (reflectionCompile ((galNativeControlledZero n).map galReflectionOpcodeMatrix))
      (reflectionEmbed (n+1) (qket x)) =
      galControlledSeedSign n x • reflectionEmbed (n+1) (qket x) := by
  let c := Fin.last n
  let w := reflectionDataWire (n+1) c
  let y := Function.update x c (!(x c))
  simp only [galNativeControlledZero, List.map_append, List.map_cons, List.map_nil,
    galReflectionOpcodeMatrix, reflectionCompile, Run, reflectionGateMatrix]
  rw [run_append]
  change Run 1 (reflectionCompile [Sum.inl (w,Rz Real.pi),Sum.inl (w,PauliX)])
    (Run 1 (reflectionCompile ((galNativeZeroReflection (n+1)).map galReflectionOpcodeMatrix))
      (ApplyGate (wireGate _ w PauliX) (reflectionEmbed (n+1) (qket x)))) = _
  rw [gal_flip_data_embedding]
  change Run 1 _ (Run 1 _ (reflectionEmbed (n+1) (qket y))) = _
  rw [(gal_native_zero_reflection_resources (n+1) (qket y)).2.2,
    gal_zero_seed_basis, reflectionEmbed_smul, run_reflectionCompile_smul]
  change _ • ApplyGate (wireGate _ w PauliX)
    (ApplyGate (wireGate _ w (Rz Real.pi)) (reflectionEmbed (n+1) (qket y))) = _
  rw [gal_phase_data_embedding, gal_gate_smul, gal_flip_data_embedding, smul_smul]
  have back : Function.update y c (!(y c)) = x := by simp [y]
  rw [back]
  have hy : y c = !(x c) := by simp [y]
  rw [hy]
  cases hx : x c
  · have nonzero : y ≠ (fun _ => false) := by
      intro eq
      have atControl := congrFun eq c
      simp [hy,hx] at atControl
    simp [hx,nonzero,galControlledSeedSign,c] at *
  · have changeY : y = Function.update x c false := by simp [y,hx]
    simp [hx,galControlledSeedSign,changeY,c]

/-- The local controlled reflection has zero queries and charges three
one-wire gates in addition to the larger zero-reflection word. -/
theorem gal_native_controlled_zero_resources (n : ℕ) :
    let word := galNativeControlledZero n
    let C := reflectionCompile (word.map galReflectionOpcodeMatrix)
    IsUnitaryCircuit C ∧ QueryCount C = 0 ∧ GateCount C = localReflectionCost (n+1)+3 := by
  dsimp only
  obtain ⟨legal,len,_⟩ := gal_native_zero_reflection_resources (n+1) (qket (fun _ => false))
  have allLegal : reflectionLegal ((galNativeControlledZero n).map galReflectionOpcodeMatrix) := by
    intro g mem
    simp only [galNativeControlledZero, List.map_append, List.map_cons, List.map_nil,
      galReflectionOpcodeMatrix, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | body | rfl | rfl
    · exact pauliX_unitary
    · exact legal g body
    · exact rz_unitary _
    · exact pauliX_unitary
  obtain ⟨u,q,g⟩ := local_reflection_gate_support_unitarity_counts _ _ allLegal
  refine ⟨u,q,g.trans ?_⟩
  simp only [List.length_map, galNativeControlledZero, List.length_append, List.length_cons,
    List.length_nil,len]

/-- The compiled reflection acts coherently on the entire clean
subspace, with the inactive lane's relative phase preserved. -/
theorem gal_native_controlled_zero_coherent (n : ℕ) (ψ : QState (Reg (n+1))) :
    Run (1 : Matrix (Reg ((n+1)+((n+1)-1))) (Reg ((n+1)+((n+1)-1))) ℂ)
      (reflectionCompile ((galNativeControlledZero n).map galReflectionOpcodeMatrix))
      (reflectionEmbed (n+1) ψ) =
        reflectionEmbed (n+1) (fun x => galControlledSeedSign n x * ψ x) := by
  conv_lhs => rw [state_ket_expansion ψ, reflectionEmbed_sum]
  simp only [run_reflectionCompile_sum, reflectionEmbed_smul, run_reflectionCompile_smul]
  conv_rhs => rw [reflectionEmbed_expansion]
  apply Finset.sum_congr rfl
  intro x _
  rw [gal_native_controlled_zero_basis, smul_smul, mul_comm (ψ x), reflectionEmbed_ket]

/-- Split the last physical wire from the other data wires. -/
@[expose] def galControlLayout (n : ℕ) : Reg (n+1) ≃ Bool × Reg n :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).symm

/-- The phase matrix is the controlled seed operator used by the
Grover word, relabeled to the native register. -/
theorem gal_controlled_seed_matrix (n : ℕ) :
    diagonal (galControlledSeedSign n) = Matrix.reindex (galControlLayout n).symm (galControlLayout n).symm
      (controlOracle (TokenPreservingGrover.seedReflection (fun _ : Fin n => false))) := by
  ext x y
  obtain ⟨⟨b,u⟩,rfl⟩ := (galControlLayout n).symm.surjective x
  obtain ⟨⟨c,v⟩,rfl⟩ := (galControlLayout n).symm.surjective y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Matrix.diagonal_apply, (galControlLayout n).symm.injective.eq_iff, Prod.mk.injEq]
  have zeroSnoc : Fin.snoc (fun _ : Fin n => false) false = fun _ : Fin (n+1) => false := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  cases b <;> cases c <;> by_cases eq : u = v <;>
    by_cases uz : u = (fun _ : Fin n => false) <;>
    by_cases vz : v = (fun _ : Fin n => false) <;>
    simp_all [galControlLayout, Fin.snocEquiv, galControlledSeedSign, Fin.update_snoc_last,
      controlOracle, select, TokenPreservingGrover.seedReflection_formula,
      outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> norm_num
  rw [← zeroSnoc]
  exact fun same => vz (Fin.snoc_inj.mp same).1

end QuantumScientificComputing.GalerkinQuantumGoalCertificates
