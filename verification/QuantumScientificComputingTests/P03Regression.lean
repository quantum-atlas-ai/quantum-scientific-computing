module

public import QuantumScientificComputing.ConservativeThinFilmQuantumMLMC.BridgeMoments

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputingTests.P03Regression

open Round2.ThinFilm
open Qatlib.Concepts.MomentBounds.BridgeMoments (midpoint_defect nested_moment_gap)
open Qatlib.Foundations.DiscreteSteps.OrderedDefect (iterateStep ordered_defect positive_defect)
open MeasureTheory

/-- Fix the full statement of the ordered defect identity at its import boundary. -/
theorem powerDefectContract {ι : Type} (k q : (ι → Int) → ι → Int)
    (h : ∀ (f g : ι → Int) (i : ι), k (fun j => f j - g j) i = k f i - k g i)
    (f : ι → Int) (n : Nat) :
    (fun i => advance k n f i - advance q n f i) = defects k q f n :=
  power_defect k q h f n

private def swapState (f : Bool → Int) (i : Bool) : Int := f (!i)

private def scaleState (f : Bool → Int) (i : Bool) : Int := if i then 2 * f i else f i

private def testValue (i : Bool) : Int := if i then 3 else 1

example : swapState (scaleState testValue) false ≠ scaleState (swapState testValue) false := by
  decide +kernel

example : advance swapState 2 testValue true - advance scaleState 2 testValue true = -9 := by
  have h := congrFun (powerDefectContract swapState scaleState
    (fun _ _ _ => rfl) testValue 2) true
  rw [h]
  decide +kernel

/-- A continuous-state consumer fixes the real midpoint variance identity. -/
theorem midpointContract {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    [IsProbabilityMeasure law] (survival : Ω → ℝ) (hs : Integrable survival law)
    (hs2 : Integrable (fun x => survival x ^ 2) law) (density : ℝ) (hd : 0 ≤ density) :
    density * (∫ x, survival x ^ 2 ∂law) - density * (∫ x, survival x ∂law) ^ 2 =
      density * (∫ x, (survival x - ∫ y, survival y ∂law) ^ 2 ∂law) ∧
    0 ≤ density * (∫ x, (survival x - ∫ y, survival y ∂law) ^ 2 ∂law) :=
  midpoint_defect law survival hs hs2 density hd

/-- A positive real kernel action propagates dominance through any number of steps. -/
theorem realPropagation {X : Type*} (K Q : (X → ℝ) → X → ℝ)
    (hk : ∀ f : X → ℝ, 0 ≤ f → 0 ≤ K f) (hq : ∀ f : X → ℝ, 0 ≤ f → 0 ≤ Q f)
    (hgap : ∀ f : X → ℝ, 0 ≤ f → Q f ≤ K f)
    (hsub : ∀ f g : X → ℝ, K (f - g) = K f - K g)
    (f : X → ℝ) (hf : 0 ≤ f) (n : Nat) : iterateStep Q n f ≤ iterateStep K n f := by
  have h := positive_defect K Q hk hq hgap f hf n
  rw [← ordered_defect K Q hsub f n] at h
  exact sub_nonneg.mp h

/-- Consume the nested second-moment identity at an arbitrary real law. -/
theorem nestedMoments {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    (u v : Ω → ℝ) (hu : Integrable (fun z => u z ^ 2) law)
    (hv : Integrable (fun z => v z ^ 2) law)
    (huv : Integrable (fun z => u z * v z) law)
    (hmixed : (∫ z, u z * v z ∂law) = ∫ z, v z ^ 2 ∂law) :
    (∫ z, (u z - v z) ^ 2 ∂law) = (∫ z, u z ^ 2 ∂law) - ∫ z, v z ^ 2 ∂law :=
  nested_moment_gap law u v hu hv huv hmixed

end QuantumScientificComputingTests.P03Regression
