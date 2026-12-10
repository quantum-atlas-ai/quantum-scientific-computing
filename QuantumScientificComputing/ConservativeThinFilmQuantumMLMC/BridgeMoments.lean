module

public import Qatlib.Foundations.DiscreteSteps.OrderedDefect.OrderedIterationDefect
public import Qatlib.Concepts.MomentBounds.BridgeMoments.BridgeMomentIdentities

/-!
# Thin-film bridge defect contracts

-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Round2.ThinFilm

open Qatlib.Foundations.DiscreteSteps.OrderedDefect (iterateStep defectSum ordered_defect)

/-- The ordered action of a fixed step iterated on a test function. -/
def advance {ι : Type} (a : (ι → Int) → ι → Int) : Nat → (ι → Int) → ι → Int :=
  iterateStep a

/-- The ordered Duhamel sum with one defect insertion at each possible step. -/
def defects {ι : Type} (k q : (ι → Int) → ι → Int) (f : ι → Int) :
    Nat → ι → Int :=
  defectSum k q f

/-- An ordered telescoping identity for finite-kernel actions, without a
commutation hypothesis on the two steps. -/
theorem power_defect {ι : Type} (k q : (ι → Int) → ι → Int)
    (h : ∀ (f g : ι → Int) (i : ι), k (fun j => f j - g j) i = k f i - k g i)
    (f : ι → Int) (n : Nat) :
    (fun i => advance k n f i - advance q n f i) = defects k q f n := by
  exact ordered_defect k q (fun f' g' => funext (h f' g')) f n

end Round2.ThinFilm
