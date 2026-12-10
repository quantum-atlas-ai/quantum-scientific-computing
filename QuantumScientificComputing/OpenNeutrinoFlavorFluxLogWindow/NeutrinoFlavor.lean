module

public import Init.Data.Rat.Lemmas

/-!
Exact rational coefficients for the zero-diffusion three-beam critical window.

-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumScientificComputing.NeutrinoFlavor

@[expose] public section

/-- Coordinates for `x + i * λ * y`, with `λ² = 1/2`. -/
abbrev Pair := Rat × Rat

/-- Add two complex values in the rational coordinates. -/
def plus (x y : Pair) : Pair := (x.1 + y.1, x.2 + y.2)

/-- Multiply in the rational coordinates using `(i * λ)² = -1/2`. -/
def times (x y : Pair) : Pair :=
  (x.1 * y.1 - x.2 * y.2 / 2, x.1 * y.2 + x.2 * y.1)

/-- Embed a real rational value. -/
def real (x : Rat) : Pair := (x, 0)

/-- Compute the squared modulus in the rational coordinates. -/
def sqNorm (x : Pair) : Rat := x.1 * x.1 + x.2 * x.2 / 2

/-- Beam zero of the explicit cubic response vector. -/
def responseBeamZero : Pair := (-3/4, 0)

/-- The flux expansion uses one plus twice the real part of the cubic response. -/
def fluxCoefficient : Rat := 1 + 2 * responseBeamZero.1

/-- The explicit vector satisfies all three rows of the cubic response
equation after scaling by the growth rate, and gives flux coefficient `-1/2`. -/
theorem critical_cubic_coefficient :
    let r0 : Pair := (1, 0)
    let r1 : Pair := (-1/3, 2/3)
    let r2 : Pair := (-2/3, -2/3)
    let s0 := responseBeamZero
    let s1 : Pair := (1/4, -1/6)
    let s2 : Pair := (1/2, 1/6)
    plus (plus (times (3/2, 1) s0) (times (0, 2) s1)) (times (0, 1/2) s2) =
      times (0, 2) (plus (times (real (2 * sqNorm r1 + sqNorm r2 / 2)) r0)
        (times (real (sqNorm r0)) (plus (times (2, 0) r1) (times (1/2, 0) r2)))) ∧
    plus (plus (times (0, -2) s0) (times (3/2, -2) s1)) (times (0, -3/2) s2) =
      times (0, 2) (plus (times (real (-2 * sqNorm r0 + 3 * sqNorm r2 / 2)) r1)
        (times (real (-sqNorm r1)) (plus (times (2, 0) r0) (times (3/2, 0) r2)))) ∧
    plus (plus (times (0, -1/2) s0) (times (0, -3/2) s1)) (times (3/2, -1/2) s2) =
      times (0, 2) (plus (times (real (-sqNorm r0 / 2 + 3 * sqNorm r1 / 2)) r2)
        (times (real (-sqNorm r2)) (plus (times (1/2, 0) r0) (times (3/2, 0) r1)))) ∧
    fluxCoefficient = -1/2 := by
  decide +kernel

/-- The fourth-moment difference of the seeds is `1/4`. The three weights
are the squared moduli of the projected seed contributions. -/
def quarticGap : Rat :=
  fluxCoefficient * (1/4) * ((81/64) * (81/64) + (27/64) * (27/64) + (54/64) * (54/64))

/-- The quartic output difference for the fixed projected weights is exact. -/
theorem critical_quartic_gap : quarticGap = -5103/16384 := by
  decide +kernel

end
end QuantumScientificComputing.NeutrinoFlavor
