module

import QuantumScientificComputing.WetDryQuantumInverseScale.Round3

set_option autoImplicit false
set_option warningAsError true

open Std Lean.Grind

namespace QuantumScientificComputingTests.WetDryQuantumInverseScaleRound3Regression

open QuantumScientificComputing.WetDryQuantumInverseScale.Round3

universe u v
variable {R : Type u} [CommRing R] [LE R] [LT R]
  [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Single-bridge energy and the updated weak solution give the nonempty-bridge interval. -/
private theorem bridgeWindow {V : Type v} [Sub V] (single updated : V → V → R)
    (b : V → R) (x y : V) (limit ε : R)
    (hLeft : ∀ p q r, single (p - q) r = single p r - single q r)
    (hRight : ∀ p q r, single p (q - r) = single p q - single p r)
    (hSymm : ∀ p q, single p q = single q p) (hPos : ∀ p, 0 ≤ single p p)
    (hOrder : ∀ p, single p p ≤ updated p p)
    (hx : ∀ p, single x p = b p) (hy : ∀ p, updated y p = b p)
    (hLimit : limit ≤ b y) (hε : b x - limit ≤ ε) :
    0 ≤ b y - limit ∧ b y - limit ≤ ε :=
  response_window_of_positive_update single updated b x y limit ε
    hLeft hRight hSymm hPos hOrder hx hy hLimit hε

/-- The two distinct mode profiles control a weighted two-sided response loss. -/
private theorem twoSidedLoss {Mode : Type v} (modes : List Mode) (τ : R)
    (ht : 0 ≤ τ) (eigenvalue l a w : Mode → R)
    (hn : ∀ i, i ∈ modes → 0 ≤ eigenvalue i)
    (hw : ∀ i, i ∈ modes → w i * (1 + τ * eigenvalue i) = τ * eigenvalue i) :
    (sum (fun i => (w i * l i) * a i) modes)^2 ≤
      sum (fun i => (l i)^2) modes * sum (fun i => (a i)^2) modes :=
  resolvent_loss_sq modes τ ht eigenvalue w l a hn hw

/-- Representative Fourier weights give lower and upper energy bounds on every test vector. -/
private theorem fourierEnergyWindow {Mode : Type v} (modes : List Mode)
    (lo weights hi evaluate : Mode → R)
    (hLo : ∀ k, k ∈ modes → lo k ≤ weights k)
    (hHi : ∀ k, k ∈ modes → weights k ≤ hi k) :
    sum (fun k => lo k * (evaluate k)^2) modes ≤ sum (fun k => weights k * (evaluate k)^2) modes ∧
      sum (fun k => weights k * (evaluate k)^2) modes ≤
        sum (fun k => hi k * (evaluate k)^2) modes :=
  grouped_quadratic_order modes lo weights hi evaluate hLo hHi

#print axioms bridgeWindow
#print axioms twoSidedLoss
#print axioms fourierEnergyWindow

end QuantumScientificComputingTests.WetDryQuantumInverseScaleRound3Regression
