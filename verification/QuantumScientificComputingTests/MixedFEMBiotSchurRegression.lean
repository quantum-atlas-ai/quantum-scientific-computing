module

public import Init.Grind
public import QuantumScientificComputing.MixedFEMQuantumInfSup.BiotSchur

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open QuantumScientificComputing.MixedFEMQuantumInfSup

example (a t σ y : Int) :
    (a * a * t * y * y) * (σ + t) - a * a * t * t * y * y = a * a * t * σ * y * y :=
  modalStorageCleared a t σ y

example (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) :=
  hangingMidpointEnergy a b

example (σ₀ σ t q y scaled : Int)
    (hm : σ₀ ≤ σ) (hz : 0 ≤ scaled) (hvalue : (σ + t) * scaled = q * y * y) :
    (σ₀ + t) * scaled ≤ q * y * y :=
  scaledModeBound σ₀ σ t q y scaled hm hz hvalue

example (a t σ₀ q p z : Int) (hsum : (σ₀ + t) * z ≤ q * p) :
    a * a * t * σ₀ * q * p ≤
      (a * a * t * q * p - a * a * t * t * z) * (σ₀ + t) :=
  scaledStorageLowerBound a t σ₀ q p z hsum

-- Compose two reciprocal modes and consume the resulting bound in the storage inequality.
example (a t σ₀ σ₁ σ₂ q y₁ y₂ z₁ z₂ p : Int)
    (h₁ : σ₀ ≤ σ₁) (h₂ : σ₀ ≤ σ₂) (hq : 0 ≤ q)
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (hm₁ : (σ₁ + t) * z₁ = q * y₁ * y₁)
    (hm₂ : (σ₂ + t) * z₂ = q * y₂ * y₂)
    (hp : y₁ * y₁ + y₂ * y₂ ≤ p) :
    a * a * t * σ₀ * q * p ≤
      (a * a * t * q * p - a * a * t * t * (z₁ + z₂)) * (σ₀ + t) := by
  have hb₁ := scaledModeBound σ₀ σ₁ t q y₁ z₁ h₁ hz₁ hm₁
  have hb₂ := scaledModeBound σ₀ σ₂ t q y₂ z₂ h₂ hz₂ hm₂
  have hscaled := Int.mul_le_mul_of_nonneg_left hp hq
  have hsum : (σ₀ + t) * (z₁ + z₂) ≤ q * p := by
    grind
  exact scaledStorageLowerBound a t σ₀ q p (z₁ + z₂) hsum

example : ((-3 : Int) + 2) * (-3 + 2) ≤ 2 * ((-3) * (-3) + 2 * 2) :=
  hangingMidpointEnergy (-3) 2

#print axioms modalStorageCleared
#print axioms hangingMidpointEnergy
#print axioms scaledModeBound
#print axioms scaledStorageLowerBound
