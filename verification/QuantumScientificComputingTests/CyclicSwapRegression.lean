module

public import QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement.CyclicSwap

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators

open QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement

example {ι : Type} [Fintype ι] (B : (ι → ℝ) → ι → ℝ) (coupling : ℝ)
    (P P' u u' : ι → ℝ)
    (hu : ∀ i, u i = P i * (1 - coupling * B u i))
    (hu' : ∀ i, u' i = P' i * (1 - coupling * B u' i))
    (hsym : (∑ i, B u' i * u i) = ∑ i, B u i * u' i) :
    (∑ i, u' i) - (∑ i, u i) =
      ∑ i, (P' i - P i) * (1 - coupling * B u i) * (1 - coupling * B u' i) :=
  totalSlide_exchange B coupling P P' u u' hu hu' hsym

example : totalSlide (fun _ : Fin 0 => (0 : ℝ)) = 0 := by
  simp [totalSlide]

#print axioms QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement.totalSlide
#print axioms QuantumScientificComputing.CyclicElastoplasticDissipationRearrangement.totalSlide_exchange

end
