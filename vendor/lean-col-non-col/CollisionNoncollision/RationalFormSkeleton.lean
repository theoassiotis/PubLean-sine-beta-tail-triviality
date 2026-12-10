module

public import CollisionNoncollision.RationalFormTransition
public import CollisionNoncollision.RationalMarkovKernel

                                                                            
                                                                         

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

theorem exists_rational_form_skeleton {μ : Law} (hcl : Closable μ) :
    ∃ (N : Set Configuration) (K : ℚ≥0 → Kernel Configuration Configuration)
      (L : Kernel Configuration (ℚ≥0 → Configuration)),
      MeasurableSet N ∧ capacity μ N = 0 ∧ (∀ q, IsMarkovKernel (K q)) ∧
      K 0 = Kernel.id ∧ (∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) ∧ IsMarkovKernel L ∧
      (∀ θ I : _, (L θ).map (Finset.restrict I) = rationalFiniteMarginal K I θ) ∧
      (∀ θ, ∀ᵐ ω ∂L θ, ω 0 = θ) ∧
      (∀ θ ∉ N, ∀ q : ℚ≥0, (L θ).map (fun ω => ω q) =
        properFormTransitionKernel hcl (rationalNNReal q) θ ∧ K q θ N = 0) := by
  obtain ⟨N, K, hN, hCap, hM, h0, hCK, hGood⟩ := exists_rational_formTransitionSemigroup hcl
  let : ∀ q, IsMarkovKernel (K q) := hM
  let L := rationalMarkovKernel K hCK
  refine ⟨N, K, L, hN, hCap, hM, h0, hCK, inferInstanceAs (IsMarkovKernel (rationalMarkovKernel K hCK)),
    ?_, ?_, ?_⟩
  · intro θ I
    exact rationalMarkovKernel_finite_law K hCK θ I
  · exact rationalMarkovKernel_starts K hCK h0
  · intro θ hθ q
    exact ⟨(rationalMarkovKernel_coordinate_law K hCK θ q).trans (hGood θ hθ q).1, (hGood θ hθ q).2⟩

end

end CollisionNoncollision

end
