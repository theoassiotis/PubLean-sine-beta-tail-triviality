module

public import CollisionNoncollision.SemigroupFormDerivative

/-! Function-representative consequences for the original closed form. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem closedDomain_and_closedEnergy_le_formSemigroup {μ : Law} (hcl : Closable μ)
    (t : ℝ≥0) {f : Configuration → ℝ}
    (hfLp : MemLp f 2 (μ : Measure Configuration)) (hf : ClosedDomain μ f) :
    ClosedDomain μ (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ) ∧
      closedEnergy μ (formSemigroup μ t (hfLp.toLp f) : Configuration → ℝ) ≤ closedEnergy μ f := by
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mp hf.choose_spec
  obtain ⟨w, hw, hn⟩ := formSemigroup_graph_norm_le μ t hv
  let u := formSemigroup μ t (hfLp.toLp f)
  have hGraph : ((Lp.memLp u).toLp (u : Configuration → ℝ), w) ∈ closedEnergyHilbertGraph μ := by
    rwa [Lp.toLp_coeFn]
  refine ⟨⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph (Lp.memLp u)).mpr
    ⟨w, hGraph, rfl⟩⟩, ?_⟩
  rw [closedEnergy_eq_energyHilbert_norm hcl (Lp.memLp u) hGraph,
    closedEnergy_eq_energyHilbert_norm hcl hfLp hv]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn 2)

                                                                               
theorem formSemigroup_weak_quotient_tendsto_energyBilinear {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ}
    (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hgLp : MemLp g 2 (μ : Measure Configuration))
    (hf : ClosedDomain μ f) (hg : ClosedDomain μ g) :
    Tendsto (fun t : ℝ =>
      ⟪hfLp.toLp f, hgLp.toLp g - formSemigroup μ t.toNNReal (hgLp.toLp g)⟫ / t)
      (𝓝[>] 0) (𝓝 (energyBilinear μ f g)) := by
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mp hf.choose_spec
  obtain ⟨w, hw, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hgLp).mp hg.choose_spec
  rw [energyBilinear_eq_energyHilbert_inner hcl hfLp hgLp hv hw]
  exact formSemigroup_weak_quotient_tendsto hcl hv hw

end

end CollisionNoncollision

end
