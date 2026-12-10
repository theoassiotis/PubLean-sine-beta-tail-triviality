module

public import CollisionNoncollision.ClosedLocalityLevels

                                                                       

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Function
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

                                                                           
                                                                               
                                             
theorem energyBilinear_eq_zero_of_closed_constant_on_tsupport {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : ClosedDomain μ f) (hg : ClosedDomain μ g)
    {c : ℝ} (hconst : EqOn f (fun _ => c) (tsupport g)) :
    energyBilinear μ f g = 0 := by
  have hfLp := hf.choose_spec.1
  have hgLp := hg.choose_spec.1
  obtain ⟨v, hv, _⟩ := (hasClosedEnergy_iff_closedMarkedGradientGraph hfLp).mp hf.choose_spec
  obtain ⟨w, hw, _⟩ := (hasClosedEnergy_iff_closedMarkedGradientGraph hgLp).mp hg.choose_spec
  have hfv := ae_closedMarkedGradient_eq_zero_on_level hcl hfLp hv c
  have hgw := ae_closedMarkedGradient_eq_zero_on_zero hcl hgLp hw
  have hprod : (fun z : Configuration × ℝ => v z * w z) =ᵐ[markedCountingMeasure μ] 0 := by
    filter_upwards [hfv, hgw] with z hfz hgz
    by_cases hz : z.1 ∈ tsupport g
    · rw [hfz (hconst hz), zero_mul]
      rfl
    · have hzero : g z.1 = 0 := notMem_support.mp (fun h => hz (subset_tsupport g h))
      rw [hgz hzero, mul_zero]
      rfl
  rw [energyBilinear_eq_markedGradient_inner hcl hfLp hgLp hv hw]
  have hinner : inner ℝ v w = 0 := by
    rw [L2.inner_def]
    have hz : (fun z : Configuration × ℝ => inner ℝ (v z) (w z)) =ᵐ[markedCountingMeasure μ] 0 := by
      filter_upwards [hprod] with z hz
      simpa [inner, mul_comm] using hz
    rw [integral_congr_ae hz]
    simp only [Pi.zero_apply, integral_zero]
  rw [hinner, zero_div]

/-- Standard strong-locality formulation: the first closed-domain function
is constant on an open neighborhood of the support of the second. -/
theorem energyBilinear_eq_zero_of_closed_constant_on_open {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : ClosedDomain μ f) (hg : ClosedDomain μ g)
    {U : Set Configuration} (_hU : IsOpen U) (hSupp : tsupport g ⊆ U)
    {c : ℝ} (hconst : EqOn f (fun _ => c) U) : energyBilinear μ f g = 0 :=
  energyBilinear_eq_zero_of_closed_constant_on_tsupport hcl hf hg
    (fun _ hθ => hconst (hSupp hθ))

/-- In particular, disjoint topological supports give zero closed pairing. -/
theorem energyBilinear_eq_zero_of_closed_disjoint_tsupport {μ : Law} (hcl : Closable μ)
    {f g : Configuration → ℝ} (hf : ClosedDomain μ f) (hg : ClosedDomain μ g)
    (hdisj : Disjoint (tsupport f) (tsupport g)) : energyBilinear μ f g = 0 := by
  apply energyBilinear_eq_zero_of_closed_constant_on_tsupport hcl hf hg (c := 0)
  intro θ hθ
  exact notMem_support.mp (fun h => (Set.disjoint_left.mp hdisj) (subset_tsupport f h) hθ)

end
end CollisionNoncollision
