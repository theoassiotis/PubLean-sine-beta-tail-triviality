module

public import CollisionNoncollision.EquilibriumPotential
public import CollisionNoncollision.MarkovResolvent

/-! Equilibrium mass for the original conservative probability-law form. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem openCapacity_eq_capacity_of_isOpen (μ : Law) {O : Set Configuration}
    (hO : IsOpen O) : openCapacity μ O = capacity μ O := by
  refine le_antisymm ?_ (iInf_le_of_le O (iInf_le_of_le ⟨hO, Subset.rfl⟩ le_rfl))
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun f => le_iInf fun hf => ?_
  have hmeasure := Measure.restrict_mono (μ := (μ : Measure Configuration)) hU.2 le_rfl
  exact iInf_le_of_le f (iInf_le_of_le ⟨hf.1, ae_mono hmeasure hf.2⟩ le_rfl)

/-- An analytic equilibrium potential's mass gives its exact 1-capacity
cost. This uses the orthogonal test `1 - u` and the zero energy of one. -/
theorem openCapacity_eq_integral_equilibriumPotential {μ : Law} (hcl : Closable μ)
    {O : Set Configuration} {u : Configuration → ℝ} (hu : ClosedDomain μ u)
    (hOne : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), u θ = 1)
    (hCost : formNormSq μ u = openCapacity μ O)
    (hOrth : ∀ v : Configuration → ℝ, ClosedDomain μ v →
      (∀ᵐ θ ∂((μ : Measure Configuration).restrict O), v θ = 0) →
      energyBilinear μ u v + (∫ θ, u θ * v θ ∂(μ : Measure Configuration)) = 0) :
    openCapacity μ O = ENNReal.ofReal (∫ θ, u θ ∂(μ : Measure Configuration)) := by
  let c : Configuration → ℝ := fun _ => 1
  have hc : MemLp c 2 (μ : Measure Configuration) := memLp_const _
  let v := c - u
  have hVLp := hc.sub hu.choose_spec.1
  obtain ⟨w, hw, _⟩ :=
    (hasClosedEnergy_iff_closedEnergyHilbertGraph hu.choose_spec.1).mp hu.choose_spec
  have hCGraph : (hc.toLp c, 0) ∈ closedEnergyHilbertGraph μ :=
    constantL2_mem_closedEnergyHilbertGraph μ 1
  have hVGraph : (hVLp.toLp v, -w) ∈ closedEnergyHilbertGraph μ := by
    have he : hVLp.toLp v = hc.toLp c - hu.choose_spec.1.toLp u :=
      hc.toLp_sub hu.choose_spec.1
    rw [he, ← zero_sub w]
    exact (closedEnergyHilbertGraph μ).sub_mem hCGraph hw
  have hV : ClosedDomain μ v :=
    (closedDomain_const μ 1).sub hu
  have hv0 : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), v θ = 0 :=
    hOne.mono fun θ hθ => by simp [v, c, hθ]
  have hO := hOrth v hV hv0
  have hEnergy := energyBilinear_eq_energyHilbert_inner hcl hu.choose_spec.1 hVLp hw hVGraph
  have hInt := inner_toLp_eq_integral_mul hu.choose_spec.1 hVLp
  have hMass := inner_toLp_eq_integral_mul hu.choose_spec.1 hc
  rw [hEnergy, ← hInt, hc.toLp_sub hu.choose_spec.1, inner_neg_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hO
  have hCostGraph : formNormSq μ u =
      ENNReal.ofReal (‖w‖ ^ 2 + ‖hu.choose_spec.1.toLp u‖ ^ 2) := by
    have hMassSq : l2DistanceSq μ u 0 = ENNReal.ofReal (‖hu.choose_spec.1.toLp u‖ ^ 2) := by
      simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
      rw [← Lp.edist_toLp_zero u hu.choose_spec.1, edist_dist, dist_zero_right,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [formNormSq, closedEnergy_eq_energyHilbert_norm hcl hu.choose_spec.1 hw, hMassSq,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [← hCost, hCostGraph]
  congr 1
  rw [show (∫ θ, u θ ∂(μ : Measure Configuration)) = inner ℝ (hu.choose_spec.1.toLp u) (hc.toLp c) by
    simpa only [c, mul_one] using hMass.symm]
  linarith

end

end CollisionNoncollision

end
