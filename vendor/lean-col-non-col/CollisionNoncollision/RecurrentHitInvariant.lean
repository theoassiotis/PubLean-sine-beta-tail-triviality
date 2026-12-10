module

public import CollisionNoncollision.RecurrentHitCoordinates
public import CollisionNoncollision.InvariantTransition
public import CollisionNoncollision.PathRestart

/-! The actual hitting probability is an invariant zero-energy observable. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

/-- A fixed observable has zero energy in its actual L² equivalence class. -/
theorem closedDomain_and_closedEnergy_eq_zero_of_ae_time_fixed_transition {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hFixed : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
      transition X.laws t.toNNReal f θ = f θ) :
    ClosedDomain μ f ∧ closedEnergy μ f = 0 := by
  let u (θ : Configuration) :=
    ∫ t in Ici (0 : ℝ), Real.exp (-(1 : ℝ) * t) * transition X.laws t.toNNReal f θ
  obtain ⟨hu, hU⟩ := X.realizesForm 1 zero_lt_one f hf hfLp
  change ClosedDomain μ u at hu
  have he : u =ᵐ[(μ : Measure Configuration)] f := by
    filter_upwards [hFixed] with θ hθ
    have hEq : (fun t : ℝ => Real.exp (-(1 : ℝ) * t) * transition X.laws t.toNNReal f θ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioi 0)] (fun t => Real.exp (-t) * f θ) := by
      filter_upwards [hθ] with t ht
      rw [ht, neg_mul, one_mul]
    exact (integral_Ici_eq_integral_Ioi.trans
      ((integral_congr_ae hEq).trans (by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul])))
  have hUU := hU u hu
  change energyBilinear μ u u + 1 * (∫ θ, u θ * u θ ∂(μ : Measure Configuration)) =
    ∫ θ, f θ * u θ ∂(μ : Measure Configuration) at hUU
  have hProduct : (fun θ => u θ * u θ) =ᵐ[(μ : Measure Configuration)] fun θ => f θ * u θ :=
    he.mono fun θ hθ => congrArg (· * u θ) hθ
  rw [← integral_congr_ae hProduct, one_mul,
    energyBilinear_self_eq_closedEnergy_toReal hcl hu] at hUU
  have h0 : (closedEnergy μ u).toReal = 0 := by linarith
  have hUtop : closedEnergy μ u ≠ ⊤ := by
    rw [closedEnergy_eq_of_hasClosedEnergy hcl hu.choose_spec]
    exact hu.choose_spec.2.1.ne
  have hUz : closedEnergy μ u = 0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hUtop
  have hEu : HasClosedEnergy μ u 0 := by
    rw [← hUz, closedEnergy_eq_of_hasClosedEnergy hcl hu.choose_spec]
    exact hu.choose_spec
  obtain ⟨w, hw, hW⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hEu.1).mp hEu
  have hSame : hEu.1.toLp u = hfLp.toLp f := by
    apply Lp.ext
    exact hEu.1.coeFn_toLp.trans (he.trans hfLp.coeFn_toLp.symm)
  rw [hSame] at hw
  have hEf : HasClosedEnergy μ f 0 :=
    (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mpr ⟨w, hw, hW⟩
  exact ⟨⟨0, hEf⟩, closedEnergy_eq_of_hasClosedEnergy hcl hEf⟩

/-- Fixed-time invariance suffices: Fubini supplies the resolvent's time integral. -/
theorem closedDomain_and_closedEnergy_eq_zero_of_each_time_fixed_transition
    {μ : Law} (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ)
    {f : Configuration → ℝ} (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hfixed : ∀ t : Time, 0 < t → transition X.laws t f =ᵐ[(μ : Measure Configuration)] f) :
    ClosedDomain μ f ∧ closedEnergy μ f = 0 :=
  closedDomain_and_closedEnergy_eq_zero_of_ae_time_fixed_transition hcl X hf hfLp
    (ae_time_transition_eq_of_fixedTime_ae X hf hfixed)

/-- Under irreducibility, the full-path hitting probability is constant almost everywhere. -/
theorem ae_const_hitProbability_of_irreducible {μ : Law} (hcl : Closable μ)
    (hIrr : Irreducible μ) (X : ProperlyAssociatedDiffusion μ)
    {A : Set Configuration} (hA : MeasurableSet (hits A)) :
    ∃ c : ℝ, ∀ᵐ θ ∂(μ : Measure Configuration), (hitProbability X A θ).toReal = c := by
  let : ProbabilityTheory.IsMarkovKernel X.laws := X.markov
  let f (θ : Configuration) := (hitProbability X A θ).toReal
  have hf : Measurable f := (X.laws.measurable_coe hA).ennreal_toReal
  have h01 (θ : Configuration) : f θ ∈ Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact prob_le_one)⟩
  have hLp : MemLp f 2 (μ : Measure Configuration) :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun θ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (h01 θ).1] using (h01 θ).2)
  obtain ⟨hd, he⟩ := closedDomain_and_closedEnergy_eq_zero_of_each_time_fixed_transition
    hcl X hf hLp (fun t ht => ae_transition_hitProbability_toReal_eq hcl X t ht hA)
  exact hIrr f hd he

end
end CollisionNoncollision

end
