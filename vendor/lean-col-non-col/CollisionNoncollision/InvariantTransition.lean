module

public import CollisionNoncollision.CoreEnergyHilbert
public import CollisionNoncollision.Diffusion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The zero-energy criterion for fixed observables of an associated diffusion. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

theorem energyBilinear_self_eq_closedEnergy_toReal {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    energyBilinear μ f f = (closedEnergy μ f).toReal := by
  obtain ⟨v, hv, _⟩ :=
    (hasClosedEnergy_iff_closedEnergyHilbertGraph hf.choose_spec.1).mp hf.choose_spec
  rw [energyBilinear_eq_energyHilbert_inner hcl hf.choose_spec.1 hf.choose_spec.1 hv hv,
    closedEnergy_eq_energyHilbert_norm hcl hf.choose_spec.1 hv, ENNReal.toReal_ofReal (sq_nonneg _)]
  exact real_inner_self_eq_norm_sq v

/-- A fixed observable has zero energy in its actual L² equivalence class. -/
theorem closedDomain_and_closedEnergy_eq_zero_of_fixed_transition {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hFixed : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ t : Time, 0 < t → transition X.laws t f θ = f θ) :
    ClosedDomain μ f ∧ closedEnergy μ f = 0 := by
  let u (θ : Configuration) :=
    ∫ t in Ici (0 : ℝ), Real.exp (-(1 : ℝ) * t) * transition X.laws t.toNNReal f θ
  obtain ⟨hu, hU⟩ := X.realizesForm 1 zero_lt_one f hf hfLp
  change ClosedDomain μ u at hu
  have he : u =ᵐ[(μ : Measure Configuration)] f := by
    filter_upwards [hFixed] with θ hθ
    have hEq : (fun t : ℝ => Real.exp (-(1 : ℝ) * t) * transition X.laws t.toNNReal f θ) =ᵐ[
        (volume : Measure ℝ).restrict (Ioi 0)] (fun t => Real.exp (-t) * f θ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hθ t.toNNReal (Real.toNNReal_pos.mpr ht), neg_mul, one_mul]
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

                                                                                
theorem ae_const_of_fixed_transition_of_irreducible {μ : Law} (hcl : Closable μ)
    (hIrr : Irreducible μ) (X : ProperlyAssociatedDiffusion μ) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration))
    (hFixed : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ t : Time, 0 < t → transition X.laws t f θ = f θ) :
    ∃ c : ℝ, ∀ᵐ θ ∂(μ : Measure Configuration), f θ = c := by
  obtain ⟨hd, he⟩ := closedDomain_and_closedEnergy_eq_zero_of_fixed_transition hcl X hf hfLp hFixed
  exact hIrr f hd he

end

end CollisionNoncollision

end
