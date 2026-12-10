module

public import SineBetaDLR.ExteriorCompensated
public import SineBetaDLR.GibbsEntropy

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- The finite exponent in the conditional density from (28). -/
def conditionalExponent (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (ξ η : Configuration) : ℝ :=
  -β * ((interiorHamiltonian Λ η).toReal + (exteriorPotential Λ r n ξ η).toReal)

theorem measurable_conditionalExponent (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration) :
    Measurable (conditionalExponent β Λ r n ξ) := by
  have hA := (measurable_exteriorPotential Λ r hn).comp (measurable_prodMk_left (x := ξ))
  simp only [Function.comp_def] at hA
  exact ((measurable_interiorHamiltonian Λ).ereal_toReal.add hA.ereal_toReal).const_mul (-β)

theorem exteriorGibbsMeasure_eq_tilted {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) :
    let μ := binomial Λ (n ξ)
    Integrable (fun η => Real.exp (conditionalExponent β Λ r n ξ η)) μ ∧
      exteriorGibbsMeasure β Λ r n ξ = μ.tilted (conditionalExponent β Λ r n ξ) := by
  let μ := binomial Λ (n ξ)
  let f := conditionalExponent β Λ r n ξ
  let _ : IsProbabilityMeasure μ := binomial_probability Λ (n ξ)
  have hZ := exteriorPartition_pos_lt_top_of_mem hβ Λ hΛ r hn ξ hr hξ
  have hWeight : exteriorWeight β Λ r n ξ =ᵐ[μ]
      (fun η => ENNReal.ofReal (Real.exp (f η))) := by
    filter_upwards [ae_binomial_simple Λ (n ξ)] with η hS
    have hfin : interiorHamiltonian Λ η ≠ ⊤ := by
      rw [interiorHamiltonian, ite_eq_left hS]
      exact EReal.coe_ne_top _
    simp only [exteriorWeight, gibbsWeight, conditionalExponent, f, hfin, ite_false]
  have hNorm : exteriorPartition β Λ r n ξ =
      ∫⁻ η, ENNReal.ofReal (Real.exp (f η)) ∂μ := lintegral_congr_ae hWeight
  have hExp : Integrable (fun η => Real.exp (f η)) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      ((Real.measurable_exp.comp (measurable_conditionalExponent β Λ r hn ξ)).aestronglyMeasurable)
      (Eventually.of_forall fun _ => Real.exp_nonneg _)).mp
    change (∫⁻ η, ENNReal.ofReal (Real.exp (f η)) ∂μ) ≠ ⊤
    rw [← hNorm]
    exact hZ.2.ne
  refine ⟨hExp, ?_⟩
  unfold exteriorGibbsMeasure
  dsimp only
  rw [ite_eq_left hZ, hNorm, withDensity_congr_ae hWeight]
  exact normalized_withDensity_exp_eq_tilted μ f hExp


/-- On each good fixed-count fibre the Gibbs density is bounded. Thus any
binomial-integrable observable is integrable under the conditional law. -/
theorem integrable_exteriorGibbs_of_binomial {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) {F : Configuration → ℝ}
    (hF : Integrable F (binomial Λ (n ξ))) :
    Integrable F (exteriorGibbsMeasure β Λ r n ξ) := by
  obtain ⟨C, hC⟩ := exteriorPotential_bounded_of_mem Λ hΛ r n ξ hr hξ
  obtain ⟨c, hc⟩ := interiorHamiltonian_bounded_below Λ (n ξ)
  obtain ⟨hExp, hEq⟩ := exteriorGibbsMeasure_eq_tilted hβ Λ hΛ r hn ξ hr hξ
  rw [hEq]
  apply (integrable_tilted_iff hExp F).mpr
  let D := Real.exp (-β * (c - C))
  apply (hF.norm.const_mul D).mono'
    ((measurable_conditionalExponent β Λ r hn ξ).exp.aestronglyMeasurable.smul hF.aestronglyMeasurable)
  filter_upwards [ae_binomial_mem_fibre Λ (n ξ), ae_binomial_simple Λ (n ξ)] with η hη hS
  have hBound : Real.exp (conditionalExponent β Λ r n ξ η) ≤ D := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    have hA := (abs_le.mp (hC η hη)).1
    have hH := hc η hη hS
    linarith
  change ‖Real.exp (conditionalExponent β Λ r n ξ η) • F η‖ ≤ D * ‖F η‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right hBound (norm_nonneg _)

end

end SineBetaDLR

end
