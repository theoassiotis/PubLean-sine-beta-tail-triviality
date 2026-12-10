module

public import SineBetaMom.BrownianWeightedIntegralLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- A sectionwise Gaussian law identifies the joint law of a random weight
environment and the horizontal observation with independent Brownian
motion evaluated at the environment's variance clock. -/
theorem map_prod_brownianClock_eq_of_section_gaussian
    {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (η : Measure D) (μ : Measure Ω) [SFinite μ] {ν : Measure OneSidedRealPath}
    (hν : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) ν)
    {I : D × Ω → ℝ} (hI : Measurable I) {A : D → ℝ≥0} (hA : Measurable A)
    (hLaw : ∀ᵐ d ∂η, HasLaw (fun ω => I (d,ω)) (gaussianReal 0 (A d)) μ) :
    (η.prod μ).map (fun p : D × Ω => (p.1, I p)) =
      (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, p.2 (A p.1))) := by
  let : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  let F (p : D × Ω) := (p.1, I p)
  let G (p : D × OneSidedRealPath) := (p.1, p.2 (A p.1))
  have hF : Measurable F := measurable_fst.prodMk hI
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ≥0 => p.1 p.2) := continuous_eval
  have hG : Measurable G :=
    measurable_fst.prodMk (hEval.measurable.comp (measurable_snd.prodMk (hA.comp measurable_fst)))
  change (η.prod μ).map F = (η.prod ν).map G
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hF hs, Measure.map_apply hG hs, Measure.prod_apply (hF hs),
    Measure.prod_apply (hG hs)]
  apply lintegral_congr_ae
  filter_upwards [hLaw] with d hd
  let C := Prod.mk d ⁻¹' s
  have hC : MeasurableSet C := measurable_prodMk_left hs
  let X (ω : Ω) := I (d,ω)
  let Y (p : OneSidedRealPath) := p (A d)
  have hX : Measurable X := hI.comp measurable_prodMk_left
  have hY : Measurable Y := ContinuousMap.measurable_eval (A d)
  change μ (X ⁻¹' C) = ν (Y ⁻¹' C)
  rw [← Measure.map_apply hX hC, ← Measure.map_apply hY hC, hd.map_eq,
    (hν.hasLaw_eval (A d)).map_eq]

/-- Sectionwise convergence of weighted Brownian sums identifies the
conditional law of their limit, jointly with the weight environment. -/
theorem map_prod_brownianClock_eq_of_weightedLimits
    {D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω] (η : Measure D)
    {μ : Measure Ω} {ν : Measure OneSidedRealPath}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {I : D × Ω → ℝ} (hI : Measurable I) {A : D → ℝ≥0} (hA : Measurable A)
    {N : ℕ → ℕ} {t : ∀ n, Fin (N n+1) → ℝ≥0}
    (ht : ∀ n, Monotone (t n)) (g : ∀ n, D → Fin (N n) → ℝ)
    (hLimit : ∀ᵐ d ∂η,
      TendstoInMeasure μ (fun n => brownianWeightedSum B (t n) (g n d)) atTop
        (fun ω => I (d,ω)) ∧
      Tendsto (fun n => brownianWeightedVariance (t n) (g n d)) atTop (𝓝 (A d))) :
    (η.prod μ).map (fun p : D × Ω => (p.1, I p)) =
      (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, p.2 (A p.1))) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  apply map_prod_brownianClock_eq_of_section_gaussian η μ hν hI hA
  exact hLimit.mono fun d hd => hasLaw_brownianWeightedLimit hB ht (fun n => g n d) hd.1 hd.2

end SineBetaMom

end
