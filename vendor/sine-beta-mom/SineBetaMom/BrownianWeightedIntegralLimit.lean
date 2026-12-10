module

public import SineBetaMom.BrownianWeightedIntegralFinite
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- A probability limit of centered Gaussians with convergent variances has
the centered Gaussian law with the limiting variance. -/
theorem hasLaw_centeredGaussian_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {I : Ω → ℝ}
    {v : ℕ → ℝ≥0} {vLim : ℝ≥0}
    (hLaw : ∀ n, HasLaw (X n) (gaussianReal 0 (v n)) μ)
    (hX : TendstoInMeasure μ X atTop I) (hv : Tendsto v atTop (𝓝 vLim)) :
    HasLaw I (gaussianReal 0 vLim) μ := by
  let h := hX.tendstoInDistribution (fun n => (hLaw n).aemeasurable)
  have hI : AEMeasurable I μ := h.aemeasurable_limit
  refine ⟨hI, ?_⟩
  let : IsProbabilityMeasure (μ.map I) := (Measure.isProbabilityMeasure_map_iff hI).2 inferInstance
  apply Measure.ext_of_charFun
  funext z
  have hC := h.tendsto_charFun z
  simp only [fun n => (hLaw n).map_eq] at hC
  have hG : Tendsto (fun n => charFun (gaussianReal 0 (v n)) z) atTop
      (𝓝 (charFun (gaussianReal 0 vLim) z)) := by
    have hV : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 (vLim : ℂ)) :=
      ((Complex.continuous_ofReal.comp continuous_subtype_val).tendsto vLim).comp hv
    simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    exact ((hV.mul_const ((z : ℂ)^2)).div_const 2).neg.cexp
  exact tendsto_nhds_unique hC hG

/-- The Gaussian law of the stochastic integral specified by probability
convergence of deterministic weighted sums and convergence of their clocks. -/
theorem hasLaw_brownianWeightedLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {N : ℕ → ℕ} {t : ∀ n, Fin (N n+1) → ℝ≥0}
    (ht : ∀ n, Monotone (t n)) (g : ∀ n, Fin (N n) → ℝ)
    {I : Ω → ℝ} {v : ℝ≥0}
    (hI : TendstoInMeasure μ (fun n => brownianWeightedSum B (t n) (g n)) atTop I)
    (hv : Tendsto (fun n => brownianWeightedVariance (t n) (g n)) atTop (𝓝 v)) :
    HasLaw I (gaussianReal 0 v) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  exact hasLaw_centeredGaussian_of_tendstoInMeasure
    (fun n => hasLaw_brownianWeightedSum hB (ht n) (g n)) hI hv

end SineBetaMom

end
