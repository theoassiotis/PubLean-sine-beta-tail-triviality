module

public import SineBetaMom.BrownianAdaptedIntegralExistence

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedUniformIntegral {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b)) : P.Sample → ℝ :=
  (exists_brownianAdaptedUniformIntegral hNoise hF hBound hab hCont).choose

theorem brownianAdaptedUniformIntegral_spec {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b)) :
    let I := brownianAdaptedUniformIntegral hNoise hF hBound hab hCont
    @Measurable _ _ (noisePast P b) _ I ∧ MemLp I 2 P.law ∧
      Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a b n - I) 2 P.law)
        atTop (𝓝 0) :=
  (exists_brownianAdaptedUniformIntegral hNoise hF hBound hab hCont).choose_spec

theorem ae_eq_of_brownianAdaptedUniformSum_limits {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    {I J : P.Sample → ℝ} (hI : MemLp I 2 P.law) (hJ : MemLp J 2 P.law)
    (hTI : Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a b n - I) 2 P.law)
      atTop (𝓝 0))
    (hTJ : Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a b n - J) 2 P.law)
      atTop (𝓝 0)) : I =ᵐ[P.law] J := by
  let U := brownianAdaptedUniformSum P F a b
  let hU := brownianAdaptedUniformSum_memLp hNoise hF hBound hab
  have hEq := tendsto_nhds_unique
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU I hI).mpr hTI)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU J hJ).mpr hTJ)
  exact (MemLp.toLp_eq_toLp_iff hI hJ).mp hEq

end SineBetaMom

end
