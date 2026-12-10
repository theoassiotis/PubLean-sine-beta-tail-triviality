module

public import SineBetaMom.HyperbolicReflectedRotationDriverLaw
public import SineBetaMom.BrownianAdaptedIntegralPrefixLimit
public import SineBetaMom.BrownianLeftSumDrift
public import SineBetaMom.BrownianLeftSumLocalization

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The actual raw stochastic primitive of a bounded adapted coefficient
on the deterministic stopped interval. The value outside the interval
is irrelevant to its interval contracts. -/
noncomputable def brownianAdaptedStoppedPrimitive {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {T : ℝ} {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    {M : ℝ} (hM : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T))
    (s : ℝ) : P.Sample → ℝ :=
  if hs : s ∈ Icc 0 T then
    brownianAdaptedUniformIntegral hP hF hM hs.1
      (hCont.mono fun _ h => h.mono (Icc_subset_Icc le_rfl hs.2))
  else 0

theorem brownianAdaptedStoppedPrimitive_eq {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {T s : ℝ} {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    {M : ℝ} (hM : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T))
    (hs : s ∈ Icc 0 T)
    (hCs : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 s)) :
    brownianAdaptedStoppedPrimitive hP hF hM hCont s =
      brownianAdaptedUniformIntegral hP hF hM hs.1 hCs := by
  simp only [brownianAdaptedStoppedPrimitive,dite_eq_left hs]

theorem measurable_brownianAdaptedStoppedPrimitive_past {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {T : ℝ} {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    {M : ℝ} (hM : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T)) (s : ℝ) :
    @Measurable P.Sample ℝ (noisePast P s) _ (brownianAdaptedStoppedPrimitive hP hF hM hCont s) := by
  by_cases hs : s ∈ Icc 0 T
  · have hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 s) :=
      hCont.mono fun _ h => h.mono (Icc_subset_Icc le_rfl hs.2)
    rw [brownianAdaptedStoppedPrimitive_eq hP hF hM hCont hs hC]
    exact (brownianAdaptedUniformIntegral_spec hP hF hM hs.1 hC).1
  · simp only [brownianAdaptedStoppedPrimitive,dite_eq_right hs]
    exact measurable_const

theorem tendstoInMeasure_brownianAdaptedStoppedPrimitive_uniform
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T s : ℝ} {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    {M : ℝ} (hM : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T)) (hs : s ∈ Icc 0 T) :
    TendstoInMeasure P.law (brownianAdaptedUniformSum P F 0 s) atTop
      (brownianAdaptedStoppedPrimitive hP hF hM hCont s) := by
  have hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 s) :=
    hCont.mono fun _ h => h.mono (Icc_subset_Icc le_rfl hs.2)
  rw [brownianAdaptedStoppedPrimitive_eq hP hF hM hCont hs hC]
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (brownianAdaptedUniformIntegral_spec hP hF hM hs.1 hC).2.2

theorem tendstoInMeasure_brownianAdaptedStoppedPrimitive_prefix
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T s : ℝ} (hT : 0 < T) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    {M : ℝ} (hM : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T)) (hs : s ∈ Icc 0 T) :
    let τ := phaseEulerUniformGrid 0 T
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
      ((F (τ n j) ω).1 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 +
        (F (τ n j) ω).2 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).2))
      atTop (brownianAdaptedStoppedPrimitive hP hF hM hCont s) := by
  intro τ
  have hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 s) :=
    hCont.mono fun _ h => h.mono (Icc_subset_Icc le_rfl hs.2)
  rw [brownianAdaptedStoppedPrimitive_eq hP hF hM hCont hs hC]
  have h := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (tendsto_brownianAdaptedUniformPrefix_integral hP hF hM hT hs hC)
  refine h.congr ?_ EventuallyEq.rfl
  intro n
  apply Eventually.of_forall
  intro ω
  unfold brownianAdaptedUniformPrefixSum brownianAdaptedPartitionSum
    brownianAdaptedUniformPrefixIndex brownianUniformTiltPrefix
  simp only [τ,sub_zero,mul_comm (s/T)]

theorem aemeasurable_brownianAdaptedStoppedPrimitive {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {T : ℝ} {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t))
    {M : ℝ} (hM : ∀ t ω, ‖F t ω‖ ≤ M)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T)) (s : ℝ) :
    AEMeasurable (brownianAdaptedStoppedPrimitive hP hF hM hCont s) P.law :=
  ((measurable_brownianAdaptedStoppedPrimitive_past hP hF hM hCont s).mono
    (noisePast_le_space hP s) le_rfl).aemeasurable

end SineBetaMom

end
