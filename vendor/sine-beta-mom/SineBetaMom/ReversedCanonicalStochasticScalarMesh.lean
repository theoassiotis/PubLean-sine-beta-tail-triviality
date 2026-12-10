module

public import SineBetaMom.ReversedCanonicalStochasticMeshDefinitions

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The source phase drift's ordinary Riemann error vanishes in probability.
The literal Lebesgue integral is measurable as an almost-sure limit of
measurable finite Riemann sums. -/
theorem tendstoInMeasure_reversedCanonicalStochasticDriftRiemann
    {P : PhaseModel} [IsFiniteMeasure P.law] (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b)
    (φ : ℝ → P.Sample → ℝ)
    (hM : ∀ t, Measurable (φ t))
    (hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => φ t ω) (Icc a b)) :
    TendstoInMeasure P.law (fun n ω => phaseEulerRiemannSum a b n
      (fun t => phaseDrift β δ spectral t (φ t ω))-
      ∫ t in Icc a b, phaseDrift β δ spectral t (φ t ω)) atTop (fun _ => 0) := by
  have hR (n : ℕ) : Measurable (fun ω => phaseEulerRiemannSum a b n
      (fun t => phaseDrift β δ spectral t (φ t ω))) := by
    unfold phaseEulerRiemannSum
    apply Finset.measurable_fun_sum
    intro j hj
    have hφ : Measurable (φ (phaseEulerUniformGrid a b n j)) :=
      hM _
    unfold phaseDrift
    fun_prop
  have hT : ∀ᵐ ω ∂P.law, Tendsto (fun n => phaseEulerRiemannSum a b n
      (fun t => phaseDrift β δ spectral t (φ t ω))) atTop
      (𝓝 (∫ t in Icc a b, phaseDrift β δ spectral t (φ t ω))) := by
    filter_upwards [hC] with ω hω
    apply tendsto_phaseEulerRiemannSum hab
    unfold phaseDrift
    fun_prop
  have hI := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hR n).aestronglyMeasurable) hT
  apply tendstoInMeasure_of_tendsto_ae (fun n => ((hR n).aestronglyMeasurable.sub hI))
  filter_upwards [hT] with ω hω
  simpa only [sub_self,Pi.sub_apply] using hω.sub_const
    (∫ t in Icc a b, phaseDrift β δ spectral t (φ t ω))

/-- The centered quadratic source phase mesh vanishes in probability. -/
theorem tendstoInMeasure_reversedCanonicalStochasticQuadraticMesh
    {P : PhaseModel} (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (φ : ℝ → P.Sample → ℝ)
    (hA : ∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (φ t)) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, ∑ i : Fin 3,
      reversedCanonicalStochasticQuadraticCoefficient i (φ (phaseEulerUniformGrid a b n j) ω)*
        brownianQuadraticFeature i ((b-a)/(n:ℝ))
          (noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω))
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_brownianQuadraticMesh_uniform hP hab
  · intro n i j
    exact (measurable_reversedCanonicalStochasticQuadraticCoefficient i).comp (hA _)
  · intro n i j
    exact Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using abs_reversedCanonicalStochasticQuadraticCoefficient_le i (φ _ ω)

/-- No phase localization is required for the horizontal integral error:
its exact coefficient is cos(φ)-1, bounded by two. -/
theorem tendstoInMeasure_reversedCanonicalStochasticHorizontalMesh
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {a b c : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : HyperbolicNormalizedLeftLimit P c J)
    (φ : ℝ → P.Sample → ℝ)
    (hA : ∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (φ t)) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      (Real.cos (φ (phaseEulerUniformGrid a b n j) ω)-1)*
        hyperbolicWeightedStepError P J (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω)
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_hyperbolicWeightedStepError_weighted hP hab hJ
    (F := fun n j ω => Real.cos (φ (phaseEulerUniformGrid a b n j) ω)-1) (R := 2)
  · intro n j
    exact ((hA _).cos.sub measurable_const)
  · norm_num
  · intro n j
    intro ω
    have h := Real.abs_cos_le_one (φ (phaseEulerUniformGrid a b n j) ω)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

/-- The scalar exponential-height error remains negligible after the
bounded sine coefficient of the phase differential. -/
theorem tendstoInMeasure_reversedCanonicalStochasticHeightMesh
    {P : PhaseModel} (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (δ : ℝ) (φ : ℝ → P.Sample → ℝ) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      Real.sin (φ (phaseEulerUniformGrid a b n j) ω)*
        reversedCanonicalStochasticHeightRemainder δ ((b-a)/(n:ℝ))
          (noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω).2)
      atTop (fun _ => 0) := by
  apply tendstoInMeasure_zero_of_abs_eventually_le
    (tendstoInMeasure_reversedCanonicalStochasticHeightRemainder_sum hP hab δ)
  exact Eventually.of_forall fun n => Eventually.of_forall fun ω => by
    have hNon : 0 ≤ ∑ j ∈ Finset.range n,
      |reversedCanonicalStochasticHeightRemainder δ ((b-a)/(n:ℝ))
        (noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω).2| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [abs_of_nonneg hNon]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)

end SineBetaMom

end
