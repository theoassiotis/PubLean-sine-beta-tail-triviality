module

public import SineBetaMom.DensityCoupling
public import SineBetaMom.CJGaussianBetaPrime
public import SineBetaMom.CJGaussianBetaPrimeMoments
public import SineBetaMom.CJGaussianPearsonLimit
public import SineBetaMom.CJGaussianPearsonMoments

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace SineBetaMom

theorem lintegral_sq_standardGaussian :
    (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 1) = 1 := by
  have hL : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hSq : (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    rw [← variance_of_integral_eq_zero hL.aemeasurable integral_id_gaussianReal,
      variance_fun_id_gaussianReal]
    rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg x), hSq, ENNReal.ofReal_one]

private theorem withDensity_standardGaussian :
    (volume : Measure ℝ).withDensity (gaussianPDF 0 1) = gaussianReal 0 1 :=
  (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm

private theorem tendsto_lintegral_sq_of_tendsto_integral {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℝ} (hI : ∀ᶠ i in l, Integrable (fun x : ℝ => x ^ 2) (μ i))
    (hT : Tendsto (fun i => ∫ x, x ^ 2 ∂μ i) l (𝓝 1)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ i) l (𝓝 1) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT
  rw [ENNReal.ofReal_one] at ht
  apply ht.congr'
  filter_upwards [hI] with i hi
  exact ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg x)

/-- The first coordinate is the finite rescaled vertical increment and the
second is a standard normal variable. -/
noncomputable def cjGaussianBetaPrimeCoupling (δ s : ℝ) : Measure (ℝ × ℝ) :=
  densityCoupling (fun x => ENNReal.ofReal (cjGaussianBetaPrimeDensity s δ x)) (gaussianPDF 0 1)

theorem cjGaussianBetaPrimeCoupling_marginals {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    (cjGaussianBetaPrimeCoupling δ s).map Prod.fst = cjGaussianBetaPrimeLaw s δ ∧
    (cjGaussianBetaPrimeCoupling δ s).map Prod.snd = gaussianReal 0 1 := by
  let : IsProbabilityMeasure (volume.withDensity (fun x =>
      ENNReal.ofReal (cjGaussianBetaPrimeDensity s δ x))) :=
    cjGaussianBetaPrimeLaw_isProbabilityMeasure hs hδ
  let : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) :=
    withDensity_standardGaussian ▸ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have hp := (measurable_cjGaussianBetaPrimeDensity s δ).ennreal_ofReal
  have hq := measurable_gaussianPDF 0 1
  exact ⟨map_fst_densityCoupling hp hq, (map_snd_densityCoupling hp hq).trans withDensity_standardGaussian⟩

theorem cjGaussianBetaPrimeCoupling_isProbabilityMeasure {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    IsProbabilityMeasure (cjGaussianBetaPrimeCoupling δ s) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp
  rw [(cjGaussianBetaPrimeCoupling_marginals hδ hs).2]
  infer_instance

theorem tendsto_cjGaussianBetaPrimeCoupling_sq_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s : ℝ => ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂cjGaussianBetaPrimeCoupling δ s)
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by
    rw [withDensity_standardGaussian]; infer_instance
  apply tendsto_lintegral_sq_sub_densityCoupling
    (Eventually.of_forall fun s => (measurable_cjGaussianBetaPrimeDensity s δ).ennreal_ofReal)
    (measurable_gaussianPDF 0 1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact cjGaussianBetaPrimeLaw_isProbabilityMeasure hs hδ
  · exact Eventually.of_forall fun x =>
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cjGaussianBetaPrimeDensity hδ x)
  · rw [withDensity_standardGaussian, lintegral_sq_standardGaussian]
    exact ENNReal.one_ne_top
  · rw [withDensity_standardGaussian, lintegral_sq_standardGaussian]
    apply tendsto_lintegral_sq_of_tendsto_integral _ (tendsto_integral_cjGaussianBetaPrime_sq hδ)
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with s hs
    exact integrable_cjGaussianBetaPrime_pow hs hδ (by norm_num)

/-- The first coordinate is the finite rescaled horizontal Pearson variable
and the second is a standard normal variable. -/
noncomputable def cjGaussianPearsonCoupling (δ s : ℝ) : Measure (ℝ × ℝ) :=
  densityCoupling (fun x => ENNReal.ofReal (cjGaussianPearsonDensity δ s x)) (gaussianPDF 0 1)

theorem cjGaussianPearsonCoupling_marginals {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    (cjGaussianPearsonCoupling δ s).map Prod.fst = cjGaussianPearsonLaw δ s ∧
    (cjGaussianPearsonCoupling δ s).map Prod.snd = gaussianReal 0 1 := by
  let : IsProbabilityMeasure (volume.withDensity (fun x =>
      ENNReal.ofReal (cjGaussianPearsonDensity δ s x))) :=
    cjGaussianPearsonLaw_isProbabilityMeasure hδ hs
  let : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by
    rw [withDensity_standardGaussian]; infer_instance
  have hp := (measurable_cjGaussianPearsonDensity δ s).ennreal_ofReal
  have hq := measurable_gaussianPDF 0 1
  exact ⟨map_fst_densityCoupling hp hq, (map_snd_densityCoupling hp hq).trans withDensity_standardGaussian⟩

theorem cjGaussianPearsonCoupling_isProbabilityMeasure {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    IsProbabilityMeasure (cjGaussianPearsonCoupling δ s) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp
  rw [(cjGaussianPearsonCoupling_marginals hδ hs).2]
  infer_instance

theorem tendsto_cjGaussianPearsonCoupling_sq_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s : ℝ => ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂cjGaussianPearsonCoupling δ s)
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by
    rw [withDensity_standardGaussian]; infer_instance
  apply tendsto_lintegral_sq_sub_densityCoupling
    (Eventually.of_forall fun s => (measurable_cjGaussianPearsonDensity δ s).ennreal_ofReal)
    (measurable_gaussianPDF 0 1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact cjGaussianPearsonLaw_isProbabilityMeasure hδ hs
  · exact Eventually.of_forall (tendsto_cjGaussianPearsonDensity_ennreal hδ)
  · rw [withDensity_standardGaussian, lintegral_sq_standardGaussian]
    exact ENNReal.one_ne_top
  · rw [withDensity_standardGaussian, lintegral_sq_standardGaussian]
    apply tendsto_lintegral_sq_of_tendsto_integral _ (tendsto_integral_cjGaussianPearson_sq δ)
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
    exact integrable_cjGaussianPearson_pow (by linarith) 2 (by norm_num; linarith)

end SineBetaMom

end
