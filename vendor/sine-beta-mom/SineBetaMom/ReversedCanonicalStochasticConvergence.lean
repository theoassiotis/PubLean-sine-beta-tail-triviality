module

public import SineBetaMom.ReversedCanonicalStochasticTaylorMesh
public import SineBetaMom.CJGaussianPrefixProbability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- A random finite pathwise constant and a random eventual cutoff suffice
for convergence in probability. Neither needs a separately measurable choice. -/
theorem reversedCanonicalStochastic_inMeasure_of_ae_eventual_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℕ → Ω → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : TendstoInMeasure μ g atTop (fun _ => 0))
    (hBound : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |f n ω| ≤ C*|g n ω|) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hf).mpr
  intro ns hns
  obtain ⟨ms,hms,hAE⟩ := (hg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hAE,hBound] with ω hω hB
  obtain ⟨C,hC⟩ := hB
  have hDom : Tendsto (fun n => C*|g (ns (ms n)) ω|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.norm_eq_abs,norm_zero,mul_zero] using hω.norm.const_mul C
  apply squeeze_zero_norm' _ hDom
  have hPull := (hns.tendsto_atTop.comp hms.tendsto_atTop).eventually hC
  simpa only [Function.comp_def,Real.norm_eq_abs] using hPull

/-- Continuous pointwise operations at zero preserve convergence in
probability, with only measurability of the resulting observations needed. -/
theorem reversedCanonicalStochastic_inMeasure_continuous_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => 0))
    (G : Ω → ℝ → ℝ) (hG : ∀ n, AEStronglyMeasurable (fun ω => G ω (f n ω)) μ)
    (hGC : ∀ ω, ContinuousAt (G ω) 0) (hG0 : ∀ ω, G ω 0 = 0) :
    TendstoInMeasure μ (fun n ω => G ω (f n ω)) atTop (fun _ => 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hG).mpr
  intro ns hns
  obtain ⟨ms,hms,hAE⟩ := (hf.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,hAE.mono fun ω hω => ?_⟩
  simpa only [Function.comp_def,hG0] using (hGC ω).tendsto.comp hω

/-- Mean-square convergence gives convergence in probability for the
literal measurable remainders used in the Taylor sums. -/
theorem reversedCanonicalStochastic_inMeasure_of_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hI : ∀ n, Integrable (fun ω => (f n ω)^2) μ)
    (hT : Tendsto (fun n => ∫ ω, (f n ω)^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε₂ : 0 < ε^2 := sq_pos_of_pos hε
  have hRate := hT.div_const (ε^2)
  rw [zero_div] at hRate
  have hUpper := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRate
  rw [ENNReal.ofReal_zero] at hUpper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le)
  intro n
  have hMarkov := meas_ge_le_lintegral_div (μ := μ)
    ((hf n).aemeasurable.pow_const 2).ennreal_ofReal
    (ENNReal.ofReal_pos.mpr hε₂).ne' ENNReal.ofReal_ne_top
  have hIncl : {ω | ε ≤ ‖f n ω-0‖} ⊆
      {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((f n ω)^2)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    change ε ≤ ‖f n ω-0‖ at hω
    rw [sub_zero,Real.norm_eq_abs] at hω
    simpa only [sq_abs] using pow_le_pow_left₀ hε.le hω 2
  refine (measure_mono hIncl).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_div_of_pos hε₂] at hMarkov
  exact hMarkov

theorem tendstoInMeasure_reversedCanonicalStochasticMeshCost {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b) :
    TendstoInMeasure P.law (reversedCanonicalStochasticMeshCost P a b) atTop (fun _ => 0) :=
  reversedCanonicalStochastic_inMeasure_of_integral_sq
    (fun n => (memLp_reversedCanonicalStochasticMeshCost hP hab n).aestronglyMeasurable)
    (fun n => (memLp_reversedCanonicalStochasticMeshCost hP hab n).integrable_sq)
    (tendsto_integral_reversedCanonicalStochasticMeshCost_sq hP hab)

end SineBetaMom

end
