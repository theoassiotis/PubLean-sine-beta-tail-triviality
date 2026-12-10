module

public import SineBetaMom.BrownianAdaptedIntegralExistence
public import SineBetaMom.PhasePastExtension

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

/-- A probability limit of the uniform sums of a bounded continuous adapted
planar integrand is their (L^2) limit. No moment hypothesis is imposed on
the proposed limit. -/
theorem brownianAdaptedUniformSum_residual_sq_tendsto_of_inMeasure {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc a b))
    {D : P.Sample → ℝ}
    (hProb : TendstoInMeasure P.law
      (fun n ω => D ω - brownianAdaptedUniformSum P F a b n ω) atTop (fun _ => 0)) :
    MemLp D 2 P.law ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((D ω - brownianAdaptedUniformSum P F a b n ω)^2) ∂P.law)
        atTop (𝓝 0) := by
  obtain ⟨I, _, hI, hStrong⟩ := exists_brownianAdaptedUniformIntegral hNoise hF hBound hab hCont
  let U := brownianAdaptedUniformSum P F a b
  have hU (n : ℕ) : MemLp (U n) 2 P.law := brownianAdaptedUniformSum_memLp hNoise hF hBound hab n
  have hUD : TendstoInMeasure P.law U atTop D := by
    rw [tendstoInMeasure_iff_norm] at hProb ⊢
    intro ε hε
    simpa only [U, sub_zero, Real.norm_eq_abs, abs_sub_comm] using hProb ε hε
  have he : D =ᵐ[P.law] I := tendstoInMeasure_ae_unique hUD
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hStrong)
  have hD : MemLp D 2 P.law := MemLp.ae_eq he.symm hI
  have hStrongD : Tendsto (fun n => eLpNorm (D - U n) 2 P.law) atTop (𝓝 0) := by
    apply hStrong.congr
    intro n
    rw [eLpNorm_sub_comm D (U n)]
    exact eLpNorm_congr_ae (he.mono fun ω hω => by simp only [U, Pi.sub_apply, hω])
  have hSq (n : ℕ) : (eLpNorm (D - U n) 2 P.law)^2 =
      ∫⁻ ω, ENNReal.ofReal ((D ω - U n ω)^2) ∂P.law := by
    have hEq := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hD.sub (hU n)).aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at hEq
    rw [hEq]
    apply lintegral_congr
    intro ω
    rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hLim : Tendsto (fun n => (eLpNorm (D - U n) 2 P.law)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.rpow_two, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hStrongD
  exact ⟨hD, hLim.congr hSq⟩

/-- A compact-interval phase equation verified in probability satisfies the
literal raw left-point mean-square residual required by the PhaseModel. -/
theorem phaseEquationResidual_lintegral_sq_tendsto_of_inMeasure {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ z a b : ℝ} (hab : a ≤ b)
    (hAdapt : ∀ t, @Measurable _ _ (noisePast P t) _ (P.phase z t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => P.phase z t ω) (Icc a b))
    (hProb : TendstoInMeasure P.law
      (fun n ω => P.phase z b ω - P.phase z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (P.phase z t ω)) -
        phaseNoiseSum P z a b n ω) atTop (fun _ => 0)) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((P.phase z b ω - P.phase z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (P.phase z t ω)) - phaseNoiseSum P z a b n ω)^2) ∂P.law)
      atTop (𝓝 0) := by
  let F (t : ℝ) (ω : P.Sample) := (Real.cos (P.phase z t ω)-1, Real.sin (P.phase z t ω))
  have hF (t : ℝ) : @Measurable _ _ (noisePast P t) _ (F t) :=
    ((Real.continuous_cos.measurable.comp (hAdapt t)).sub measurable_const).prodMk
      (Real.continuous_sin.measurable.comp (hAdapt t))
  have hBound (t : ℝ) (ω : P.Sample) : ‖F t ω‖ ≤ 2 := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · change ‖Real.cos (P.phase z t ω)-1‖ ≤ 2
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Real.neg_one_le_cos (P.phase z t ω)],
        by linarith [Real.cos_le_one (P.phase z t ω)]⟩
    · change ‖Real.sin (P.phase z t ω)‖ ≤ 2
      exact (Real.abs_sin_le_one (P.phase z t ω)).trans (by norm_num)
  have hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc a b) := by
    filter_upwards [hCont] with ω hω
    exact ((Real.continuous_cos.comp_continuousOn hω).sub continuousOn_const).prodMk
      (Real.continuous_sin.comp_continuousOn hω)
  exact (brownianAdaptedUniformSum_residual_sq_tendsto_of_inMeasure hNoise hF hBound hab hC hProb).2

/-- A phase residual in probability transfers to any version agreeing on
one full event throughout the interval. This preserves both the Lebesgue
drift integral and every left-point coefficient. -/
theorem tendstoInMeasure_phaseResidual_of_ae_eq {P : PhaseModel}
    {Φ : ℝ → ℝ → P.Sample → ℝ} {β δ z a b : ℝ} (hab : a ≤ b)
    (hEq : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, Φ z t ω = P.phase z t ω)
    (hProb : TendstoInMeasure P.law
      (fun n ω => Φ z b ω - Φ z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (Φ z t ω)) -
        phaseNoiseSum (phaseWithSameNoise P Φ) z a b n ω) atTop (fun _ => 0)) :
    TendstoInMeasure P.law
      (fun n ω => P.phase z b ω - P.phase z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (P.phase z t ω)) -
        phaseNoiseSum P z a b n ω) atTop (fun _ => 0) := by
  apply TendstoInMeasure.congr_left _ hProb
  intro n
  filter_upwards [hEq] with ω hω
  have hDrift : (∫ t in Icc a b, phaseDrift β δ z t (Φ z t ω)) =
      ∫ t in Icc a b, phaseDrift β δ z t (P.phase z t ω) :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hω t ht]
  have hSum : phaseNoiseSum (phaseWithSameNoise P Φ) z a b n ω = phaseNoiseSum P z a b n ω := by
    unfold phaseNoiseSum
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hn : 0 < n := (Nat.zero_le i).trans_lt hi'
    have hG := hω _ (phaseEulerUniformGrid_mem_Icc hab hn hi'.le)
    change Φ z (a + (i : ℝ) * ((b-a)/(n : ℝ))) ω =
      P.phase z (a + (i : ℝ) * ((b-a)/(n : ℝ))) ω at hG
    simp only [phaseWithSameNoise, noiseIncrement, hG]
  simp only [hω b ⟨hab,le_rfl⟩, hω a ⟨le_rfl,hab⟩, hDrift, hSum]

/-- Exact raw quadratic convergence on the whole pre-cutoff phase follows
from probability convergence on each compact interval before the cutoff. -/
theorem solvesPhaseSDEOnPast_of_tendstoInMeasure_phaseResidual {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ cutoff : ℝ}
    (hAdapt : ∀ z t, @Measurable _ _ (noisePast P t) _ (P.phase z t))
    (hCont : ∀ z, ∀ᵐ ω ∂P.law, ContinuousOn (fun t => P.phase z t ω) (Iic cutoff) ∧
      Tendsto (fun t => P.phase z t ω) atBot (𝓝 0))
    (hProb : ∀ z a b, a ≤ b → b ≤ cutoff → TendstoInMeasure P.law
      (fun n ω => P.phase z b ω - P.phase z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (P.phase z t ω)) -
        phaseNoiseSum P z a b n ω) atTop (fun _ => 0)) :
    SolvesPhaseSDEOnPast P β δ cutoff := by
  intro z
  refine ⟨fun a _ha => ⟨fun t _ => hAdapt z t, ?_, ?_⟩, (hCont z).mono fun _ h => h.2⟩
  · exact (hCont z).mono fun _ h => h.1.mono fun _ ht => ht.2
  · intro c d _hd₁ hd hc
    have hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => P.phase z t ω) (Icc c d) :=
      (hCont z).mono fun _ h => h.1.mono fun _ ht => ht.2.trans hd
    exact phaseEquationResidual_lintegral_sq_tendsto_of_inMeasure hNoise hc (hAdapt z) hC
      (hProb z c d hc hd)

/-- The usual situation in the canonical proof has probability convergence
for a geometric phase and strict adaptedness for an indistinguishable
version. Only the latter needs exact raw measurability. -/
theorem solvesPhaseSDEOnPast_of_tendstoInMeasure_phaseResidual_of_ae_eq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ cutoff : ℝ}
    {Φ : ℝ → ℝ → P.Sample → ℝ}
    (hAdapt : ∀ z t, @Measurable _ _ (noisePast P t) _ (P.phase z t))
    (hEq : ∀ᵐ ω ∂P.law, ∀ z t, t ≤ cutoff → Φ z t ω = P.phase z t ω)
    (hCont : ∀ z, ∀ᵐ ω ∂P.law, ContinuousOn (fun t => Φ z t ω) (Iic cutoff) ∧
      Tendsto (fun t => Φ z t ω) atBot (𝓝 0))
    (hProb : ∀ z a b, a ≤ b → b ≤ cutoff → TendstoInMeasure P.law
      (fun n ω => Φ z b ω - Φ z a ω -
        (∫ t in Icc a b, phaseDrift β δ z t (Φ z t ω)) -
        phaseNoiseSum (phaseWithSameNoise P Φ) z a b n ω) atTop (fun _ => 0)) :
    SolvesPhaseSDEOnPast P β δ cutoff := by
  apply solvesPhaseSDEOnPast_of_tendstoInMeasure_phaseResidual hNoise hAdapt
  · intro z
    filter_upwards [hEq, hCont z] with ω hω hc
    refine ⟨hc.1.congr (fun t ht => (hω z t ht).symm), hc.2.congr' ?_⟩
    filter_upwards [eventually_le_atBot cutoff] with t ht
    exact hω z t ht
  · intro z a b hab hb
    exact tendstoInMeasure_phaseResidual_of_ae_eq hab
      (hEq.mono fun ω hω t ht => hω z t (ht.2.trans hb)) (hProb z a b hab hb)

end SineBetaMom

end
