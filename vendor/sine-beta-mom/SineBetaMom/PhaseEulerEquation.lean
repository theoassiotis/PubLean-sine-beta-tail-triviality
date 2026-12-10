module

public import SineBetaMom.PhaseEulerPathConvergence
public import SineBetaMom.PhaseEulerRiemann
import SineBetaMom.PhasePathObservation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem exists_phaseEulerUniformLimit_jointVersion {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∃ X : ℝ → P.Sample → ℝ, Measurable (Function.uncurry X) ∧
      ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω = phaseEulerUniformLimit P β δ spectral a b x₀ t ω := by
  let c (t : ℝ) := max a (min t b)
  have hc (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hccont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  let X (t : ℝ) := phaseEulerUniformLimit P β δ spectral a b x₀ (c t)
  have hMeas (t : ℝ) : Measurable (X t) :=
    (measurable_phaseEulerUniformLimit_past hab.le hx₀ (hc t).1).mono (noisePast_le_space hNoise _) le_rfl
  have hC : ∀ᵐ ω ∂P.law, Continuous (fun t => X t ω) := by
    filter_upwards [ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀] with ω hω
    change Continuous ((fun t => phaseEulerUniformLimit P β δ spectral a b x₀ t ω) ∘ c)
    simpa only [continuousOn_univ] using
      (hω.comp (hccont.continuousOn (s := univ)) (fun t _ => hc t))
  obtain ⟨Y, hY, hYX⟩ := exists_measurable_continuousPath_version hMeas hC
  refine ⟨fun t ω => Y ω t, ?_, ?_⟩
  · exact measurable_uncurry_of_continuous_of_measurable (fun ω => (Y ω).continuous) fun t =>
      (ContinuousMap.measurable_eval t).comp hY
  · filter_upwards [hYX] with ω hω t ht
    rw [hω t]
    have he : c t = t := by dsimp only [c]; rw [min_eq_left ht.2, max_eq_right ht.1]
    simp only [X, he]

private theorem aemeasurable_phaseEulerUniformLimit_sine_integral
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    (β δ spectral : ℝ) {a b : ℝ} (hab : a < b) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) {c d : ℝ}
    (hcd : Icc c d ⊆ Icc a b) :
    AEMeasurable (fun ω => ∫ t in Icc c d,
      Real.sin (phaseEulerUniformLimit P β δ spectral a b x₀ t ω)) P.law := by
  obtain ⟨X, hX, hEq⟩ := exists_phaseEulerUniformLimit_jointVersion hNoise β δ spectral hab hx₀
  have hMeas : Measurable (fun p : P.Sample × ℝ => Real.sin (X p.2 p.1)) :=
    Real.continuous_sin.measurable.comp (hX.comp measurable_swap)
  have hInt : Measurable (fun ω => ∫ t in Icc c d, Real.sin (X t ω)) :=
    hMeas.stronglyMeasurable.integral_prod_right'.measurable
  refine hInt.aemeasurable.congr ?_
  filter_upwards [hEq] with ω hω
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  rw [hω t (hcd ht)]

theorem phaseEulerUniformLimit_riemann_L2 {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) (hcd : c ≤ d) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    let R (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum c d n (fun t => Real.sin (X t ω))
    let I (ω : P.Sample) := ∫ t in Icc c d, Real.sin (X t ω)
    (∀ n, MemLp (fun ω => I ω - R n ω) 2 P.law) ∧
      Tendsto (fun n => ∫ ω, (I ω - R n ω)^2 ∂P.law) atTop (𝓝 0) := by
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  let R (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum c d n (fun t => Real.sin (X t ω))
  let I (ω : P.Sample) := ∫ t in Icc c d, Real.sin (X t ω)
  let L := d-c
  have hR (n : ℕ) : Measurable (R n) := by
    unfold R phaseEulerRiemannSum
    apply Finset.measurable_sum
    intro i _
    let τ := phaseEulerUniformGrid c d n
    have hτi : a ≤ τ i := hc.trans ((phaseEulerUniformGrid_zero c d n).ge.trans
      (monotone_phaseEulerUniformGrid hcd n (Nat.zero_le i)))
    have hXm : Measurable (X (τ i)) :=
      (measurable_phaseEulerUniformLimit_past hab.le hx₀ hτi).mono (noisePast_le_space hNoise _) le_rfl
    exact (Real.continuous_sin.measurable.comp hXm).const_mul (τ (i+1)-τ i)
  have hI : AEMeasurable I P.law := aemeasurable_phaseEulerUniformLimit_sine_integral hNoise β δ spectral hab hx₀
    (Icc_subset_Icc hc hd)
  have hIR (n : ℕ) (ω : P.Sample) : |I ω - R n ω| ≤ 2*L := by
    have hRb : |R n ω| ≤ L := by
      simpa only [one_mul] using abs_phaseEulerRiemannSum_le hcd (by norm_num : 0 ≤ (1 : ℝ))
        n (fun _ _ => Real.abs_sin_le_one _)
    have hIb : |I ω| ≤ L := by
      change ‖∫ t in Icc c d, Real.sin (X t ω)‖ ≤ _
      refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
        (fun t _ => Real.abs_sin_le_one (X t ω))).trans_eq ?_
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), one_mul]
    exact (abs_sub _ _).trans (by linarith)
  have hLp (n : ℕ) : MemLp (fun ω => I ω - R n ω) 2 P.law :=
    MemLp.of_bound (hI.sub (hR n).aemeasurable).aestronglyMeasurable (2*L)
      (Eventually.of_forall (hIR n))
  refine ⟨hLp, ?_⟩
  have hAE : ∀ᵐ ω ∂P.law, Tendsto (fun n => (I ω - R n ω)^2) atTop (𝓝 0) := by
    filter_upwards [ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀] with ω hω
    have h := tendsto_phaseEulerRiemannSum hcd
      (Real.continuous_sin.comp_continuousOn (hω.mono (Icc_subset_Icc hc hd)))
    change Tendsto (fun n => R n ω) atTop (𝓝 (I ω)) at h
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_const_nhds (x := I ω)).sub h).pow 2
  have hResult := tendsto_integral_of_dominated_convergence (fun _ : P.Sample => (2*L)^2)
    (fun n => (hLp n).integrable_sq.aestronglyMeasurable) (integrable_const _) ?_ hAE
  · simpa only [integral_zero] using hResult
  · intro n
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hIR n ω).trans (le_abs_self _))

theorem sum_phaseEulerStep_for_uniform_path {P : PhaseModel} {β δ spectral a b : ℝ} {n : ℕ}
    (hn : 0 < n) (X : ℝ → P.Sample → ℝ) (ω : P.Sample) :
    let τ := phaseEulerUniformGrid a b n
    (∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X (τ i) ω) ω) =
      phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a -
      δ * phaseEulerRiemannSum a b n (fun t => Real.sin (X t ω)) +
      phaseNoiseSum (phaseWithSameNoise P (fun _ t => X t)) spectral a b n ω := by
  let τ := phaseEulerUniformGrid a b n
  let G := phaseEulerSpectral β spectral
  have hDrift : (∑ i ∈ Finset.range n, (G (τ (i+1)) - G (τ i))) = G b - G a := by
    have h := Finset.sum_range_sub (G ∘ τ) n
    simpa only [Function.comp_apply, τ, phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn] using h
  have hSine : (∑ i ∈ Finset.range n, δ * Real.sin (X (τ i) ω) * (τ (i+1)-τ i)) =
      δ * phaseEulerRiemannSum a b n (fun t => Real.sin (X t ω)) := by
    unfold phaseEulerRiemannSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change δ * Real.sin (X (τ i) ω) * (τ (i+1)-τ i) =
      δ * ((τ (i+1)-τ i) * Real.sin (X (τ i) ω))
    ring
  let B (i : ℕ) :=
    (Real.cos (X (τ i) ω) - 1) * (noiseIncrement P (τ i) (τ (i+1)) ω).1 +
      Real.sin (X (τ i) ω) * (noiseIncrement P (τ i) (τ (i+1)) ω).2
  have hStep (i : ℕ) : phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X (τ i) ω) ω =
      (G (τ (i+1)) - G (τ i)) - δ * Real.sin (X (τ i) ω) * (τ (i+1)-τ i) + B i := rfl
  change (∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X (τ i) ω) ω) = _
  simp_rw [hStep]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hDrift, hSine]
  rfl

/-- Vanishing mean-square bounds for three summands give the same
conclusion for their almost-sure sum. -/
theorem tendsto_lintegral_sq_of_three_errors {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G H Z : ℕ → Ω → ℝ}
    (hLp : ∀ᶠ n in atTop, MemLp (F n) 2 μ ∧ MemLp (G n) 2 μ ∧ MemLp (H n) 2 μ)
    (hEq : ∀ᶠ n in atTop, Z n =ᵐ[μ] (F n + G n) + H n)
    (hFT : Tendsto (fun n => ∫ ω, F n ω^2 ∂μ) atTop (𝓝 0))
    (hGT : Tendsto (fun n => ∫ ω, G n ω^2 ∂μ) atTop (𝓝 0))
    (hHT : Tendsto (fun n => ∫ ω, H n ω^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Z n ω^2) ∂μ) atTop (𝓝 0) := by
  have hZBound : ∀ᶠ n in atTop, (∫ ω, Z n ω^2 ∂μ) ≤
      2 * (2 * ((∫ ω, F n ω^2 ∂μ) + (∫ ω, G n ω^2 ∂μ)) + (∫ ω, H n ω^2 ∂μ)) := by
    filter_upwards [hLp, hEq] with n hn hZn
    obtain ⟨hf,hg,hh⟩ := hn
    have hZE : (∫ ω, Z n ω^2 ∂μ) = ∫ ω, ((F n + G n) ω + H n ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hZn] with ω hω
      rw [hω]
      rfl
    rw [hZE]
    exact (integral_sq_add_le_of_memLp (hf.add hg) hh).trans
      (mul_le_mul_of_nonneg_left (add_le_add (integral_sq_add_le_of_memLp hf hg) le_rfl) (by norm_num))
  have hLimit : Tendsto (fun n => ∫ ω, Z n ω^2 ∂μ) atTop (𝓝 0) := by
    have hSum := (((hFT.add hGT).const_mul 2).add hHT).const_mul 2
    simp only [add_zero, mul_zero] at hSum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
      (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hZBound
  have hLin := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLimit
  change Tendsto (fun n => ENNReal.ofReal (∫ ω, Z n ω^2 ∂μ)) atTop (𝓝 (ENNReal.ofReal 0)) at hLin
  rw [ENNReal.ofReal_zero] at hLin
  refine hLin.congr' ?_
  filter_upwards [hLp, hEq] with n hn hZn
  obtain ⟨hf,hg,hh⟩ := hn
  have hZ : MemLp (Z n) 2 μ := MemLp.ae_eq hZn.symm ((hf.add hg).add hh)
  exact ofReal_integral_eq_lintegral_ofReal hZ.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)

end SineBetaMom

end
