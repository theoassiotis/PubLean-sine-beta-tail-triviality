module

public import SineBetaMom.BrownianAdaptedIntegralPrefix

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem integral_brownianAdapted_singleStep_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) {G : P.Sample → ℝ × ℝ}
    (hG : @Measurable _ _ (noisePast P a) _ G) {M : ℝ} (hBound : ∀ ω, ‖G ω‖ ≤ M) :
    (∫ ω, ((G ω).1*(noiseIncrement P a b ω).1 + (G ω).2*(noiseIncrement P a b ω).2)^2 ∂P.law) ≤
      2*M^2*(b-a) := by
  have hL : MemLp G 2 P.law := MemLp.of_bound
    (hG.mono (noisePast_le_space hNoise a) le_rfl).aestronglyMeasurable M
    (Eventually.of_forall hBound)
  rw [(adapted_noiseIncrement_sq hNoise hab hG.fst hG.snd hL.fst hL.snd).2]
  have hI : (∫ ω, (G ω).1^2+(G ω).2^2 ∂P.law) ≤ 2*M^2 := by
    calc
      _ ≤ ∫ _ω : P.Sample, 2*M^2 ∂P.law := by
        apply integral_mono (hL.fst.integrable_sq.add hL.snd.integrable_sq) (integrable_const _)
        intro ω
        change (G ω).1^2 + (G ω).2^2 ≤ 2*M^2
        have h₁ := sq_le_sq.mpr (((norm_fst_le (G ω)).trans (hBound ω)).trans (le_abs_self M))
        have h₂ := sq_le_sq.mpr (((norm_snd_le (G ω)).trans (hBound ω)).trans (le_abs_self M))
        linarith
      _ = _ := by simp
  exact (mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hab)).trans_eq (by ring)

/-- Removing the one incomplete cell from a fixed-grid observation has
vanishing L² error, including observations equal to either endpoint. -/
theorem tendsto_brownianAdaptedUniformPrefix_integral {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun s ↦ F s ω) (Icc a t)) :
    Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformPrefixSum P F a b t n -
      brownianAdaptedUniformIntegral hNoise hF hBound ht.1 hCont) 2 P.law) atTop (𝓝 0) := by
  let U := brownianAdaptedUniformPrefixSum P F a b t
  let V (n : ℕ) := brownianAdaptedUniformClampedSum P F a b n t
  have hU (n : ℕ) : MemLp (U n) 2 P.law :=
    brownianAdaptedPartitionSum_memLp hNoise hF hBound _ (monotone_phaseEulerUniformGrid hab.le n) _
  have hV (n : ℕ) : MemLp (V n) 2 P.law :=
    brownianAdaptedPartitionSum_memLp hNoise hF hBound _
      (monotone_const.min (monotone_phaseEulerUniformGrid hab.le n)) _
  let UL (n : ℕ) : Lp ℝ 2 P.law := (hU n).toLp (U n)
  let VL (n : ℕ) : Lp ℝ 2 P.law := (hV n).toLp (V n)
  let I := brownianAdaptedUniformIntegral hNoise hF hBound ht.1 hCont
  have hI := (brownianAdaptedUniformIntegral_spec hNoise hF hBound ht.1 hCont).2.1
  have hTV := tendsto_brownianAdaptedUniformClampedSum_integral hNoise hF hBound hab.le ht hCont
  have hVL : Tendsto VL atTop (𝓝 (hI.toLp I)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hV I hI).mpr hTV
  have hDist : Tendsto (fun n ↦ dist (UL n) (VL n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hSmall : Tendsto (fun n : ℕ ↦ 2*M^2*((b-a)/(n:ℝ))) atTop (𝓝 0) := by
      have hStep : Tendsto (fun n : ℕ ↦ (b-a)/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2*M^2)).mul hStep
    filter_upwards [hSmall.eventually_lt_const (sq_pos_of_pos hε),
      eventually_gt_atTop (0:ℕ)] with n hnSmall hn
    let τ := phaseEulerUniformGrid a b n
    let k := brownianAdaptedUniformPrefixIndex a b t n
    obtain ⟨hkn,hL,hR⟩ := brownianAdaptedUniformPrefixIndex_cell hab ht hn
    have hN : t ≤ τ n := by simpa only [τ, phaseEulerUniformGrid_last a b hn] using ht.2
    have hEq (ω : P.Sample) : V n ω = U n ω +
        ((F (τ k) ω).1*(noiseIncrement P (τ k) t ω).1 +
          (F (τ k) ω).2*(noiseIncrement P (τ k) t ω).2) :=
      brownianAdaptedPartitionSum_clamped_in_cell P F (monotone_phaseEulerUniformGrid hab.le n)
        hkn hL hR hN ω
    have hVar := integral_brownianAdapted_singleStep_sq_le hNoise hL (hF (τ k)) (hBound (τ k))
    have hIneq : (∫ ω, (U n ω-V n ω)^2 ∂P.law) ≤ 2*M^2*((b-a)/(n:ℝ)) := by
      calc
        _ = ∫ ω, ((F (τ k) ω).1*(noiseIncrement P (τ k) t ω).1 +
          (F (τ k) ω).2*(noiseIncrement P (τ k) t ω).2)^2 ∂P.law := by
          apply integral_congr_ae
          exact Eventually.of_forall fun ω ↦ by
            change (U n ω - V n ω)^2 = _
            rw [hEq ω]
            ring
        _ ≤ 2*M^2*(t-τ k) := hVar
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((sub_le_sub_right hR _).trans_eq (phaseEulerUniformGrid_step a b n k)) (by positivity)
    have hSq : dist (UL n) (VL n)^2 < ε^2 := by
      rw [dist_eq_norm, show UL n-VL n = ((hU n).sub (hV n)).toLp (U n-V n) from
        ((hU n).toLp_sub (hV n)).symm, sq_norm_toLp_real]
      exact hIneq.trans_lt hnSmall
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
    exact lt_of_not_ge fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq
  have hUL : Tendsto UL atTop (𝓝 (hI.toLp I)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hDist.eventually_lt_const (half_pos hε),
      (Metric.tendsto_nhds.mp hVL) (ε/2) (half_pos hε)] with n hn hVn
    exact (dist_triangle _ (VL n) _).trans_lt (by linarith)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU I hI).mp hUL

end SineBetaMom

end
