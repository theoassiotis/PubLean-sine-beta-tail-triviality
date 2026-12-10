module

public import SineBetaMom.BrownianAdaptedIntegralComparison

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem brownianAdaptedPartitionSum_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) (σ : ℕ → ℝ) (hσ : Monotone σ) (n : ℕ) :
    MemLp (brownianAdaptedPartitionSum P F σ n) 2 P.law := by
  have hL (t : ℝ) : MemLp (F t) 2 P.law :=
    MemLp.of_bound ((hF t).mono (noisePast_le_space hNoise t) le_rfl).aestronglyMeasurable M
      (Eventually.of_forall (hBound t))
  exact memLp_finsetSum _ fun i _ ↦
    (adapted_noiseIncrement_sq hNoise (hσ (Nat.le_succ i))
      (hF _).fst (hF _).snd (hL _).fst (hL _).snd).1

/-- Every deterministic sequence of finite nondecreasing partitions with
the same endpoints and vanishing maximum cell length gives the same L²
integral. There is no nestedness or uniform-grid assumption. -/
theorem tendsto_brownianAdaptedPartitionSum_integral {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b))
    (σ : ℕ → ℕ → ℝ) (k : ℕ → ℕ) (hσ : ∀ n, Monotone (σ n))
    (hstart : ∀ n, 0 < n → σ n 0 = a) (hend : ∀ n, 0 < n → σ n (k n) = b)
    (hmesh : ∀ d > 0, ∀ᶠ n in atTop, ∀ i < k n, σ n (i+1)-σ n i < d) :
    Tendsto (fun n ↦ eLpNorm (brownianAdaptedPartitionSum P F (σ n) (k n) -
      brownianAdaptedUniformIntegral hNoise hF hBound hab hCont) 2 P.law) atTop (𝓝 0) := by
  let U := brownianAdaptedUniformSum P F a b
  let V (n : ℕ) := brownianAdaptedPartitionSum P F (σ n) (k n)
  let hU := brownianAdaptedUniformSum_memLp hNoise hF hBound hab
  let hV (n : ℕ) := brownianAdaptedPartitionSum_memLp hNoise hF hBound (σ n) (hσ n) (k n)
  let UL (n : ℕ) : Lp ℝ 2 P.law := (hU n).toLp (U n)
  let VL (n : ℕ) : Lp ℝ 2 P.law := (hV n).toLp (V n)
  let I := brownianAdaptedUniformIntegral hNoise hF hBound hab hCont
  have hI := (brownianAdaptedUniformIntegral_spec hNoise hF hBound hab hCont).2.1
  have hTI := (brownianAdaptedUniformIntegral_spec hNoise hF hBound hab hCont).2.2
  have hUL : Tendsto UL atTop (𝓝 (hI.toLp I)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU I hI).mpr hTI
  have hDist : Tendsto (fun n ↦ dist (VL n) (UL n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε^2/(1+(b-a))
    have hη : 0 < η := div_pos (sq_pos_of_pos hε) (by linarith)
    have hη' : η*(b-a) < ε^2 := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 1+(b-a))]
      nlinarith [sq_pos_of_pos hε]
    obtain ⟨d, hd, hD⟩ := exists_brownianAdaptedCoefficient_L2_modulus
      (fun t ↦ (hF t).mono (noisePast_le_space hNoise t) le_rfl) hBound hCont η hη
    have hStep : Tendsto (fun n : ℕ ↦ (b-a)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hmesh (d/2) (half_pos hd), hStep.eventually_lt_const (half_pos hd),
      eventually_gt_atTop (0:ℕ)] with n hnmesh hnstep hn
    have hσn0 := hstart n hn
    have hσn1 := hend n hn
    have hComp := integral_brownianAdaptedPartitionSum_difference_sq_le hNoise hF hBound
      (σ n) (phaseEulerUniformGrid a b n) (hσ n) (monotone_phaseEulerUniformGrid hab n) (k n) n
      (by simpa only [phaseEulerUniformGrid_zero] using hσn0)
      (by simpa only [phaseEulerUniformGrid_last a b hn] using hσn1) hnmesh
      (fun i _ ↦ by simpa only [phaseEulerUniformGrid_step] using hnstep)
      (fun s hs t ht hst ↦ by
        rw [hσn0,hσn1] at hs ht
        exact (hD s hs t ht hst).le)
    have hSq : dist (VL n) (UL n)^2 < ε^2 := by
      rw [dist_eq_norm, show VL n - UL n = ((hV n).sub (hU n)).toLp (V n-U n) from
        ((hV n).toLp_sub (hU n)).symm, sq_norm_toLp_real]
      change (∫ ω, (V n ω-U n ω)^2 ∂P.law) < ε^2
      rw [hσn0,hσn1] at hComp
      exact hComp.trans_lt hη'
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
    exact lt_of_not_ge fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq
  have hVL : Tendsto VL atTop (𝓝 (hI.toLp I)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hDist.eventually_lt_const (half_pos hε),
      (Metric.tendsto_nhds.mp hUL) (ε/2) (half_pos hε)] with n hn hUn
    exact (dist_triangle _ (UL n) _).trans_lt (by linarith)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hV I hI).mp hVL

end SineBetaMom

end
