module

public import SineBetaMom.BrownianAdaptedIntegralRefinement
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem cauchySeq_brownianAdaptedUniformSum_toLp {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b)) :
    CauchySeq (fun n ↦ (brownianAdaptedUniformSum_memLp hNoise hF hBound hab n).toLp
      (brownianAdaptedUniformSum P F a b n)) := by
  let U := brownianAdaptedUniformSum P F a b
  let hU := brownianAdaptedUniformSum_memLp hNoise hF hBound hab
  let V (n : ℕ) : Lp ℝ 2 P.law := (hU n).toLp (U n)
  change CauchySeq V
  apply Metric.cauchySeq_iff.mpr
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
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hStep.eventually_lt_const (half_pos hd)).and (eventually_gt_atTop (0:ℕ)))
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  obtain ⟨hnD, hn₀⟩ := hN n hn
  obtain ⟨hmD, hm₀⟩ := hN m hm
  have hDiff (i : ℕ) (hi : i < n*m) :
      (∫ ω, ((F (phaseEulerUniformGrid a b n (i/m)) ω).1 -
        (F (phaseEulerUniformGrid a b m (i/n)) ω).1)^2 +
        ((F (phaseEulerUniformGrid a b n (i/m)) ω).2 -
        (F (phaseEulerUniformGrid a b m (i/n)) ω).2)^2 ∂P.law) ≤ η := by
    let z := phaseEulerUniformGrid a b (n*m) i
    have hiN : i/m < n := (Nat.div_lt_iff_lt_mul hm₀).mpr hi
    have hiM : i/n < m := (Nat.div_lt_iff_lt_mul hn₀).mpr (by simpa only [Nat.mul_comm m n] using hi)
    have hgn := phaseEulerUniformGrid_mem_Icc hab hn₀ hiN.le
    have hgm := phaseEulerUniformGrid_mem_Icc hab hm₀ hiM.le
    have hn' : dist (phaseEulerUniformGrid a b n (i/m)) z < d/2 :=
      (dist_phaseEulerUniformGrid_le_step
        (brownianAdaptedUniformGrid_mem_refinedCell hab n hm₀ i)).trans_lt hnD
    have hm' : dist (phaseEulerUniformGrid a b m (i/n)) z < d/2 := by
      simpa only [Nat.mul_comm m n] using
        (dist_phaseEulerUniformGrid_le_step
          (brownianAdaptedUniformGrid_mem_refinedCell hab m hn₀ i)).trans_lt hmD
    have hdist : dist (phaseEulerUniformGrid a b n (i/m))
        (phaseEulerUniformGrid a b m (i/n)) < d :=
      (dist_triangle_right _ _ z).trans_lt (by linarith)
    exact (hD _ hgn _ hgm hdist).le
  have hI := integral_brownianAdaptedUniformSum_difference_sq_le hNoise hF hBound hab hn₀ hm₀ hDiff
  have hSq : dist (V n) (V m)^2 ≤ η*(b-a) := by
    rw [dist_eq_norm, show V n - V m = ((hU n).sub (hU m)).toLp (U n - U m) from
      ((hU n).toLp_sub (hU m)).symm, sq_norm_toLp_real]
    exact hI
  exact lt_of_not_ge fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) (hSq.trans_lt hη')

/-- The full sequence of uniform predictable planar sums has an L²
limit represented by a function measurable in the raw terminal past. -/
theorem exists_brownianAdaptedUniformIntegral {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b)) :
    ∃ I : P.Sample → ℝ, @Measurable _ _ (noisePast P b) _ I ∧ MemLp I 2 P.law ∧
      Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a b n - I) 2 P.law)
        atTop (𝓝 0) := by
  let U := brownianAdaptedUniformSum P F a b
  let hU := brownianAdaptedUniformSum_memLp hNoise hF hBound hab
  let V (n : ℕ) : Lp ℝ 2 P.law := (hU n).toLp (U n)
  have hC : CauchySeq V := cauchySeq_brownianAdaptedUniformSum_toLp hNoise hF hBound hab hCont
  let L : Lp ℝ 2 P.law := limUnder atTop V
  have hV : Tendsto V atTop (𝓝 L) := hC.tendsto_limUnder
  have hL : MemLp (L : P.Sample → ℝ) 2 P.law := Lp.memLp L
  have hNorm : Tendsto (fun n ↦ eLpNorm (U n - (L : P.Sample → ℝ)) 2 P.law) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU L hL).mp (by simpa only [Lp.toLp_coeFn] using hV)
  have hProb : TendstoInMeasure P.law U atTop L :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hNorm
  obtain ⟨κ, _, hκ⟩ := hProb.exists_seq_tendsto_ae'
  let I (ω : P.Sample) := limUnder atTop fun n ↦ U (κ n) ω
  have hIL : I =ᵐ[P.law] fun ω ↦ L ω := hκ.mono fun ω hω ↦ hω.limUnder_eq
  have hIm : @Measurable _ _ (noisePast P b) _ I := by
    let : MeasurableSpace P.Sample := noisePast P b
    exact (StronglyMeasurable.limUnder (l := atTop) fun n ↦
      (measurable_brownianAdaptedUniformSum_past hF hab (κ n)).stronglyMeasurable).measurable
  refine ⟨I, hIm, MemLp.ae_eq hIL.symm hL, ?_⟩
  have hEq (n : ℕ) : eLpNorm (U n-I) 2 P.law = eLpNorm (U n-(L : P.Sample → ℝ)) 2 P.law := by
    apply eLpNorm_congr_ae
    filter_upwards [hIL] with ω hω
    simp only [Pi.sub_apply, hω]
  exact hNorm.congr (fun n ↦ (hEq n).symm)

end SineBetaMom

end
