module

public import SineBetaMom.PhaseFiniteUniquenessEstimates

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- The centered phase sums can be tested against a bounded random variable
known at the start of the interval. -/
theorem integral_weighted_phaseNoiseSum_eq_zero {P : PhaseModel} {β δ spectral : ℝ}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) {W : P.Sample → ℝ}
    (hW : @Measurable _ _ (noisePast P a) _ W) (hBound : ∀ ω, |W ω| ≤ 1) :
    (∫ ω, W ω * phaseNoiseSum P spectral a b n ω ∂P.law) = 0 := by
  let t (i : ℕ) := a + (i : ℝ) * ((b - a) / (n : ℝ))
  let c (i : ℕ) (ω : P.Sample) := W ω * (Real.cos (P.phase spectral (t i) ω) - 1)
  let s (i : ℕ) (ω : P.Sample) := W ω * Real.sin (P.phase spectral (t i) ω)
  let D (i : ℕ) (ω : P.Sample) := c i ω * (noiseIncrement P (t i) (t (i+1)) ω).1 +
    s i ω * (noiseIncrement P (t i) (t (i+1)) ω).2
  have hStep : 0 ≤ (b-a)/(n:ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hEach (i : ℕ) : Integrable (D i) P.law ∧ (∫ ω, D i ω ∂P.law) = 0 := by
    have hOrdered : t i ≤ t (i+1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hStep)
    have ha : a ≤ t i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hStep)
    have hW' := hW.mono (monotone_noisePast P ha) le_rfl
    have hP := (hSDE spectral).1 (t i)
    have hc : @Measurable _ _ (noisePast P (t i)) _ (c i) :=
      hW'.mul ((Real.continuous_cos.measurable.comp hP).sub_const 1)
    have hs : @Measurable _ _ (noisePast P (t i)) _ (s i) :=
      hW'.mul (Real.continuous_sin.measurable.comp hP)
    have hcInt : Integrable (c i) P.law :=
      Integrable.of_bound ((hc.mono (noisePast_le_space hNoise (t i)) le_rfl).aestronglyMeasurable) 2
        (Eventually.of_forall fun ω => by
          change |W ω * (Real.cos (P.phase spectral (t i) ω) - 1)| ≤ 2
          rw [abs_mul]
          have h := abs_sub (Real.cos (P.phase spectral (t i) ω)) 1
          rw [abs_one] at h
          exact (mul_le_of_le_one_left (abs_nonneg _) (hBound ω)).trans
            (h.trans (by linarith [Real.abs_cos_le_one (P.phase spectral (t i) ω)])))
    have hsInt : Integrable (s i) P.law :=
      Integrable.of_bound ((hs.mono (noisePast_le_space hNoise (t i)) le_rfl).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω => by
          change |W ω * Real.sin (P.phase spectral (t i) ω)| ≤ 1
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hBound ω)).trans (Real.abs_sin_le_one _))
    have hC := (adapted_mul_noiseIncrement hNoise hOrdered hc hcInt).1
    have hS := (adapted_mul_noiseIncrement hNoise hOrdered hs hsInt).2
    refine ⟨hC.1.add hS.1, ?_⟩
    rw [show D i = _ from rfl, integral_add hC.1 hS.1, hC.2, hS.2, add_zero]
  have hSum (ω : P.Sample) : W ω * phaseNoiseSum P spectral a b n ω =
      ∑ i ∈ Finset.range n, D i ω := by
    unfold phaseNoiseSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [D, c, s, t]
    ring
  simp_rw [hSum]
  rw [integral_finsetSum _ (fun i _ => (hEach i).1)]
  simp only [(hEach _).2, Finset.sum_const_zero]

/-- The exact phase contract identifies the mean increment against every
bounded raw-past multiplier. Endpoint levels can have arbitrary moments. -/
theorem integral_weighted_phaseIncrement_eq {P : PhaseModel} {β δ spectral : ℝ}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (hSDE : SolvesPhaseSDE P β δ)
    {a b : ℝ} (hab : a ≤ b) {W : P.Sample → ℝ}
    (hW : @Measurable _ _ (noisePast P a) _ W) (hBound : ∀ ω, |W ω| ≤ 1) :
    Integrable (fun ω => ∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) P.law ∧
      (∫ ω, W ω * (P.phase spectral b ω - P.phase spectral a ω) ∂P.law) =
        ∫ ω, W ω * (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) ∂P.law := by
  let X (ω : P.Sample) := P.phase spectral b ω - P.phase spectral a ω
  let D (ω : P.Sample) := ∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)
  let B (n : ℕ) := phaseNoiseSum P spectral a b n
  let E (n : ℕ) (ω : P.Sample) := X ω - D ω - B n ω
  have hMeasW : Measurable W := hW.mono (noisePast_le_space hNoise a) le_rfl
  have hBound' : ∀ᵐ ω ∂P.law, ‖W ω‖ ≤ 1 := Eventually.of_forall hBound
  have hIntX : Integrable X P.law :=
    (phaseIncrement_integrable_integral_eq (spectral := spectral) hNoise hSDE hab).1
  have hIntB (n : ℕ) : Integrable (B n) P.law :=
    (phaseNoiseSum_integrable_integral_eq_zero hNoise hSDE hab n (spectral := spectral)).1
  have hMeasE (n : ℕ) : AEStronglyMeasurable (E n) P.law :=
    (hIntX.aestronglyMeasurable.sub
      (aemeasurable_phaseDrift_integral hNoise hSDE spectral a b).aestronglyMeasurable).sub
      (hIntB n).aestronglyMeasurable
  have hResidual : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂P.law) atTop (𝓝 0) :=
    (hSDE spectral).2.2 a b hab
  have hL2 : Tendsto (fun n => eLpNorm (E n) 2 P.law) atTop (𝓝 0) := by
    have hEq (n : ℕ) : eLpNorm (E n) 2 P.law =
        (∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂P.law) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) (hMeasE n), eLpNorm'_eq_lintegral_enorm]
      norm_num only [ENNReal.toReal_ofNat]
      congr 2
      funext ω
      rw [Real.enorm_eq_ofReal_abs]
      have hPow := ENNReal.rpow_natCast (ENNReal.ofReal |E n ω|) 2
      simp only [Nat.cast_ofNat] at hPow
      rw [hPow, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    simp_rw [hEq]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
      ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hResidual
  have hIntE : ∀ᶠ n in atTop, Integrable (E n) P.law :=
    (hL2.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 1)).mono fun n hn => by
      have hMem : MemLp (E n) 2 P.law := memLp_iff.mpr (hn.trans ENNReal.one_lt_top)
      exact hMem.integrable (by norm_num)
  obtain ⟨n, hn⟩ := hIntE.exists
  have hIntD : Integrable D P.law := by
    have hEq : D = X - B n - E n := by funext ω; dsimp [E]; ring
    rw [hEq]
    exact (hIntX.sub (hIntB n)).sub hn
  have hBoundI : ∀ᶠ n in atTop,
      ‖(∫ ω, (W * X) ω ∂P.law) - ∫ ω, (W * D) ω ∂P.law‖ₑ ≤ eLpNorm (E n) 2 P.law := by
    filter_upwards [hIntE] with n _
    have hCalc : (∫ ω, (W * E n) ω ∂P.law) =
        (∫ ω, (W * X) ω ∂P.law) - ∫ ω, (W * D) ω ∂P.law := by
      have hEq : W * E n = W * X - W * D - W * B n := by funext ω; dsimp [E]; ring
      have hWX := hIntX.bdd_mul hMeasW.aestronglyMeasurable hBound'
      have hWD := hIntD.bdd_mul hMeasW.aestronglyMeasurable hBound'
      have hWB := (hIntB n).bdd_mul hMeasW.aestronglyMeasurable hBound'
      rw [hEq]
      change (∫ ω, ((fun x => W x * X x) - (fun x => W x * D x)) ω -
        W ω * B n ω ∂P.law) =
        (∫ ω, W ω * X ω ∂P.law) - ∫ ω, W ω * D ω ∂P.law
      rw [integral_sub (hWX.sub hWD) hWB]
      simp only [Pi.sub_apply]
      rw [integral_sub hWX hWD]
      have h := integral_weighted_phaseNoiseSum_eq_zero (spectral := spectral)
        hNoise hSDE hab n hW hBound
      exact sub_eq_self.mpr h
    rw [← hCalc]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (g := fun ω => ‖E n ω‖ₑ) fun ω => ?_).trans ?_)
    · change ‖W ω * E n ω‖ₑ ≤ ‖E n ω‖ₑ
      simp only [Real.enorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hBound ω)
    · rw [← eLpNorm_one_eq_lintegral_enorm (hMeasE n)]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  exact ⟨hIntD, sub_eq_zero.mp (enorm_eq_zero.mp (nonpos_iff_eq_zero.mp (ge_of_tendsto hL2 hBoundI)))⟩

end SineBetaMom

end
