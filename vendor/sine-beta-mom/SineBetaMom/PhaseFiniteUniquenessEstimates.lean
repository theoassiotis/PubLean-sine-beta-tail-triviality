module

public import SineBetaMom.PhaseNoiseIsometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Keep the sample, measure and driver, with a second phase process. -/
def phaseWithSameNoise (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ) : PhaseModel :=
  { P with phase := phase }

def phaseDifference (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (spectral t : ℝ) (ω : P.Sample) : ℝ :=
  P.phase spectral t ω - phase spectral t ω

noncomputable def phaseDriftDifference (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (β δ spectral a b : ℝ) (ω : P.Sample) : ℝ :=
  (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) -
    ∫ t in Icc a b, phaseDrift β δ spectral t (phase spectral t ω)

noncomputable def phaseNoiseDifference (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (spectral a b : ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  phaseNoiseSum P spectral a b n ω - phaseNoiseSum (phaseWithSameNoise P phase) spectral a b n ω

/-- Squaring a real integral over a finite measure bounds it by mass times
the integral of the square. -/
theorem sq_integral_le_mass_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (hgSq : Integrable (fun ω => g ω ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, g ω ^ 2 ∂μ := by
  let m := μ.real univ
  let I := ∫ ω, g ω ∂μ
  change I ^ 2 ≤ m * ∫ ω, g ω ^ 2 ∂μ
  have hM : 0 ≤ m := ENNReal.toReal_nonneg
  rcases hM.eq_or_lt with hm | hm
  · have hMass : μ univ = 0 := by
      have h := (ENNReal.toReal_eq_zero_iff (x := μ univ)).mp hm.symm
      exact h.resolve_right (measure_ne_top μ _)
    have hz : μ = 0 := Measure.measure_univ_eq_zero.mp hMass
    simp [I, m, hz]
  · have hPos : 0 ≤ ∫ ω, (m * g ω - I) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    let U (ω : Ω) := m ^ 2 * g ω ^ 2
    let V (ω : Ω) := (2 * m * I) * g ω
    have hU : Integrable U μ := hgSq.const_mul _
    have hV : Integrable V μ := hg.const_mul _
    have hExpand : (fun ω => (m * g ω - I) ^ 2) =
        fun ω => (U - V) ω + I ^ 2 := by funext ω; dsimp [U, V]; ring
    rw [hExpand, integral_add (hU.sub hV) (integrable_const _),
      show (∫ ω, (U - V) ω ∂μ) = _ from integral_sub hU hV] at hPos
    simp only [U, V, integral_const_mul, integral_const, smul_eq_mul] at hPos
    change 0 ≤ m ^ 2 * (∫ ω, g ω ^ 2 ∂μ) - (2 * m * I) * I + m * I ^ 2 at hPos
    have h := show 0 ≤ m * (m * (∫ ω, g ω ^ 2 ∂μ) - I ^ 2) by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hm)

/-- A jointly measurable version from measurability at each time and
almost-sure continuity on all times. -/
theorem exists_phaseTimeMeasurableVersion {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {β δ : ℝ} (hP : SolvesPhaseSDE P β δ) (spectral : ℝ) :
    ∃ u : ℝ → P.Sample → ℝ, Measurable (Function.uncurry u) ∧
      ∀ᵐ ω ∂P.law, ∀ t, u t ω = P.phase spectral t ω := by
  have hCont := (hP spectral).2.1.mono fun _ h => h.1
  obtain ⟨S, hS, hSm, hGood⟩ := hCont.exists_measurable_mem
  classical
  let u (t : ℝ) := S.piecewise (P.phase spectral t) (fun _ => 0)
  refine ⟨u, ?_, ?_⟩
  · apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      by_cases hω : ω ∈ S
      · simpa only [u, piecewise_eq_of_mem _ _ _ hω] using hGood ω hω
      · simp only [u, piecewise_eq_of_notMem _ _ _ hω, continuous_const]
    · intro t
      exact (((hP spectral).1 t).mono (noisePast_le_space hNoise t) le_rfl).piecewise
        hSm measurable_const
  · filter_upwards [hS] with ω hω t
    exact piecewise_eq_of_mem _ _ _ hω

theorem phaseDriftDifference_cancel {P : PhaseModel}
    (phase : ℝ → ℝ → P.Sample → ℝ) {β δ spectral a b : ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    phaseDriftDifference P phase β δ spectral a b =ᵐ[P.law] fun ω =>
      -δ * ∫ t in Icc a b, Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω) := by
  filter_upwards [(hP spectral).2.1, (hQ spectral).2.1] with ω hC hD
  have hc : Continuous (fun t => Real.sin (P.phase spectral t ω)) :=
    Real.continuous_sin.comp hC.1
  have hd : Continuous (fun t => Real.sin (phase spectral t ω)) :=
    Real.continuous_sin.comp hD.1
  let f (t : ℝ) := spectral * (β / 4) * Real.exp (β * t / 4)
  have hf : Continuous f := by unfold f; fun_prop
  have hI := hf.continuousOn.integrableOn_compact (μ := volume) (K := Icc a b) isCompact_Icc
  have hC' := hc.continuousOn.integrableOn_compact (μ := volume) (K := Icc a b) isCompact_Icc
  have hD' := hd.continuousOn.integrableOn_compact (μ := volume) (K := Icc a b) isCompact_Icc
  change (∫ t in Icc a b, f t - δ * Real.sin (P.phase spectral t ω)) -
    (∫ t in Icc a b, f t - δ * Real.sin (phase spectral t ω)) = _
  rw [integral_sub hI (hC'.const_mul δ), integral_sub hI (hD'.const_mul δ), integral_sub hC' hD']
  simp only [integral_const_mul]
  ring

theorem aemeasurable_phaseDriftDifference {P : PhaseModel}
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    AEMeasurable (phaseDriftDifference P phase β δ spectral a b) P.law :=
  (aemeasurable_phaseDrift_integral hNoise hP spectral a b).sub
    (aemeasurable_phaseDrift_integral (P := phaseWithSameNoise P phase) hNoise hQ spectral a b)

private theorem measureReal_Icc (a b : ℝ) (hab : a ≤ b) :
    (volume.restrict (Icc a b)).real univ = b - a := by
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem phaseDriftDifference_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    MemLp (phaseDriftDifference P phase β δ spectral a b) 2 P.law := by
  apply MemLp.of_bound (aemeasurable_phaseDriftDifference hNoise hP hQ).aestronglyMeasurable
    (‖δ‖ * (2 * (b - a)))
  filter_upwards [phaseDriftDifference_cancel phase hP hQ] with ω hw
  rw [hw, norm_mul, norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg δ)
  rw [← measureReal_Icc _ _ hab, measureReal_def, Measure.restrict_apply_univ]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t _
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by
    linarith [Real.abs_sin_le_one (P.phase spectral t ω), Real.abs_sin_le_one (phase spectral t ω)])

/-- The mean square of the drift difference is controlled by the integral
of the expected squared sine difference. -/
theorem setIntegral_phaseDriftDifference_sq_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b C : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hC : ∀ t ∈ Icc a b,
      (∫ ω, (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂P.law.restrict A) ≤ C) :
    (∫ ω, phaseDriftDifference P phase β δ spectral a b ω ^ 2 ∂P.law.restrict A) ≤ δ ^ 2 * (b - a) ^ 2 * C := by
  let μ := P.law.restrict A
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  have : IsFiniteMeasure ν := ⟨by
    rw [show ν = _ from rfl, Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨u, hu, huAE⟩ := exists_phaseTimeMeasurableVersion hNoise hP spectral
  obtain ⟨v, hv, hvAE⟩ :=
    exists_phaseTimeMeasurableVersion (P := phaseWithSameNoise P phase) hNoise hQ spectral
  let g (t : ℝ) (ω : P.Sample) := Real.sin (u t ω) - Real.sin (v t ω)
  have hg : Measurable (Function.uncurry g) :=
    (Real.continuous_sin.measurable.comp hu).sub (Real.continuous_sin.measurable.comp hv)
  have hBound (t : ℝ) (ω : P.Sample) : |g t ω| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (u t ω), Real.abs_sin_le_one (v t ω)])
  have hgω (ω : P.Sample) : Integrable (fun t => g t ω) ν :=
    Integrable.of_bound (hg.comp measurable_prodMk_right).aestronglyMeasurable 2
      (Eventually.of_forall fun t => hBound t ω)
  have hgSq (t : ℝ) (ω : P.Sample) : ‖g t ω ^ 2‖ ≤ 4 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (g t ω), hBound t ω, abs_nonneg (g t ω)]
  have hgSqω (ω : P.Sample) : Integrable (fun t => g t ω ^ 2) ν :=
    Integrable.of_bound ((hg.comp measurable_prodMk_right).pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun t => hgSq t ω)
  have hgSqp : Integrable (fun p : ℝ × P.Sample => g p.1 p.2 ^ 2) (ν.prod μ) :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable 4
      (Eventually.of_forall fun p => hgSq p.1 p.2)
  have hFubini :
      (∫ ω, ∫ t, g t ω ^ 2 ∂ν ∂μ) = ∫ t, ∫ ω, g t ω ^ 2 ∂μ ∂ν :=
    (integral_integral_swap hgSqp).symm
  have hRightInt : Integrable (fun ω => δ ^ 2 * ν.real univ * ∫ t, g t ω ^ 2 ∂ν) μ :=
    (hgSqp.swap.integral_prod_left).const_mul _
  have hLeftInt := (phaseDriftDifference_memLp hNoise hab hP hQ (spectral := spectral)).integrable_sq
      |>.mono_measure (show μ ≤ P.law from Measure.restrict_le_self)
  have hAE := ae_mono (show μ ≤ P.law from Measure.restrict_le_self)
  calc
    _ ≤ ∫ ω, δ ^ 2 * ν.real univ * ∫ t, g t ω ^ 2 ∂ν ∂μ := by
      apply integral_mono_ae hLeftInt hRightInt
      filter_upwards [hAE huAE, hAE hvAE, hAE (phaseDriftDifference_cancel phase hP hQ
        (β := β) (δ := δ) (spectral := spectral) (a := a) (b := b))] with ω hU hV hD
      change phaseDriftDifference P phase β δ spectral a b ω ^ 2 ≤ _
      rw [hD]
      have hInt : (∫ t in Icc a b, Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) =
          ∫ t, g t ω ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by simp only [g, hU t, hV t, phaseWithSameNoise]
      rw [hInt, mul_pow, neg_sq]
      exact (mul_le_mul_of_nonneg_left
        (sq_integral_le_mass_mul_integral_sq (μ := ν) (hgω ω) (hgSqω ω)) (sq_nonneg δ)).trans_eq
          (by ring)
    _ = δ ^ 2 * ν.real univ * (∫ t, ∫ ω, g t ω ^ 2 ∂μ ∂ν) := by
      rw [integral_const_mul, hFubini]
    _ ≤ δ ^ 2 * ν.real univ * ∫ _t : ℝ, C ∂ν := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg δ) ENNReal.toReal_nonneg)
      apply integral_mono_ae hgSqp.integral_prod_left (integrable_const C)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
      have hEq : (∫ ω, g t ω ^ 2 ∂μ) =
          ∫ ω, (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [hAE huAE, hAE hvAE] with ω hU hV
        simp only [g, hU t, hV t, phaseWithSameNoise]
      exact hEq.trans_le (hC t ht)
    _ = _ := by rw [integral_const, smul_eq_mul, show ν.real univ = b - a from measureReal_Icc a b hab]; ring

/-- The raw past grows as the end of the interval advances. -/
theorem monotone_noisePast (P : PhaseModel) : Monotone (noisePast P) := by
  intro s t hst
  unfold noisePast
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hbs => ?_
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le (hbs.trans hst) le_rfl)))

/-- Masking the adapted left sums by an event in the starting past preserves
predictability. Its restricted second moment has the same isometry bound. -/
theorem phaseNoiseDifference_memLp_and_setIntegral_sq_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b C : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A)
    (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Icc a b,
      (∫ ω in A, (Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)) ^ 2 +
        (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂P.law) ≤ C)
    (n : ℕ) :
    MemLp (phaseNoiseDifference P phase spectral a b n) 2 (P.law.restrict A) ∧
      (∫ ω in A, phaseNoiseDifference P phase spectral a b n ω ^ 2 ∂P.law) ≤ (b - a) * C := by
  classical
  let τ (i : ℕ) := a + (i : ℝ) * ((b - a) / (n : ℝ))
  let F₀ (i : ℕ) (ω : P.Sample) := Real.cos (P.phase spectral (τ i) ω) - Real.cos (phase spectral (τ i) ω)
  let H₀ (i : ℕ) (ω : P.Sample) := Real.sin (P.phase spectral (τ i) ω) - Real.sin (phase spectral (τ i) ω)
  let F (i : ℕ) := A.indicator (F₀ i)
  let H (i : ℕ) := A.indicator (H₀ i)
  let G (i : ℕ) (ω : P.Sample) := F i ω * (noiseIncrement P (τ i) (τ (i + 1)) ω).1 +
    H i ω * (noiseIncrement P (τ i) (τ (i + 1)) ω).2
  have hStep : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hτ : Monotone τ := fun i j hij =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hStep)
  have hτ₀ : τ 0 = a := by simp [τ]
  have hτn : τ n ≤ b := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa [τ] using hab
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      dsimp [τ]
      field_simp [hnR]
      ring_nf
      rfl
  have hτle (i : ℕ) : a ≤ τ i := hτ₀.ge.trans (hτ (Nat.zero_le i))
  have hALaw : MeasurableSet A := noisePast_le_space hNoise a A hA
  have hFp (i : ℕ) : @Measurable _ _ (noisePast P (τ i)) _ (F i) :=
    ((Real.continuous_cos.measurable.comp ((hP spectral).1 (τ i))).sub
      (Real.continuous_cos.measurable.comp ((hQ spectral).1 (τ i)))).indicator
        (monotone_noisePast P (hτle i) A hA)
  have hHp (i : ℕ) : @Measurable _ _ (noisePast P (τ i)) _ (H i) :=
    ((Real.continuous_sin.measurable.comp ((hP spectral).1 (τ i))).sub
      (Real.continuous_sin.measurable.comp ((hQ spectral).1 (τ i)))).indicator
        (monotone_noisePast P (hτle i) A hA)
  have hFLp (i : ℕ) : MemLp (F i) 2 P.law := by
    apply MemLp.of_bound (((hFp i).mono (noisePast_le_space hNoise (τ i)) le_rfl).aestronglyMeasurable) 2
    refine Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [show F i ω = F₀ i ω from indicator_of_mem hω _]
      exact (abs_sub _ _).trans (by
        linarith [Real.abs_cos_le_one (P.phase spectral (τ i) ω), Real.abs_cos_le_one (phase spectral (τ i) ω)])
    · simp [F, hω]
  have hHLp (i : ℕ) : MemLp (H i) 2 P.law := by
    apply MemLp.of_bound (((hHp i).mono (noisePast_le_space hNoise (τ i)) le_rfl).aestronglyMeasurable) 2
    refine Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ A
    · rw [show H i ω = H₀ i ω from indicator_of_mem hω _]
      exact (abs_sub _ _).trans (by
        linarith [Real.abs_sin_le_one (P.phase spectral (τ i) ω), Real.abs_sin_le_one (phase spectral (τ i) ω)])
    · simp [H, hω]
  let W := phaseNoiseDifference P phase spectral a b n
  let S (ω : P.Sample) := ∑ i ∈ Finset.range n, G i ω
  have hDiff : A.indicator W = S := by
    funext ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      unfold W phaseNoiseDifference phaseNoiseSum S
      dsimp only [phaseWithSameNoise, noiseIncrement]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [G, F, H, F₀, H₀, τ, noiseIncrement]
      rw [indicator_of_mem hω, indicator_of_mem hω]
      ring
    · simp [S, G, F, H, hω]
  have hSqInd (f : P.Sample → ℝ) :
      (fun ω => (A.indicator f ω) ^ 2) = A.indicator (fun ω => f ω ^ 2) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  have hFHSq (i : ℕ) :
      (fun ω => F i ω ^ 2 + H i ω ^ 2) =
        A.indicator (fun ω => F₀ i ω ^ 2 + H₀ i ω ^ 2) := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [F, H, hω]
  have hS : MemLp S 2 P.law :=
    memLp_finsetSum _ (fun i _ =>
      (adapted_noiseIncrement_sq hNoise (hτ (Nat.le_succ i)) (hFp i) (hHp i) (hFLp i) (hHLp i)).1)
  constructor
  · have hSW : S =ᵐ[P.law.restrict A] W := by
      filter_upwards [ae_restrict_mem (μ := P.law) hALaw] with ω hω
      rw [← hDiff, indicator_of_mem hω]
    exact MemLp.ae_eq hSW (hS.mono_measure Measure.restrict_le_self)
  · change (∫ ω in A, W ω ^ 2 ∂P.law) ≤ _
    rw [← integral_indicator hALaw, ← hSqInd W, hDiff,
      show (∫ ω, S ω ^ 2 ∂P.law) = _ from
        integral_adaptedNoiseSum_sq hNoise τ hτ n F H hFp hHp hFLp hHLp]
    calc
      _ ≤ ∑ i ∈ Finset.range n, (τ (i + 1) - τ i) * C := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hτ (Nat.le_succ i)))
        rw [hFHSq i, integral_indicator hALaw]
        exact hC (τ i) ⟨hτle i, (hτ (Finset.mem_range.mp hi).le).trans hτn⟩
      _ = (τ n - a) * C := by rw [← Finset.sum_mul, Finset.sum_range_sub, hτ₀]
      _ ≤ (b - a) * C := mul_le_mul_of_nonneg_right (sub_le_sub_right hτn _) hC0

end SineBetaMom

end
