module

public import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private noncomputable def phaseEquationResidual (P : PhaseModel) (β δ spectral a b : ℝ)
    (n : ℕ) (ω : P.Sample) : ℝ :=
  P.phase spectral b ω - P.phase spectral a ω -
    (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) -
    phaseNoiseSum P spectral a b n ω

private theorem aemeasurable_phaseEquationResidual {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    (hS : SolvesPhaseSDE P β δ) (n : ℕ) :
    AEMeasurable (phaseEquationResidual P β δ spectral a b n) P.law := by
  have hPhase (t : ℝ) : Measurable (P.phase spectral t) :=
    ((hS spectral).1 t).mono (noisePast_le_space hNoise t) le_rfl
  exact ((hPhase b).aemeasurable.sub (hPhase a).aemeasurable).sub
    (aemeasurable_phaseDrift_integral hNoise hS spectral a b) |>.sub
      (phaseNoiseSum_integrable_integral_eq_zero hNoise hS hab n (spectral := spectral)).1.aemeasurable

private theorem phaseEquationResidual_eventually_memLp_and_tendsto_sq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b : ℝ} (hab : a ≤ b) (hS : SolvesPhaseSDE P β δ) (A : Set P.Sample) :
    (∀ᶠ n in atTop, MemLp (phaseEquationResidual P β δ spectral a b n) 2 (P.law.restrict A)) ∧
      Tendsto (fun n => ∫ ω in A, phaseEquationResidual P β δ spectral a b n ω ^ 2 ∂P.law)
        atTop (𝓝 0) := by
  let E := phaseEquationResidual P β δ spectral a b
  let μ := P.law.restrict A
  have hμ : μ ≤ P.law := Measure.restrict_le_self
  have hBig : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂P.law) atTop (𝓝 0) :=
    (hS spectral).2.2 a b hab
  have hLin : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBig
      (fun _ => zero_le) (fun _ => lintegral_mono' hμ le_rfl)
  have hM (n : ℕ) := (aemeasurable_phaseEquationResidual hNoise hab hS n
    (spectral := spectral)).mono_measure hμ
  have hEventually : ∀ᶠ n in atTop, MemLp (E n) 2 μ :=
    (hLin.eventually_lt_const ENNReal.zero_lt_top).mono fun n hn => by
      refine (memLp_two_iff_integrable_sq (hM n).aestronglyMeasurable).mpr ⟨
        ((hM n).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (E n ω))]
      exact hn
  refine ⟨hEventually, ?_⟩
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLin
  change Tendsto (fun n => (∫⁻ ω, ENNReal.ofReal (E n ω ^ (2 : ℕ)) ∂μ).toReal) atTop
    (𝓝 (0 : ℝ≥0∞).toReal) at h
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards [hEventually] with n hn
  rw [← ofReal_integral_eq_lintegral_ofReal hn.integrable_sq (Eventually.of_forall fun ω => sq_nonneg (E n ω)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

private theorem integrable_sin_sub_sq {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral t : ℝ} {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    Integrable (fun ω => (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2) P.law := by
  have hA := ((hP spectral).1 t).mono (noisePast_le_space hNoise t) le_rfl
  have hB : Measurable (phase spectral t) :=
    ((hQ spectral).1 t).mono (noisePast_le_space hNoise t) le_rfl
  have hM := (Real.continuous_sin.measurable.comp hA).sub (Real.continuous_sin.measurable.comp hB)
  apply (MemLp.of_bound (p := 2) (μ := P.law) hM.aestronglyMeasurable 2 ?_).integrable_sq
  exact Eventually.of_forall fun ω => (abs_sub _ _).trans (by
    change |Real.sin (P.phase spectral t ω)| + |Real.sin (phase spectral t ω)| ≤ 2
    linarith [Real.abs_sin_le_one (P.phase spectral t ω), Real.abs_sin_le_one (phase spectral t ω)])

private theorem integrable_cos_sub_sq {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral t : ℝ} {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    Integrable (fun ω => (Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)) ^ 2) P.law := by
  have hA := ((hP spectral).1 t).mono (noisePast_le_space hNoise t) le_rfl
  have hB : Measurable (phase spectral t) :=
    ((hQ spectral).1 t).mono (noisePast_le_space hNoise t) le_rfl
  have hM := (Real.continuous_cos.measurable.comp hA).sub (Real.continuous_cos.measurable.comp hB)
  apply (MemLp.of_bound (p := 2) (μ := P.law) hM.aestronglyMeasurable 2 ?_).integrable_sq
  exact Eventually.of_forall fun ω => (abs_sub _ _).trans (by
    change |Real.cos (P.phase spectral t ω)| + |Real.cos (phase spectral t ω)| ≤ 2
    linarith [Real.abs_cos_le_one (P.phase spectral t ω), Real.abs_cos_le_one (phase spectral t ω)])

/-- The starting difference need only be square integrable on the event.
The event is known in the shared starting past. -/
theorem phaseDifference_memLp_and_setIntegral_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b C : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A)
    (hStart : MemLp (phaseDifference P phase spectral a) 2 (P.law.restrict A))
    (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Icc a b,
      (∫ ω in A, (Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)) ^ 2 +
        (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂P.law) ≤ C) :
    MemLp (phaseDifference P phase spectral b) 2 (P.law.restrict A) ∧
      (∫ ω in A, phaseDifference P phase spectral b ω ^ 2 ∂P.law) ≤
        5 * ((∫ ω in A, phaseDifference P phase spectral a ω ^ 2 ∂P.law) +
          (δ ^ 2 * (b - a) ^ 2 + (b - a)) * C) := by
  let μ := P.law.restrict A
  have hμ : μ ≤ P.law := Measure.restrict_le_self
  let D := phaseDriftDifference P phase β δ spectral a b
  let W := phaseNoiseDifference P phase spectral a b
  let U := phaseEquationResidual P β δ spectral a b
  let V (n : ℕ) (ω : P.Sample) : ℝ :=
    phaseEquationResidual (phaseWithSameNoise P phase) β δ spectral a b n ω
  let X := phaseDifference P phase spectral b
  let Y := phaseDifference P phase spectral a
  have hSin : ∀ t ∈ Icc a b,
      (∫ ω, (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂μ) ≤ C := by
    intro t ht
    have hs := (integrable_sin_sub_sq hNoise hP hQ (spectral := spectral) (t := t)).mono_measure hμ
    have hc := (integrable_cos_sub_sq hNoise hP hQ (spectral := spectral) (t := t)).mono_measure hμ
    exact (integral_mono hs (hc.add hs) (fun ω => by exact le_add_of_nonneg_left (sq_nonneg _))).trans
      (hC t ht)
  have hD : MemLp D 2 μ := (phaseDriftDifference_memLp hNoise hab hP hQ).mono_measure hμ
  have hDB : (∫ ω, D ω ^ 2 ∂μ) ≤ δ ^ 2 * (b - a) ^ 2 * C :=
    setIntegral_phaseDriftDifference_sq_le hNoise hab hP hQ hSin
  have hW (n : ℕ) : MemLp (W n) 2 μ ∧ (∫ ω, W n ω ^ 2 ∂μ) ≤ (b - a) * C :=
    phaseNoiseDifference_memLp_and_setIntegral_sq_le hNoise hab hP hQ hA hC0 hC n
  obtain ⟨hU, hUT⟩ := phaseEquationResidual_eventually_memLp_and_tendsto_sq hNoise hab hP
    (spectral := spectral) A
  let _ : IsProbabilityMeasure (phaseWithSameNoise P phase).law := ‹IsProbabilityMeasure P.law›
  obtain ⟨hV, hVT⟩ := phaseEquationResidual_eventually_memLp_and_tendsto_sq
    (P := phaseWithSameNoise P phase) hNoise hab hQ (spectral := spectral) A
  change ∀ᶠ n in atTop, MemLp (U n) 2 μ at hU
  change Tendsto (fun n => ∫ ω, U n ω ^ 2 ∂μ) atTop (𝓝 0) at hUT
  change ∀ᶠ n in atTop, MemLp (V n) 2 μ at hV
  change Tendsto (fun n => ∫ ω, V n ω ^ 2 ∂μ) atTop (𝓝 0) at hVT
  have hRep (n : ℕ) : X = Y + D + W n + U n - V n := by
    funext ω
    dsimp only [X, Y, D, W, U, V, phaseDifference, phaseNoiseDifference, phaseDriftDifference,
      phaseEquationResidual, phaseWithSameNoise, Pi.add_apply, Pi.sub_apply]
    ring
  obtain ⟨n, hnU, hnV⟩ := (hU.and hV).exists
  have hX : MemLp X 2 μ := by
    rw [hRep n]
    exact (((hStart.add hD).add (hW n).1).add hnU).sub hnV
  have hBound : ∀ᶠ n in atTop,
      (∫ ω, X ω ^ 2 ∂μ) ≤
        5 * ((∫ ω, Y ω ^ 2 ∂μ) + δ ^ 2 * (b - a) ^ 2 * C + (b - a) * C +
          (∫ ω, U n ω ^ 2 ∂μ) + (∫ ω, V n ω ^ 2 ∂μ)) := by
    filter_upwards [hU, hV] with n hu hv
    let y (ω : P.Sample) := Y ω ^ 2
    let d (ω : P.Sample) := D ω ^ 2
    let w (ω : P.Sample) := W n ω ^ 2
    let u (ω : P.Sample) := U n ω ^ 2
    let v (ω : P.Sample) := V n ω ^ 2
    have hiY : Integrable y μ := hStart.integrable_sq
    have hiD : Integrable d μ := hD.integrable_sq
    have hiW : Integrable w μ := (hW n).1.integrable_sq
    have hiU : Integrable u μ := hu.integrable_sq
    have hiV : Integrable v μ := hv.integrable_sq
    calc
      _ ≤ ∫ ω, 5 * (y + d + w + u + v) ω ∂μ := by
        apply integral_mono hX.integrable_sq (((((hiY.add hiD).add hiW).add hiU).add hiV).const_mul 5)
        intro ω
        rw [hRep n]
        have h := Multiset.sq_sum_le_card_mul_sum_sq
          (↑[Y ω, D ω, W n ω, U n ω, -V n ω] : Multiset ℝ)
        simpa [y, d, w, u, v, sub_eq_add_neg, add_assoc] using h
      _ = 5 * ((∫ ω, Y ω ^ 2 ∂μ) + (∫ ω, D ω ^ 2 ∂μ) + (∫ ω, W n ω ^ 2 ∂μ) +
          (∫ ω, U n ω ^ 2 ∂μ) + (∫ ω, V n ω ^ 2 ∂μ)) := by
        rw [integral_const_mul,
          show (∫ ω, (y + d + w + u + v) ω ∂μ) = _ from
            integral_add (((hiY.add hiD).add hiW).add hiU) hiV,
          show (∫ ω, (y + d + w + u) ω ∂μ) = _ from
            integral_add ((hiY.add hiD).add hiW) hiU,
          show (∫ ω, (y + d + w) ω ∂μ) = _ from integral_add (hiY.add hiD) hiW,
          show (∫ ω, (y + d) ω ∂μ) = _ from integral_add hiY hiD]
      _ ≤ _ := by
        gcongr
        exact (hW n).2
  have hT : Tendsto (fun n => 5 * ((∫ ω, Y ω ^ 2 ∂μ) + δ ^ 2 * (b - a) ^ 2 * C + (b - a) * C +
      (∫ ω, U n ω ^ 2 ∂μ) + (∫ ω, V n ω ^ 2 ∂μ))) atTop
      (𝓝 (5 * ((∫ ω, Y ω ^ 2 ∂μ) + δ ^ 2 * (b - a) ^ 2 * C + (b - a) * C))) := by
    simpa only [add_zero] using tendsto_const_nhds.mul ((tendsto_const_nhds.add hUT).add hVT)
  exact ⟨hX, (ge_of_tendsto hT hBound).trans_eq (by ring)⟩

private theorem phaseStabilityFactor_mono (δ : ℝ) :
    MonotoneOn (fun L : ℝ => δ ^ 2 * L ^ 2 + L) (Ici 0) := by
  intro L hL U hU hLU
  change 0 ≤ L at hL
  change 0 ≤ U at hU
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLU 2) (sq_nonneg δ)) hLU

private theorem phaseCoefficientSquares_integrable {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral t : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    (A : Set P.Sample) :
    Integrable (fun ω => (Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)) ^ 2 +
      (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2) (P.law.restrict A) :=
  ((integrable_cos_sub_sq hNoise hP hQ).add (integrable_sin_sub_sq hNoise hP hQ)).mono_measure
    Measure.restrict_le_self

private theorem phaseCoefficientSquares_setIntegral_le_eight {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral t : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    (A : Set P.Sample) :
    (∫ ω in A, (Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)) ^ 2 +
      (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂P.law) ≤ 8 := by
  calc
    _ ≤ ∫ _ω in A, (8 : ℝ) ∂P.law := by
      apply integral_mono (phaseCoefficientSquares_integrable hNoise hP hQ A) (integrable_const 8)
      intro ω
      have hSin : |Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [Real.abs_sin_le_one (P.phase spectral t ω), Real.abs_sin_le_one (phase spectral t ω)])
      have hCos : |Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)| ≤ 2 :=
        (abs_sub _ _).trans (by
          linarith [Real.abs_cos_le_one (P.phase spectral t ω), Real.abs_cos_le_one (phase spectral t ω)])
      have hSinSq := sq_le_sq.mpr (hSin.trans (le_abs_self (2 : ℝ)))
      have hCosSq := sq_le_sq.mpr (hCos.trans (le_abs_self (2 : ℝ)))
      linarith
    _ ≤ _ := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by norm_num) measureReal_le_one

/-- Stability over a short interval for an event in the starting past. The
starting difference is in L² on that event. -/
theorem phaseDifference_short_interval_memLp_and_setIntegral_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b : ℝ} (hab : a ≤ b)
    (hShort : 10 * (δ ^ 2 * (b - a) ^ 2 + (b - a)) ≤ 1 / 2)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A)
    (hStart : MemLp (phaseDifference P phase spectral a) 2 (P.law.restrict A)) :
    MemLp (phaseDifference P phase spectral b) 2 (P.law.restrict A) ∧
      (∫ ω in A, phaseDifference P phase spectral b ω ^ 2 ∂P.law) ≤
        10 * (∫ ω in A, phaseDifference P phase spectral a ω ^ 2 ∂P.law) := by
  let μ := P.law.restrict A
  let q (t : ℝ) := ∫ ω, phaseDifference P phase spectral t ω ^ 2 ∂μ
  let K := δ ^ 2 * (b - a) ^ 2 + (b - a)
  have hFactor {t : ℝ} (ht : t ∈ Icc a b) : δ ^ 2 * (t - a) ^ 2 + (t - a) ≤ K :=
    phaseStabilityFactor_mono δ (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab) (sub_le_sub_right ht.2 _)
  have hCoarse (t : ℝ) (ht : t ∈ Icc a b) :
      MemLp (phaseDifference P phase spectral t) 2 μ ∧ q t ≤ 5 * (q a + K * 8) := by
    obtain ⟨hLp, hQ'⟩ := phaseDifference_memLp_and_setIntegral_sq_le hNoise ht.1 hP hQ hA
      hStart (C := 8) (by norm_num) fun s _ =>
        phaseCoefficientSquares_setIntegral_le_eight hNoise hP hQ A (spectral := spectral) (t := s)
    refine ⟨hLp, hQ'.trans ?_⟩
    change 5 * (q a + (δ ^ 2 * (t - a) ^ 2 + (t - a)) * 8) ≤ 5 * (q a + K * 8)
    gcongr
    exact hFactor ht
  let M := sSup (q '' Icc a b)
  have hBdd : BddAbove (q '' Icc a b) := ⟨5 * (q a + K * 8), by
    rintro _ ⟨t, ht, rfl⟩
    exact (hCoarse t ht).2⟩
  have hQle (t : ℝ) (ht : t ∈ Icc a b) : q t ≤ M := le_csSup hBdd (mem_image_of_mem q ht)
  have hNE : (q '' Icc a b).Nonempty := ⟨q a, mem_image_of_mem q ⟨le_rfl, hab⟩⟩
  have hM : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hQle a ⟨le_rfl, hab⟩)
  have hCoeff (t : ℝ) (ht : t ∈ Icc a b) :
      (∫ ω in A, (Real.cos (P.phase spectral t ω) - Real.cos (phase spectral t ω)) ^ 2 +
        (Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)) ^ 2 ∂P.law) ≤ 2 * M := by
    calc
      _ ≤ ∫ ω, 2 * phaseDifference P phase spectral t ω ^ 2 ∂μ := by
        apply integral_mono (phaseCoefficientSquares_integrable hNoise hP hQ A)
          ((hCoarse t ht).1.integrable_sq.const_mul 2)
        intro ω
        have hCos := sq_le_sq.mpr (Real.abs_cos_sub_cos_le (P.phase spectral t ω) (phase spectral t ω))
        have hSin := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (P.phase spectral t ω) (phase spectral t ω))
        change _ ≤ 2 * (P.phase spectral t ω - phase spectral t ω) ^ 2
        linarith
      _ = 2 * q t := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hQle t ht) (by norm_num)
  have hContract : M ≤ 5 * q a + (10 * K) * M := by
    refine csSup_le hNE ?_
    rintro _ ⟨t, ht, rfl⟩
    have hBound := (phaseDifference_memLp_and_setIntegral_sq_le hNoise ht.1 hP hQ hA hStart
      (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hM) (fun s hs => hCoeff s ⟨hs.1, hs.2.trans ht.2⟩)).2
    refine hBound.trans ?_
    calc
      _ ≤ 5 * (q a + K * (2 * M)) := by
        change 5 * (q a + (δ ^ 2 * (t - a) ^ 2 + (t - a)) * (2 * M)) ≤ _
        gcongr
        exact hFactor ht
      _ = _ := by ring
  have hHalf : (10 * K) * M ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hShort hM
  exact ⟨(hCoarse b ⟨hab, le_rfl⟩).1, (hQle b ⟨hab, le_rfl⟩).trans (by linarith)⟩

noncomputable def phaseStabilityStep (δ : ℝ) : ℝ := (20 * (1 + δ ^ 2))⁻¹

private theorem phaseStabilityStep_pos (δ : ℝ) : 0 < phaseStabilityStep δ := by
  unfold phaseStabilityStep
  positivity

/-- An L² stability constant depending only on the drift parameter and an
upper bound for the elapsed time. -/
noncomputable def phaseStabilityConstant (δ T : ℝ) : ℝ :=
  (10 : ℝ) ^ ⌈T / phaseStabilityStep δ⌉₊

theorem one_le_phaseStabilityConstant (δ T : ℝ) : 1 ≤ phaseStabilityConstant δ T :=
  one_le_pow₀ (by norm_num)

private theorem short_phaseStabilityStep (δ : ℝ) :
    10 * (δ ^ 2 * (phaseStabilityStep δ) ^ 2 + phaseStabilityStep δ) ≤ 1 / 2 := by
  let h := phaseStabilityStep δ
  have hp : 0 < h := phaseStabilityStep_pos δ
  have h1 : h ≤ 1 := by
    unfold h phaseStabilityStep
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg δ])
  have hInv : (20 * (1 + δ ^ 2)) * h = 1 := by
    unfold h phaseStabilityStep
    exact mul_inv_cancel₀ (by positivity)
  change 10 * (δ ^ 2 * h ^ 2 + h) ≤ 1 / 2
  calc
    _ ≤ 10 * (δ ^ 2 * h + h) := by
      gcongr
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h1 hp.le
    _ = _ := by linarith only [hInv]

/-- Two solutions driven by the same Brownian noise have a finite-interval
mean-square stability bound on any event known at the start of the
interval. The starting difference is required to be in L² on that event. -/
theorem phaseDifference_bounded_interval_memLp_and_setIntegral_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b T : ℝ} (hab : a ≤ b) (hLength : b - a ≤ T)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A)
    (hStart : MemLp (phaseDifference P phase spectral a) 2 (P.law.restrict A)) :
    MemLp (phaseDifference P phase spectral b) 2 (P.law.restrict A) ∧
      (∫ ω in A, phaseDifference P phase spectral b ω ^ 2 ∂P.law) ≤
        phaseStabilityConstant δ T * (∫ ω in A, phaseDifference P phase spectral a ω ^ 2 ∂P.law) := by
  let h := phaseStabilityStep δ
  have hp : 0 < h := phaseStabilityStep_pos δ
  let q (t : ℝ) := ∫ ω in A, phaseDifference P phase spectral t ω ^ 2 ∂P.law
  have hQ0 : 0 ≤ q a := integral_nonneg fun _ => sq_nonneg _
  have hGrid (n : ℕ) (t : ℝ) (ht : a ≤ t) (hnt : t ≤ a + (n : ℝ) * h) :
      MemLp (phaseDifference P phase spectral t) 2 (P.law.restrict A) ∧
        q t ≤ (10 : ℝ) ^ n * q a := by
    induction n generalizing t with
    | zero =>
      have htA : t = a := le_antisymm (by simpa using hnt) ht
      subst t
      exact ⟨hStart, by simp⟩
    | succ n ih =>
      let c := a + (n : ℝ) * h
      have hAc : a ≤ c := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)
      by_cases htc : t ≤ c
      · obtain ⟨hLp, hBound⟩ := ih t ht htc
        exact ⟨hLp, hBound.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hQ0)⟩
      · have hct : c ≤ t := (lt_of_not_ge htc).le
        have htcH : t - c ≤ h := by
          have hCe : a + ((n + 1 : ℕ) : ℝ) * h = c + h := by
            simp only [c, Nat.cast_succ]
            ring
          rw [hCe] at hnt
          linarith
        have hSmall : 10 * (δ ^ 2 * (t - c) ^ 2 + (t - c)) ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left
            (phaseStabilityFactor_mono δ (sub_nonneg.mpr hct) hp.le htcH) (by norm_num)).trans
              (short_phaseStabilityStep δ)
        obtain ⟨hCLp, hCBound⟩ := ih c hAc le_rfl
        have hCA := monotone_noisePast P hAc A hA
        obtain ⟨hTLp, hTBound⟩ := phaseDifference_short_interval_memLp_and_setIntegral_sq_le
          hNoise hct hSmall hP hQ hCA hCLp
        refine ⟨hTLp, hTBound.trans ?_⟩
        change 10 * q c ≤ (10 : ℝ) ^ (n + 1) * q a
        exact (mul_le_mul_of_nonneg_left hCBound (by norm_num)).trans_eq (by rw [pow_succ]; ring)
  let n := ⌈T / h⌉₊
  have hCeil : T ≤ (n : ℝ) * h := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hb : b ≤ a + (n : ℝ) * h := by linarith [hLength.trans hCeil]
  exact hGrid n b hab hb

/-- If the starting paths differ by at most ε on the adapted event, the
second-moment estimate is proportional to that event's probability. -/
theorem phaseDifference_setIntegral_sq_le_of_bounded_start {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b T ε : ℝ} (hab : a ≤ b) (hLength : b - a ≤ T)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A)
    (hStart : ∀ᵐ ω ∂P.law.restrict A, |phaseDifference P phase spectral a ω| ≤ ε) :
    MemLp (phaseDifference P phase spectral b) 2 (P.law.restrict A) ∧
      (∫ ω in A, phaseDifference P phase spectral b ω ^ 2 ∂P.law) ≤
        phaseStabilityConstant δ T * (P.law.real A * ε ^ 2) := by
  have hMa : Measurable (P.phase spectral a) :=
    ((hP spectral).1 a).mono (noisePast_le_space hNoise a) le_rfl
  have hMb : Measurable (phase spectral a) :=
    ((hQ spectral).1 a).mono (noisePast_le_space hNoise a) le_rfl
  have hMLp : MemLp (phaseDifference P phase spectral a) 2 (P.law.restrict A) :=
    MemLp.of_bound (hMa.sub hMb).aestronglyMeasurable ε hStart
  obtain ⟨hLp, hBound⟩ := phaseDifference_bounded_interval_memLp_and_setIntegral_sq_le
    hNoise hab hLength hP hQ hA hMLp
  refine ⟨hLp, hBound.trans (mul_le_mul_of_nonneg_left ?_ ((zero_le_one' ℝ).trans
    (one_le_phaseStabilityConstant δ T)))⟩
  calc
    _ ≤ ∫ _ω in A, ε ^ 2 ∂P.law :=
      integral_mono_ae hMLp.integrable_sq (integrable_const _) (hStart.mono fun ω hω =>
        sq_le_sq.mpr (hω.trans (le_abs_self ε)))
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- Equality at one deterministic time implies equality at every later
deterministic time when the noise is shared. -/
theorem ae_phase_eq_at_of_same_noise_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    (hStart : ∀ᵐ ω ∂P.law, P.phase spectral a ω = phase spectral a ω) :
    ∀ᵐ ω ∂P.law, P.phase spectral b ω = phase spectral b ω := by
  have hStart' : ∀ᵐ ω ∂P.law.restrict univ, |phaseDifference P phase spectral a ω| ≤ 0 := by
    rw [Measure.restrict_univ]
    filter_upwards [hStart] with ω hω
    simp [phaseDifference, hω]
  obtain ⟨hLp, hB⟩ := phaseDifference_setIntegral_sq_le_of_bounded_start
    hNoise hab (T := b - a) le_rfl hP hQ MeasurableSet.univ hStart'
  rw [Measure.restrict_univ] at hLp
  simp only [Measure.restrict_univ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hB
  have hI0 : (∫ ω, phaseDifference P phase spectral b ω ^ 2 ∂P.law) = 0 :=
    le_antisymm hB (integral_nonneg fun _ => sq_nonneg _)
  have hAE := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hLp.integrable_sq).mp hI0
  filter_upwards [hAE] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- The two continuous phase paths agree simultaneously for all later times. -/
theorem ae_phase_eq_of_same_noise_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    (hStart : ∀ᵐ ω ∂P.law, P.phase spectral a ω = phase spectral a ω) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, a ≤ t → P.phase spectral t ω = phase spectral t ω := by
  have hRat : ∀ᵐ ω ∂P.law, ∀ q : ℚ, a ≤ (q : ℝ) →
      P.phase spectral q ω = phase spectral q ω := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : a ≤ (q : ℝ)
    · exact (ae_phase_eq_at_of_same_noise_start hNoise hq hP hQ hStart).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hRat, hStart, (hP spectral).2.1, (hQ spectral).2.1] with ω hQrat hA hCP hCQ t hAt
  rcases hAt.eq_or_lt with rfl | hAt
  · exact hA
  · by_contra hne
    have hClosed : IsClosed {s : ℝ | P.phase spectral s ω = phase spectral s ω} :=
      isClosed_eq hCP.1 hCQ.1
    have hOpen : IsOpen ({s : ℝ | P.phase spectral s ω = phase spectral s ω}ᶜ ∩ Ioi a) :=
      hClosed.isOpen_compl.inter isOpen_Ioi
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds ⟨hne, hAt⟩)
    obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    have hqBall : (q : ℝ) ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqL)]
      linarith
    have hq := hBall hqBall
    exact hq.1 (hQrat q (hAt.trans hqL).le)

/-- Pathwise uniqueness on a specified compact interval. -/
theorem ae_phase_eq_on_Icc_of_same_noise_start {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    (hStart : ∀ᵐ ω ∂P.law, P.phase spectral a ω = phase spectral a ω) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, P.phase spectral t ω = phase spectral t ω :=
  (ae_phase_eq_of_same_noise_start hNoise hP hQ hStart).mono fun _ h t ht => h t ht.1

end SineBetaMom

end
