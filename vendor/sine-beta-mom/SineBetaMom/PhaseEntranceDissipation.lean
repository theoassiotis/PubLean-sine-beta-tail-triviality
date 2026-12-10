module

public import SineBetaMom.PhaseEntranceIncrements
public import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

noncomputable def phaseSineDifference (P : PhaseModel)
    (phase : ℝ → ℝ → P.Sample → ℝ) (spectral t : ℝ) (ω : P.Sample) : ℝ :=
  Real.sin (P.phase spectral t ω) - Real.sin (phase spectral t ω)

theorem abs_phaseSineDifference_le (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (spectral t : ℝ) (ω : P.Sample) :
    |phaseSineDifference P phase spectral t ω| ≤ 2 := by
  unfold phaseSineDifference
  exact (abs_sub _ _).trans (by
    linarith [Real.abs_sin_le_one (P.phase spectral t ω), Real.abs_sin_le_one (phase spectral t ω)])

theorem measurable_phaseDifference {P : PhaseModel} {β δ spectral t : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    @Measurable _ _ (noisePast P t) _ (phaseDifference P phase spectral t) :=
  ((hP spectral).1 t).sub ((hQ spectral).1 t)

theorem measurable_phaseSineDifference {P : PhaseModel} {β δ spectral t : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    @Measurable _ _ (noisePast P t) _ (phaseSineDifference P phase spectral t) :=
  (Real.continuous_sin.measurable.comp ((hP spectral).1 t)).sub
    (Real.continuous_sin.measurable.comp ((hQ spectral).1 t))

theorem integrable_phaseDifference_increment {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    Integrable (fun ω => phaseDifference P phase spectral b ω -
      phaseDifference P phase spectral a ω) P.law := by
  have hA := (phaseIncrement_integrable_integral_eq (spectral := spectral) hNoise hP hab).1
  let : IsProbabilityMeasure (phaseWithSameNoise P phase).law := ‹IsProbabilityMeasure P.law›
  have hB := (phaseIncrement_integrable_integral_eq (P := phaseWithSameNoise P phase)
    (spectral := spectral) hNoise hQ hab).1
  apply (hA.sub hB).congr
  apply Eventually.of_forall
  intro ω
  simp only [phaseWithSameNoise, phaseDifference, Pi.sub_apply]
  ring

theorem exists_phaseSineDifference_measurableVersion {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {phase : ℝ → ℝ → P.Sample → ℝ}
    (hP : SolvesPhaseSDE P β δ) (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    ∃ u : ℝ → P.Sample → ℝ, Measurable (Function.uncurry u) ∧ (∀ t ω, |u t ω| ≤ 2) ∧
      ∀ᵐ ω ∂P.law, ∀ t, u t ω = phaseSineDifference P phase spectral t ω := by
  obtain ⟨p, hp, hpEq⟩ := exists_phaseTimeMeasurableVersion hNoise hP spectral
  obtain ⟨q, hq, hqEq⟩ := exists_phaseTimeMeasurableVersion (P := phaseWithSameNoise P phase)
    hNoise hQ spectral
  refine ⟨fun t ω => Real.sin (p t ω) - Real.sin (q t ω),
    (Real.continuous_sin.measurable.comp hp).sub (Real.continuous_sin.measurable.comp hq), ?_, ?_⟩
  · intro t ω
    exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (p t ω), Real.abs_sin_le_one (q t ω)])
  · filter_upwards [hpEq, hqEq] with ω hpω hqω t
    rw [hpω t, hqω t]
    rfl

/-- The conditional mean of the difference of two same-driver increments.
The deterministic spectral drift cancels. -/
theorem integral_weighted_phaseDifference_increment_eq {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {W : P.Sample → ℝ} (hW : @Measurable _ _ (noisePast P a) _ W)
    (hBound : ∀ ω, |W ω| ≤ 1) :
    (∫ ω, W ω * (phaseDifference P phase spectral b ω -
      phaseDifference P phase spectral a ω) ∂P.law) =
      -δ * ∫ t in Icc a b, (∫ ω, W ω * phaseSineDifference P phase spectral t ω ∂P.law) := by
  let X (ω : P.Sample) := P.phase spectral b ω - P.phase spectral a ω
  let Y (ω : P.Sample) := phase spectral b ω - phase spectral a ω
  let A (ω : P.Sample) := ∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)
  let B (ω : P.Sample) := ∫ t in Icc a b, phaseDrift β δ spectral t (phase spectral t ω)
  have hMeasW := hW.mono (noisePast_le_space hNoise a) le_rfl
  have hBound' : ∀ᵐ ω ∂P.law, ‖W ω‖ ≤ 1 := Eventually.of_forall hBound
  have hPX := phaseIncrement_integrable_integral_eq (spectral := spectral) hNoise hP hab
  let : IsProbabilityMeasure (phaseWithSameNoise P phase).law := ‹IsProbabilityMeasure P.law›
  have hQY := phaseIncrement_integrable_integral_eq (P := phaseWithSameNoise P phase)
    (spectral := spectral) hNoise hQ hab
  have hWX : Integrable (fun ω => W ω * X ω) P.law :=
    hPX.1.bdd_mul hMeasW.aestronglyMeasurable hBound'
  have hWY : Integrable (fun ω => W ω * Y ω) P.law :=
    hQY.1.bdd_mul hMeasW.aestronglyMeasurable hBound'
  have hPW := integral_weighted_phaseIncrement_eq (spectral := spectral)
    hNoise hP hab hW hBound
  have hQW := integral_weighted_phaseIncrement_eq (P := phaseWithSameNoise P phase)
    (spectral := spectral) hNoise hQ hab hW hBound
  have hWA : Integrable (fun ω => W ω * A ω) P.law :=
    hPW.1.bdd_mul hMeasW.aestronglyMeasurable hBound'
  have hWB : Integrable (fun ω => W ω * B ω) P.law :=
    hQW.1.bdd_mul hMeasW.aestronglyMeasurable hBound'
  obtain ⟨u, hu, hub, hue⟩ := exists_phaseSineDifference_measurableVersion hNoise hP hQ
    (spectral := spectral)
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  have hFub : Integrable (Function.uncurry fun ω t => W ω * u t ω) (P.law.prod μ) := by
    let : IsFiniteMeasure μ := ⟨by
      rw [show μ = volume.restrict (Icc a b) from rfl, Measure.restrict_apply_univ]
      exact isCompact_Icc.measure_lt_top⟩
    have hM : Measurable (fun z : P.Sample × ℝ => W z.1 * u z.2 z.1) :=
      (hMeasW.comp measurable_fst).mul (hu.comp measurable_swap)
    apply Integrable.of_bound hM.aestronglyMeasurable 2
    apply Eventually.of_forall
    rintro ⟨ω,t⟩
    simp only [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hBound ω)).trans (hub t ω)
  calc
    _ = (∫ ω, W ω * X ω ∂P.law) - ∫ ω, W ω * Y ω ∂P.law := by
      rw [← integral_sub hWX hWY]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by dsimp [X, Y, phaseDifference]; ring
    _ = (∫ ω, W ω * A ω ∂P.law) - ∫ ω, W ω * B ω ∂P.law :=
      congrArg₂ (· - ·) hPW.2 hQW.2
    _ = -δ * ∫ ω, (∫ t, W ω * u t ω ∂μ) ∂P.law := by
      rw [← integral_sub hWA hWB, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [phaseDriftDifference_cancel phase hP hQ (β := β) (δ := δ)
        (spectral := spectral) (a := a) (b := b), hue] with ω hω huω
      change W ω * A ω - W ω * B ω = -δ * ∫ t, W ω * u t ω ∂μ
      rw [integral_const_mul, ← mul_sub]
      change W ω * phaseDriftDifference P phase β δ spectral a b ω = _
      rw [hω]
      simp only [huω, μ, phaseSineDifference]
      ring
    _ = _ := by
      rw [integral_integral_swap hFub]
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      apply integral_congr_ae
      filter_upwards [hue] with ω hω
      rw [hω t]

/-- The bounded sine difference is uniformly continuous in mean on
each compact time interval. -/
theorem phaseSineDifference_mean_uniform {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| < κ →
      (∫ ω, |phaseSineDifference P phase spectral t ω -
        phaseSineDifference P phase spectral s ω| ∂P.law) ≤ ε := by
  let M (v : ℝ × ℝ) (ω : P.Sample) := |phaseSineDifference P phase spectral v.2 ω -
    phaseSineDifference P phase spectral v.1 ω|
  have hM (t : ℝ) : Measurable (phaseSineDifference P phase spectral t) :=
    (measurable_phaseSineDifference hP hQ).mono (noisePast_le_space hNoise t) le_rfl
  have hC : Continuous (fun v : ℝ × ℝ => ∫ ω, M v ω ∂P.law) := by
    apply continuous_of_dominated (bound := fun _ => 4)
    · intro v
      exact (continuous_abs.measurable.comp ((hM v.2).sub (hM v.1))).aestronglyMeasurable
    · intro v
      exact Eventually.of_forall fun ω => by
        dsimp only [M]
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by
          linarith [abs_phaseSineDifference_le P phase spectral v.1 ω,
            abs_phaseSineDifference_le P phase spectral v.2 ω])
    · exact integrable_const _
    · filter_upwards [(hP spectral).2.1, (hQ spectral).2.1] with ω p q
      have h : Continuous (fun t => phaseSineDifference P phase spectral t ω) :=
        (Real.continuous_sin.comp p.1).sub (Real.continuous_sin.comp q.1)
      exact ((h.comp continuous_snd).sub (h.comp continuous_fst)).abs
  have hUC : UniformContinuousOn (fun v : ℝ × ℝ => ∫ ω, M v ω ∂P.law)
      (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hC.continuousOn
  obtain ⟨κ, hκ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨κ, hκ, fun s hs t ht hst => ?_⟩
  have hDist : dist (s,t) (s,s) < κ := by
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq, abs_sub_comm]
    exact hst
  have h := hmod (x := (s,t)) ⟨hs,ht⟩ (y := (s,s)) ⟨hs,hs⟩ hDist
  have h0 : (∫ ω, M (s,s) ω ∂P.law) = 0 := by simp [M]
  rw [Real.dist_eq, h0, sub_zero] at h
  exact ((le_abs_self _).trans h.le)

theorem sign_mul_sineDifference_nonneg {x y j : ℝ}
    (hx : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hy : y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hj : j = 1 ∨ j = -1) (h : 0 ≤ j * (x - y)) :
    0 ≤ j * (Real.sin x - Real.sin y) := by
  rcases hj with rfl | rfl
  · simp only [one_mul, sub_nonneg] at h ⊢
    exact Real.monotoneOn_sin hy hx h
  · simp only [neg_one_mul, neg_nonneg, sub_nonpos] at h ⊢
    exact Real.monotoneOn_sin hx hy h

end SineBetaMom

end
