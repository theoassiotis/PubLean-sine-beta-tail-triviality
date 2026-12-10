module

public import SineBetaMom.DiracResolventProbabilityRawMark

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The exact finite and limiting Jacobi Dirac paths on a common Brownian
coupling. Local compact errors are the only convergence inputs: the finite
and limiting envelopes and all joint measurability follow from the laws. -/
theorem jacobiDiracKernel_integralTrace_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {row : (n : ℕ) → Ω → SpectralGammaSource n}
    (hRow : ∀ n, MeasurePreserving (row n) μ (jacobiGammaRawSourceLaw β δ n))
    {driver : Ω → OneSidedRealPath × OneSidedRealPath}
    (hDriver : MeasurePreserving driver μ (μB.prod μW)) :
    let P (n : ℕ) (ω : Ω) := finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)
    let Q (ω : Ω) := hyperbolicBrownianDiracPath β δ (driver ω)
    ∀ {error : ℕ → ℕ → Ω → ℝ},
      (∀ j, TendstoInMeasure μ (error j) atTop (fun _ => 0)) →
      (∀ᵐ ω ∂μ, ∀ (j n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (1 - 1/(j + 1 : ℝ)) →
        |(P n ω).x t - (Q ω).x t| ≤ |error j n ω| ∧
        |(P n ω).y t - (Q ω).y t| ≤ |error j n ω|) →
      TendstoInMeasure μ (fun n ω => ∫ p, ‖diracResolventKernel (P n ω) p -
        diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (fun _ => 0) ∧
      TendstoInMeasure μ (fun n ω => ∫ t, diracTraceIntegrand (P n ω) t ∂diracTimeVolume) atTop
        (fun ω => ∫ t, diracTraceIntegrand (Q ω) t ∂diracTimeVolume) := by
  intro P Q error hError hControl
  let c := hyperbolicDecayRate β δ
  let ε := min (c/2) (1/4)
  have hc : 0 < c := by
    unfold c hyperbolicDecayRate
    positivity
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεc : ε < c := (min_le_left _ _).trans_lt (by linarith)
  have hε₄ : ε ≤ 1/4 := min_le_right _ _
  obtain ⟨mark, hMark, hMarkBounds, hTight⟩ :=
    exists_measurable_cjRawEnvelope hβ hδ hε hεc hRow
  obtain ⟨limMark, hLimMeas, hLimPos, hLimBounds⟩ :=
    exists_measurable_hyperbolicBrownianEnvelope hB hW hβ hδ hε hεc
  have hBoth : ∀ᵐ ω ∂μ, (∀ n, 0 < mark n ω ∧
      DiracPathBounds (P n ω) (n+1) (c-ε) (c+ε) (c-ε) (mark n ω)) ∧
      0 < limMark (driver ω) ∧ DiracPathBounds (Q ω) 0 (c-ε) (c+ε) (c-ε)
        (limMark (driver ω)) := by
    filter_upwards [hMarkBounds, hDriver.quasiMeasurePreserving.ae hLimBounds] with ω hF hL
    exact ⟨hF, zero_lt_one.trans_le (hLimPos (driver ω)), hL⟩
  have hMeasRow (n : ℕ) : Measurable (fun w : Ω × ℝ => (row n w.1, w.2)) :=
    ((hRow n).measurable.comp measurable_fst).prodMk measurable_snd
  have hMeasDriver : Measurable (fun w : Ω × ℝ => (driver w.1, w.2)) :=
    (hDriver.measurable.comp measurable_fst).prodMk measurable_snd
  have hRaw (n : ℕ) := measurable_jacobiGammaRawDiracPath n
  have hBrownian := measurable_hyperbolicBrownianDiracPath β δ
  have hc₁ : -1 < c-ε := by linarith
  have hc₃ : 0 < c-ε := sub_pos.mpr hεc
  have h13 : c+ε-2 < c-ε := by linarith
  have h23 : c+ε-1 < c-ε := by linarith
  have hXP (n : ℕ) : Measurable (fun w : Ω × ℝ => (P n w.1).x w.2) := by
    simpa only [Function.comp_def, P] using (hRaw n).1.comp (hMeasRow n)
  have hYP (n : ℕ) : Measurable (fun w : Ω × ℝ => (P n w.1).y w.2) := by
    simpa only [Function.comp_def, P] using (hRaw n).2.1.comp (hMeasRow n)
  have hEP (n : ℕ) : Measurable (fun ω => (P n ω).endpoint) := by
    simpa only [Function.comp_def, P] using (hRaw n).2.2.comp (hRow n).measurable
  have hXQ : Measurable (fun w : Ω × ℝ => (Q w.1).x w.2) := by
    simpa only [Function.comp_def, Q] using hBrownian.1.comp hMeasDriver
  have hYQ : Measurable (fun w : Ω × ℝ => (Q w.1).y w.2) := by
    simpa only [Function.comp_def, Q] using hBrownian.2.1.comp hMeasDriver
  have hEQ : Measurable (fun ω => (Q ω).endpoint) := by
    simpa only [Function.comp_def, Q] using hBrownian.2.2.comp hDriver.measurable
  have hLim : AEMeasurable (fun ω => limMark (driver ω)) μ :=
    (hLimMeas.comp hDriver.measurable).aemeasurable
  exact diracResolventKernel_integralTrace_tendstoInMeasure
    (P := P) (Q := Q) (rank := fun n => n+1) (mark := mark)
    (limitMark := fun ω => limMark (driver ω)) (error := error)
    (tendsto_add_atTop_nat 1) hc₁ hc₃ h13 h23 (fun n => (hMark n).aemeasurable) hLim
    hBoth hTight hXP hYP hEP hXQ hYQ hEQ hError hControl

end SineBetaMom

end
