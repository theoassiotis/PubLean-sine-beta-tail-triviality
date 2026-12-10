module

public import SineBetaMom.ZetaPositivity
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Pull back the trajectories and terminal angle to a new probability space. -/
def PhaseModel.pullback (P : PhaseModel) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → P.Sample) : PhaseModel where
  Sample := Ω
  space := inferInstance
  law := μ
  noise t := P.noise t ∘ f
  phase spectral t := P.phase spectral t ∘ f
  terminal := P.terminal ∘ f

theorem noisePast_pullback {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → P.Sample) (t : ℝ) :
    noisePast (P.pullback μ f) t = (noisePast P t).comap f := by
  simp only [noisePast, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem allNoise_pullback {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → P.Sample) :
    allNoise (P.pullback μ f) = (allNoise P).comap f := by
  simp only [allNoise, noisePast_pullback, MeasurableSpace.comap_iSup]
  rfl

@[simp]
theorem phasePoints_pullback {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → P.Sample) (ω : Ω) :
    phasePoints (P.pullback μ f) ω = phasePoints P (f ω) := rfl

private theorem indep_pullback {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'} (hF : MeasurePreserving f μ ν)
    {m₁ m₂ : MeasurableSpace Ω'} (hm₁ : m₁ ≤ mΩ') (hm₂ : m₂ ≤ mΩ')
    (hI : Indep m₁ m₂ ν) : Indep (m₁.comap f) (m₂.comap f) μ := by
  rw [Indep_iff] at hI ⊢
  intro A B hA hB
  obtain ⟨a, ha, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  obtain ⟨b, hb, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have ha' : @MeasurableSet Ω' mΩ' a := hm₁ a ha
  have hb' : @MeasurableSet Ω' mΩ' b := hm₂ b hb
  have hab' : @MeasurableSet Ω' mΩ' (a ∩ b) := @MeasurableSet.inter Ω' mΩ' a b ha' hb'
  have hmap (D : Set Ω') (hD : @MeasurableSet Ω' mΩ' D) : μ (f ⁻¹' D) = ν D := by
    have h := @Measure.map_apply Ω Ω' mΩ mΩ' μ f
      (@MeasurePreserving.measurable Ω Ω' mΩ mΩ' f μ ν hF) D hD
    rw [@MeasurePreserving.map_eq Ω Ω' mΩ mΩ' f μ ν hF] at h
    exact h.symm
  rw [← preimage_inter, hmap _ hab', hmap _ ha', hmap _ hb']
  exact hI a b ha hb

theorem isBrownianNoise_pullback {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → P.Sample} (hF : MeasurePreserving f μ P.law)
    (hN : IsBrownianNoise P) : IsBrownianNoise (P.pullback μ f) := by
  refine ⟨fun t => (hN.1 t).comp hF.measurable, hF.quasiMeasurePreserving.ae hN.2.1, ?_⟩
  intro a b hab
  obtain ⟨hLaw, hI⟩ := hN.2.2 a b hab
  have hMeas : Measurable (noiseIncrement P a b) := (hN.1 b).sub (hN.1 a)
  refine ⟨?_, ?_⟩
  · change μ.map (noiseIncrement P a b ∘ f) = _
    rwa [← Measure.map_map hMeas hF.measurable, hF.map_eq]
  · rw [noisePast_pullback]
    change Indep ((noisePast P a).comap f)
      (MeasurableSpace.comap (noiseIncrement P a b ∘ f) inferInstance) μ
    rw [← MeasurableSpace.comap_comp]
    exact indep_pullback hF (noisePast_le_space hN a) hMeas.comap_le hI

private theorem measurable_phase_of_adapted {P : PhaseModel} (hN : IsBrownianNoise P)
    {β δ : ℝ} (hS : SolvesPhaseSDE P β δ) (spectral t : ℝ) : Measurable (P.phase spectral t) :=
  ((hS spectral).1 t).mono (noisePast_le_space hN t) le_rfl

theorem aemeasurable_phaseDrift_integral {P : PhaseModel} (hN : IsBrownianNoise P)
    {β δ : ℝ} (hS : SolvesPhaseSDE P β δ) (spectral a b : ℝ) :
    AEMeasurable (fun ω => ∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) P.law := by
  have hC := (hS spectral).2.1.mono fun _ hw => hw.1
  obtain ⟨s, hμ, hs, hsub⟩ := hC.exists_measurable_mem
  classical
  let p (t : ℝ) := s.piecewise (P.phase spectral t) (fun _ => 0)
  have hp : Measurable (Function.uncurry p) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      by_cases hω : ω ∈ s
      · simpa only [p, piecewise_eq_of_mem _ _ _ hω] using hsub ω hω
      · simp only [p, piecewise_eq_of_notMem _ _ _ hω, continuous_const]
    · exact fun t => (measurable_phase_of_adapted hN hS spectral t).piecewise hs measurable_const
  have h : Measurable (fun z : P.Sample × ℝ => phaseDrift β δ spectral z.2 (p z.2 z.1)) := by
    have hp' : Measurable (fun z : P.Sample × ℝ => p z.2 z.1) := hp.comp measurable_swap
    unfold phaseDrift
    fun_prop
  have hM : Measurable (fun ω => ∫ t in Icc a b, phaseDrift β δ spectral t (p t ω)) :=
    h.stronglyMeasurable.integral_prod_right'.measurable
  refine hM.aemeasurable.congr ?_
  filter_upwards [hμ] with ω hω
  simp only [p, piecewise_eq_of_mem _ _ _ hω]

private theorem measurable_phaseNoiseSum {P : PhaseModel} (hN : IsBrownianNoise P)
    {β δ : ℝ} (hS : SolvesPhaseSDE P β δ) (spectral a b : ℝ) (n : ℕ) :
    Measurable (phaseNoiseSum P spectral a b n) := by
  unfold phaseNoiseSum
  dsimp only
  apply Finset.measurable_sum
  intro i _
  have hP := measurable_phase_of_adapted hN hS spectral (a+(i:ℝ)*((b-a)/(n:ℝ)))
  have hI := (hN.1 (a+((i+1:ℕ):ℝ)*((b-a)/(n:ℝ)))).sub
    (hN.1 (a+(i:ℝ)*((b-a)/(n:ℝ))))
  exact ((Real.continuous_cos.measurable.comp hP).sub_const 1).mul hI.fst |>.add
    ((Real.continuous_sin.measurable.comp hP).mul hI.snd)

private theorem solvesPhaseSDE_pullback {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → P.Sample} (hF : MeasurePreserving f μ P.law)
    {β δ : ℝ} (hN : IsBrownianNoise P) (hS : SolvesPhaseSDE P β δ) :
    SolvesPhaseSDE (P.pullback μ f) β δ := by
  intro spectral
  obtain ⟨hAd, hC, hLim⟩ := hS spectral
  refine ⟨?_, hF.quasiMeasurePreserving.ae hC, ?_⟩
  · intro t
    rw [noisePast_pullback]
    exact (hAd t).comp (Measurable.of_comap_le le_rfl)
  · intro a b hab
    let g (n : ℕ) (ω : P.Sample) :=
      ENNReal.ofReal ((P.phase spectral b ω-P.phase spectral a ω-
        (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω))-
        phaseNoiseSum P spectral a b n ω)^2)
    have hM (n : ℕ) : AEMeasurable (g n) P.law :=
      (((((measurable_phase_of_adapted hN hS spectral b).sub
        (measurable_phase_of_adapted hN hS spectral a)).aemeasurable.sub
        (aemeasurable_phaseDrift_integral hN hS spectral a b)).sub
        (measurable_phaseNoiseSum hN hS spectral a b n).aemeasurable).pow_const (2:ℕ)).ennreal_ofReal
    change Tendsto (fun n => ∫⁻ ω, g n (f ω) ∂μ) atTop (𝓝 0)
    apply (hLim a b hab).congr
    intro n
    change (∫⁻ ω, g n ω ∂P.law) = _
    have hmap := lintegral_map' (hF.map_eq.symm ▸ hM n) hF.measurable.aemeasurable
    simpa only [hF.map_eq] using hmap

/-- A measure-preserving pullback preserves the phase contract when the
pulled-back counts are measurable. -/
theorem isPhaseModel_pullback_of_counts {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → P.Sample} (hF : MeasurePreserving f μ P.law)
    {β δ : ℝ} (hProb : IsProbabilityMeasure P.law) (hNoise : IsBrownianNoise P)
    (hSDE : SolvesPhaseSDE P β δ) (hT : Measurable P.terminal)
    (hLaw : P.law.map P.terminal = terminalLaw δ)
    (hI : Indep (MeasurableSpace.comap P.terminal inferInstance) (allNoise P) P.law)
    (hCount : ∀ A : Set ℝ, MeasurableSet A → Measurable (pointCount (P.pullback μ f) A))
    (hRegular : ∀ᵐ ω ∂P.law, Continuous (fun spectral => P.phase spectral 0 ω) ∧
      ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite) : IsPhaseModel (P.pullback μ f) β δ := by
  have hQ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hF.measurable.aemeasurable).mp
      (hF.map_eq.symm ▸ hProb)
  refine ⟨hQ, isBrownianNoise_pullback hF hNoise, solvesPhaseSDE_pullback hF hNoise hSDE,
    hT.comp hF.measurable, ?_, ?_, hCount, hF.quasiMeasurePreserving.ae hRegular⟩
  · change μ.map (P.terminal ∘ f) = terminalLaw δ
    rw [← Measure.map_map hT hF.measurable, hF.map_eq, hLaw]
  · rw [allNoise_pullback]
    change Indep (MeasurableSpace.comap (P.terminal ∘ f) inferInstance)
      ((allNoise P).comap f) μ
    rw [← MeasurableSpace.comap_comp]
    exact indep_pullback hF hT.comap_le (iSup_le fun t => noisePast_le_space hNoise t) hI

/-- A probability-space extension through a measure-preserving projection
preserves the full phase contract and the natural noise past. -/
theorem isPhaseModel_pullback {P : PhaseModel} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → P.Sample} (hF : MeasurePreserving f μ P.law)
    {β δ : ℝ} (hP : IsPhaseModel P β δ) : IsPhaseModel (P.pullback μ f) β δ := by
  obtain ⟨hProb, hNoise, hSDE, hT, hLaw, hI, hCount, hRegular⟩ := hP
  exact isPhaseModel_pullback_of_counts hF hProb hNoise hSDE hT hLaw hI
    (fun A hA => (hCount A hA).comp hF.measurable) hRegular

end SineBetaMom

end
