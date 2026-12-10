module

public import SineBetaMom.PhaseEntranceMonotoneSolution
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private def phaseNoiseFirstReflection : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.ofInvolutive (fun x : ℝ × ℝ => (-x.1,x.2))
    (fun x => by simp) (measurable_fst.neg.prodMk measurable_snd)

/-- Reflect the first Brownian coordinate and keep the underlying sample law. -/
@[reducible] def phaseWithReflectedNoise (P : PhaseModel) : PhaseModel where
  Sample := P.Sample
  space := P.space
  law := P.law
  noise := fun t ω => (-(P.noise t ω).1,(P.noise t ω).2)
  phase := P.phase
  terminal := P.terminal

private theorem noiseIncrement_phaseWithReflectedNoise (P : PhaseModel) (a b : ℝ) :
    noiseIncrement (phaseWithReflectedNoise P) a b =
      phaseNoiseFirstReflection ∘ noiseIncrement P a b := by
  funext ω
  apply Prod.ext
  · change -(P.noise b ω).1 - -(P.noise a ω).1 = -((P.noise b ω).1 - (P.noise a ω).1)
    ring
  · rfl

private theorem comap_noiseIncrement_phaseWithReflectedNoise (P : PhaseModel) (a b : ℝ) :
    MeasurableSpace.comap (noiseIncrement (phaseWithReflectedNoise P) a b) inferInstance =
      MeasurableSpace.comap (noiseIncrement P a b) inferInstance := by
  rw [noiseIncrement_phaseWithReflectedNoise, ← MeasurableSpace.comap_comp,
    phaseNoiseFirstReflection.measurableEmbedding.comap_eq]

theorem noisePast_phaseWithReflectedNoise (P : PhaseModel) (t : ℝ) :
    noisePast (phaseWithReflectedNoise P) t = noisePast P t := by
  unfold noisePast
  exact iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => iSup_congr fun _ =>
    comap_noiseIncrement_phaseWithReflectedNoise P a b

theorem isBrownianNoise_phaseWithReflectedNoise {P : PhaseModel} (hP : IsBrownianNoise P) :
    IsBrownianNoise (phaseWithReflectedNoise P) := by
  refine ⟨fun t => ((hP.1 t).fst.neg.prodMk (hP.1 t).snd), ?_, ?_⟩
  · filter_upwards [hP.2.1] with ω hω
    exact ⟨hω.1.fst.neg.prodMk hω.1.snd,by simp [hω.2]⟩
  · intro a b hab
    let G := gaussianReal 0 (Real.toNNReal (b-a))
    obtain ⟨hLaw,hIndep⟩ := hP.2.2 a b hab
    refine ⟨?_, ?_⟩
    · have hI : Measurable (noiseIncrement P a b) := (hP.1 b).sub (hP.1 a)
      have hG : (G.prod G).map phaseNoiseFirstReflection = G.prod G := by
        change (G.prod G).map (Prod.map (fun x : ℝ => -x) id) = _
        rw [← Measure.map_prod_map G G measurable_neg measurable_id, Measure.map_id]
        unfold G
        rw [gaussianReal_map_neg,neg_zero]
      change Measure.map (noiseIncrement (phaseWithReflectedNoise P) a b) P.law = G.prod G
      rw [noiseIncrement_phaseWithReflectedNoise, ← Measure.map_map phaseNoiseFirstReflection.measurable hI,
        hLaw,hG]
    · rwa [noisePast_phaseWithReflectedNoise, comap_noiseIncrement_phaseWithReflectedNoise]


private theorem phaseDrift_reflect_neg (β δ spectral t x : ℝ) :
    phaseDrift β δ spectral t (-x) = -phaseDrift β δ (-spectral) t x := by
  simp only [phaseDrift, Real.sin_neg]
  ring

private theorem phaseNoiseSum_reflect_neg (P : PhaseModel) (X : ℝ → P.Sample → ℝ)
    (spectral a b : ℝ) (n : ℕ) (ω : P.Sample) :
    phaseNoiseSum (phaseWithSameNoise P (fun _ t ξ => -X t ξ)) spectral a b n ω =
      -phaseNoiseSum (phaseWithSameNoise (phaseWithReflectedNoise P) (fun _ t => X t))
        (-spectral) a b n ω := by
  unfold phaseNoiseSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [phaseWithSameNoise, noiseIncrement, phaseWithReflectedNoise, Prod.fst_sub, Prod.snd_sub,
    Real.cos_neg, Real.sin_neg]
  ring

/-- Reflection of the first Brownian coordinate changes the sign of the
spectral parameter under negation of the phase. -/
theorem SolvesLocalPhaseSDE.of_reflectedNoise_neg {P : PhaseModel} {β δ spectral a b : ℝ}
    {X : ℝ → P.Sample → ℝ}
    (hX : SolvesLocalPhaseSDE (phaseWithReflectedNoise P) β δ (-spectral) X a b) :
    SolvesLocalPhaseSDE P β δ spectral (fun t ω => -X t ω) a b := by
  refine ⟨fun t ht => ?_, hX.2.1.mono fun _ h => h.neg, ?_⟩
  · have h := (hX.1 t ht).neg
    change @Measurable P.Sample ℝ (noisePast (phaseWithReflectedNoise P) t) _ _ at h
    rwa [noisePast_phaseWithReflectedNoise] at h
  · intro c d hc hd hcd
    let R := phaseWithReflectedNoise P
    let U := phaseWithSameNoise P (fun _ t ω => -X t ω)
    let V := phaseWithSameNoise R (fun _ t => X t)
    have hId (n : ℕ) (ω : P.Sample) :
        ((-X d ω - -X c ω -
          (∫ t in Icc c d, phaseDrift β δ spectral t (-X t ω)) -
            phaseNoiseSum U spectral c d n ω)^2) =
        ((X d ω - X c ω -
          (∫ t in Icc c d, phaseDrift β δ (-spectral) t (X t ω)) -
            phaseNoiseSum V (-spectral) c d n ω)^2) := by
      have hI : (∫ t in Icc c d, phaseDrift β δ spectral t (-X t ω)) =
          -(∫ t in Icc c d, phaseDrift β δ (-spectral) t (X t ω)) := by
        simp_rw [phaseDrift_reflect_neg]
        rw [integral_neg]
      have hS : phaseNoiseSum U spectral c d n ω = -phaseNoiseSum V (-spectral) c d n ω :=
        phaseNoiseSum_reflect_neg P X spectral c d n ω
      rw [hI,hS]
      ring
    change Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal
      ((-X d ω - -X c ω - (∫ t in Icc c d, phaseDrift β δ spectral t (-X t ω)) -
        phaseNoiseSum U spectral c d n ω)^2) ∂P.law) atTop (𝓝 0)
    simp_rw [hId]
    exact hX.2.2 c d hc hd hcd

/-- The nonnegative construction and its reflected copy on the original
probability realization give a phase at every spectral parameter. -/
noncomputable def phaseEntranceAllSpectra (P : PhaseModel) (β δ spectral t : ℝ) (ω : P.Sample) : ℝ :=
  if 0 ≤ spectral then phaseEntranceLimit P β δ spectral t ω
  else -phaseEntranceLimit (phaseWithReflectedNoise P) β δ (-spectral) t ω

theorem solvesLocalPhaseSDE_phaseEntranceAllSpectra {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    SolvesLocalPhaseSDE P β δ spectral (phaseEntranceAllSpectra P β δ spectral) a b := by
  by_cases hs : 0 ≤ spectral
  · have h : phaseEntranceAllSpectra P β δ spectral = phaseEntranceLimit P β δ spectral := by
      funext t ω
      simp only [phaseEntranceAllSpectra, ite_eq_left hs]
    rw [h]
    exact solvesLocalPhaseSDE_phaseEntranceLimit hNoise hβ hδ hs
  · let R := phaseWithReflectedNoise P
    let X := phaseEntranceLimit R β δ (-spectral)
    have : IsProbabilityMeasure R.law := ‹IsProbabilityMeasure P.law›
    have hR : IsBrownianNoise R := isBrownianNoise_phaseWithReflectedNoise hNoise
    have h : phaseEntranceAllSpectra P β δ spectral = fun t ω => -X t ω := by
      funext t ω
      simp only [phaseEntranceAllSpectra,ite_eq_right hs,X,R]
    rw [h]
    have hX : SolvesLocalPhaseSDE R β δ (-spectral) X a b :=
      solvesLocalPhaseSDE_phaseEntranceLimit hR hβ hδ (neg_nonneg.mpr (le_of_not_ge hs))
    exact hX.of_reflectedNoise_neg

theorem ae_phaseEntranceAllSpectra_tendsto_zero {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∀ᵐ ω ∂P.law, Tendsto (fun t => phaseEntranceAllSpectra P β δ spectral t ω) atBot (𝓝 0) := by
  by_cases hs : 0 ≤ spectral
  · simpa only [phaseEntranceAllSpectra, ite_eq_left hs] using
      ae_phaseEntranceLimit_tendsto_zero hNoise hβ hδ hs
  · let R := phaseWithReflectedNoise P
    have : IsProbabilityMeasure R.law := ‹IsProbabilityMeasure P.law›
    have hR : IsBrownianNoise R := isBrownianNoise_phaseWithReflectedNoise hNoise
    filter_upwards [ae_phaseEntranceLimit_tendsto_zero hR hβ hδ (neg_nonneg.mpr (le_of_not_ge hs))]
      with ω hω
    simpa only [phaseEntranceAllSpectra, ite_eq_right hs, R, neg_zero] using hω.neg

private theorem solvesPhaseSDE_of_local {P : PhaseModel} {β δ : ℝ}
    (hLocal : ∀ spectral a b : ℝ, SolvesLocalPhaseSDE P β δ spectral (P.phase spectral) a b)
    (hEntrance : ∀ spectral : ℝ, ∀ᵐ ω ∂P.law,
      Tendsto (fun t => P.phase spectral t ω) atBot (𝓝 0)) :
    SolvesPhaseSDE P β δ := by
  intro spectral
  refine ⟨fun t => (hLocal spectral t t).1 t ⟨le_rfl,le_rfl⟩, ?_, ?_⟩
  · have hC : ∀ᵐ ω ∂P.law, ∀ R : ℕ, ContinuousOn (fun t => P.phase spectral t ω) (Icc (-(R : ℝ)) R) :=
      ae_all_iff.mpr fun R => (hLocal spectral (-(R : ℝ)) R).2.1
    refine (hC.and (hEntrance spectral)).mono fun ω hω => ⟨?_,hω.2⟩
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨R,hR⟩ := exists_nat_gt |t|
    have h₁ : -(R : ℝ) < t := (neg_lt_neg hR).trans_le (neg_abs_le _)
    have h₂ : t < (R : ℝ) := (le_abs_self _).trans_lt hR
    exact (hω.1 R t ⟨h₁.le,h₂.le⟩).continuousAt (Icc_mem_nhds h₁ h₂)
  · intro a b hab
    exact (hLocal spectral a b).2.2 a b le_rfl le_rfl hab

/-- The fixed-spectral entrance constructions satisfy the original
phase equation for every real spectral parameter. -/
theorem solvesPhaseSDE_phaseEntranceAllSpectra {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    SolvesPhaseSDE (phaseWithSameNoise P (phaseEntranceAllSpectra P β δ)) β δ :=
  solvesPhaseSDE_of_local
    (fun _ _ _ => solvesLocalPhaseSDE_phaseEntranceAllSpectra hNoise hβ hδ)
    (fun _ => ae_phaseEntranceAllSpectra_tendsto_zero hNoise hβ hδ)

end SineBetaMom

end
