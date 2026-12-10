module

public import SineBetaMom.HyperbolicWeightedStep
public import SineBetaMom.BrownianNoiseExistenceContinuous
public import SineBetaMom.PhaseTimeTranslationDriver
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.Rat

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

private def hyperbolicForwardPairEvaluation (p : OneSidedRealPath × OneSidedRealPath) (q : ℚ) :
    ℝ × ℝ := (p.2 (q:ℝ).toNNReal,p.1 (q:ℝ).toNNReal)

private theorem hyperbolicForwardPairEvaluation_measurableEmbedding :
    MeasurableEmbedding hyperbolicForwardPairEvaluation := by
  let : PolishSpace OneSidedRealPath := {
    toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := inferInstance }
  have hM : Measurable hyperbolicForwardPairEvaluation :=
    Measurable.of_eval fun q => ((ContinuousMap.measurable_eval (q:ℝ).toNNReal).comp measurable_snd).prodMk
      ((ContinuousMap.measurable_eval (q:ℝ).toNNReal).comp measurable_fst)
  apply hM.measurableEmbedding
  intro p q hp
  have hRange : DenseRange Real.toNNReal := Function.Surjective.denseRange fun u =>
    ⟨(u:ℝ),Real.toNNReal_coe⟩
  have hD := hRange.comp Rat.denseRange_cast continuous_real_toNNReal
  exact Prod.ext
    (DFunLike.coe_injective (hD.equalizer p.1.continuous q.1.continuous
      (funext fun u => congrArg Prod.snd (congrFun hp u))))
    (DFunLike.coe_injective (hD.equalizer p.2.continuous q.2.continuous
      (funext fun u => congrArg Prod.fst (congrFun hp u))))

/-- A two-sided phase driver observed forward from any deterministic time
has the exact product law of two independent continuous Brownian paths.
The returned pair is in vertical, horizontal order. -/
theorem exists_hyperbolicForwardBrownianPair
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ]
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (a : ℝ) :
    ∃ D : P.Sample → OneSidedRealPath × OneSidedRealPath,
      MeasurePreserving D P.law (μ.prod μ) ∧
      ∀ᵐ ω ∂P.law, ∀ u : ℝ≥0,
        ((D ω).2 u,(D ω).1 u) = noiseIncrement P a (a+(u:ℝ)) ω := by
  obtain ⟨B,hB,hBAE⟩ := exists_brownianPathObservation hNoise
  let D₁ (ω : P.Sample) : OneSidedRealPath :=
    ⟨fun u => (B ω (a+(u:ℝ))-B ω a).2,by fun_prop⟩
  let D₂ (ω : P.Sample) : OneSidedRealPath :=
    ⟨fun u => (B ω (a+(u:ℝ))-B ω a).1,by fun_prop⟩
  let D (ω : P.Sample) := (D₁ ω,D₂ ω)
  have hD₁ : Measurable D₁ := ContinuousMap.measurable_iff_eval.mpr fun u =>
    (((ContinuousMap.measurable_eval (a+(u:ℝ))).comp hB).sub
      ((ContinuousMap.measurable_eval a).comp hB)).snd
  have hD₂ : Measurable D₂ := ContinuousMap.measurable_iff_eval.mpr fun u =>
    (((ContinuousMap.measurable_eval (a+(u:ℝ))).comp hB).sub
      ((ContinuousMap.measurable_eval a).comp hB)).fst
  have hD : Measurable D := hD₁.prodMk hD₂
  have hDEq : ∀ᵐ ω ∂P.law, ∀ u : ℝ≥0,
      ((D ω).2 u,(D ω).1 u) = noiseIncrement P a (a+(u:ℝ)) ω := by
    filter_upwards [hBAE] with ω hω u
    change ((B ω (a+(u:ℝ))-B ω a).1,(B ω (a+(u:ℝ))-B ω a).2) = _
    simp only [Prod.eta, hω,noiseIncrement]
  let P' := phaseModelTimeTranslate P 0 a
  let : IsProbabilityMeasure P'.law := ‹IsProbabilityMeasure P.law›
  let Q := phaseModelWithDriverPath (twoSidedBrownianSourceLaw μ) twoSidedBrownianDriver
    (fun _ _ _ => 0) (fun _ => 0)
  let : IsProbabilityMeasure Q.law := show IsProbabilityMeasure (twoSidedBrownianSourceLaw μ) from inferInstance
  have hP' : IsBrownianNoise P' := isBrownianNoise_phaseModelTimeTranslate hNoise 0 a
  have hQ : IsBrownianNoise Q := isBrownianNoise_twoSidedBrownianDriver hμ _ _
  let R (p : Q.Sample) := (p.2.1,p.1.1)
  have hR : MeasurePreserving R Q.law (μ.prod μ) := by
    have hfst : MeasurePreserving (Prod.fst : TwoSidedScalarSample → OneSidedRealPath) (μ.prod μ) μ :=
      measurePreserving_fst
    exact Measure.measurePreserving_swap.comp (hfst.prod hfst)
  let E := hyperbolicForwardPairEvaluation
  have hE : MeasurableEmbedding E := hyperbolicForwardPairEvaluation_measurableEmbedding
  have hPD : E ∘ D =ᵐ[P.law] fun ω (q : ℚ) => P'.noise ((q:ℝ).toNNReal : ℝ) ω := by
    filter_upwards [hDEq] with ω hω
    funext q
    have ht := hω (q:ℝ).toNNReal
    simpa only [E,hyperbolicForwardPairEvaluation,Function.comp_apply,P',phaseModelTimeTranslate,
      noiseIncrement,add_comm a _] using ht
  have hRQ : E ∘ R =ᵐ[Q.law] fun ω (q : ℚ) => Q.noise ((q:ℝ).toNNReal : ℝ) ω := by
    have hFirst : MeasurePreserving (fun p : TwoSidedScalarSample × TwoSidedScalarSample => p.1.1)
        Q.law μ := by
      exact (measurePreserving_fst : MeasurePreserving (Prod.fst : TwoSidedScalarSample → OneSidedRealPath)
        (μ.prod μ) μ).comp measurePreserving_fst
    have hSecond : MeasurePreserving (fun p : TwoSidedScalarSample × TwoSidedScalarSample => p.2.1)
        Q.law μ := by
      exact (measurePreserving_fst : MeasurePreserving (Prod.fst : TwoSidedScalarSample → OneSidedRealPath)
        (μ.prod μ) μ).comp measurePreserving_snd
    filter_upwards [hFirst.quasiMeasurePreserving.ae hμ.eval_zero_ae_eq_zero,
      hSecond.quasiMeasurePreserving.ae hμ.eval_zero_ae_eq_zero] with ω hω₁ hω₂
    funext q
    let u : ℝ≥0 := (q:ℝ).toNNReal
    have hu : (-(u:ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.mpr u.coe_nonneg)
    change (ω.1.1 u,ω.2.1 u) = (twoSidedScalarPath (u:ℝ) ω.1,twoSidedScalarPath (u:ℝ) ω.2)
    change ω.1.1 0 = 0 at hω₁
    change ω.2.1 0 = 0 at hω₂
    simp [twoSidedScalarPath,hu,hω₁,hω₂]
  have hArr := brownianNoise_arrayLaw_eq hP' hQ (fun q : ℚ => ((q:ℝ).toNNReal : ℝ))
  have hMap : P.law.map D = μ.prod μ := by
    apply hE.map_injective
    rw [← hR.map_eq,Measure.map_map hE.measurable hD,Measure.map_map hE.measurable hR.measurable,
      Measure.map_congr hPD,Measure.map_congr hRQ]
    exact hArr
  exact ⟨D,⟨hD,hMap⟩,hDEq⟩

end SineBetaMom

end
