module

public import SineBetaMom.ReversedCanonicalRawPastClock
public import SineBetaMom.BrownianPredictableRotation
public import SineBetaMom.HyperbolicEndpointRestartBrownian
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- The fixed signed interchange from the order of the upward geometry's
Brownian coordinates to the order of the canonical phase driver. -/
def reversedCanonicalSignedSwap : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.ofInvolutive (fun v : ℝ × ℝ => (-v.2, -v.1))
    (fun v => by simp) (measurable_snd.neg.prodMk measurable_fst.neg)

@[simp] theorem reversedCanonicalSignedSwap_apply (v : ℝ × ℝ) :
    reversedCanonicalSignedSwap v = (-v.2, -v.1) := rfl

@[simp] theorem reversedCanonicalSignedSwap_involutive (v : ℝ × ℝ) :
    reversedCanonicalSignedSwap (reversedCanonicalSignedSwap v) = v := by
  simp

@[simp] theorem reversedCanonicalSignedSwap_sub (v w : ℝ × ℝ) :
    reversedCanonicalSignedSwap (v-w) = reversedCanonicalSignedSwap v - reversedCanonicalSignedSwap w := by
  simp [sub_eq_add_neg, add_comm]

/-- The signed interchange preserves the exact independent equal-variance
Gaussian increment law, including the zero-width interval. -/
theorem measurePreserving_reversedCanonicalSignedSwap_gaussian (v : ℝ≥0) :
    MeasurePreserving reversedCanonicalSignedSwap
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  have h : brownianPlanarOrthogonal true 0 (-1) = reversedCanonicalSignedSwap := by
    funext w
    simp [brownianPlanarOrthogonal]
  rw [← h]
  exact measurePreserving_brownianPlanarOrthogonal true v (c := 0) (s := -1) (by norm_num)

/-- Apply the fixed signed interchange to a continuous planar path. -/
def reversedCanonicalSignedSwapDriver (B : BrownianDriverPath) : BrownianDriverPath :=
  ⟨fun t => reversedCanonicalSignedSwap (B t), B.continuous.snd.neg.prodMk B.continuous.fst.neg⟩

@[simp] theorem reversedCanonicalSignedSwapDriver_apply (B : BrownianDriverPath) (t : ℝ) :
    reversedCanonicalSignedSwapDriver B t = reversedCanonicalSignedSwap (B t) := rfl

theorem measurable_reversedCanonicalSignedSwapDriver : Measurable reversedCanonicalSignedSwapDriver :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    reversedCanonicalSignedSwap.measurable.comp (ContinuousMap.measurable_eval t)

/-- The path transformation gives exactly the same raw past sigma-algebra
because the signed interchange is invertible on each increment. -/
theorem continuousDriverPast_comap_reversedCanonicalSignedSwapDriver (t : ℝ) :
    (continuousDriverPast t).comap reversedCanonicalSignedSwapDriver = continuousDriverPast t := by
  let E := MeasurableEquiv.piCongrRight (fun _ : NoisePastInterval t => reversedCanonicalSignedSwap)
  have hEq : continuousDriverPastRecord t ∘ reversedCanonicalSignedSwapDriver =
      E ∘ continuousDriverPastRecord t := by
    funext B u
    change reversedCanonicalSignedSwap (B u.val.2) - reversedCanonicalSignedSwap (B u.val.1) =
      reversedCanonicalSignedSwap (B u.val.2 - B u.val.1)
    exact (reversedCanonicalSignedSwap_sub _ _).symm
  unfold continuousDriverPast
  rw [MeasurableSpace.comap_comp, hEq, ← MeasurableSpace.comap_comp, E.measurableEmbedding.comap_eq]

theorem measurable_reversedCanonicalSignedSwapDriver_rawPast (t : ℝ) :
    @Measurable BrownianDriverPath BrownianDriverPath (continuousDriverPast t) (continuousDriverPast t)
      reversedCanonicalSignedSwapDriver :=
  Measurable.of_comap_le (continuousDriverPast_comap_reversedCanonicalSignedSwapDriver t).le

/-- Change only the Brownian driver of a phase model by this fixed signed
interchange. The underlying sample, law, phase and terminal are untouched. -/
@[reducible] def phaseWithReversedCanonicalSignedSwapNoise (P : PhaseModel) : PhaseModel where
  Sample := P.Sample
  space := P.space
  law := P.law
  noise t ω := reversedCanonicalSignedSwap (P.noise t ω)
  phase := P.phase
  terminal := P.terminal

theorem noiseIncrement_phaseWithReversedCanonicalSignedSwapNoise (P : PhaseModel) (a b : ℝ) :
    noiseIncrement (phaseWithReversedCanonicalSignedSwapNoise P) a b =
      reversedCanonicalSignedSwap ∘ noiseIncrement P a b := by
  funext ω
  exact (reversedCanonicalSignedSwap_sub _ _).symm

private theorem comap_noiseIncrement_phaseWithReversedCanonicalSignedSwapNoise (P : PhaseModel) (a b : ℝ) :
    MeasurableSpace.comap (noiseIncrement (phaseWithReversedCanonicalSignedSwapNoise P) a b) inferInstance =
      MeasurableSpace.comap (noiseIncrement P a b) inferInstance := by
  rw [noiseIncrement_phaseWithReversedCanonicalSignedSwapNoise, ← MeasurableSpace.comap_comp,
    reversedCanonicalSignedSwap.measurableEmbedding.comap_eq]

theorem noisePast_phaseWithReversedCanonicalSignedSwapNoise (P : PhaseModel) (t : ℝ) :
    noisePast (phaseWithReversedCanonicalSignedSwapNoise P) t = noisePast P t := by
  unfold noisePast
  exact iSup_congr fun a => iSup_congr fun b => iSup_congr fun _ => iSup_congr fun _ =>
    comap_noiseIncrement_phaseWithReversedCanonicalSignedSwapNoise P a b

theorem allNoise_phaseWithReversedCanonicalSignedSwapNoise (P : PhaseModel) :
    allNoise (phaseWithReversedCanonicalSignedSwapNoise P) = allNoise P := by
  unfold allNoise
  exact iSup_congr fun t => noisePast_phaseWithReversedCanonicalSignedSwapNoise P t

/-- The transformed driver meets the exact Brownian noise contract, with
continuous paths, anchoring and independence in its own raw past. -/
theorem isBrownianNoise_phaseWithReversedCanonicalSignedSwapNoise {P : PhaseModel} (hP : IsBrownianNoise P) :
    IsBrownianNoise (phaseWithReversedCanonicalSignedSwapNoise P) := by
  refine ⟨fun t => reversedCanonicalSignedSwap.measurable.comp (hP.1 t), ?_, ?_⟩
  · filter_upwards [hP.2.1] with ω hω
    exact ⟨hω.1.snd.neg.prodMk hω.1.fst.neg, by simp [hω.2]⟩
  · intro a b hab
    obtain ⟨hLaw, hIndep⟩ := hP.2.2 a b hab
    refine ⟨?_, ?_⟩
    · have hI : Measurable (noiseIncrement P a b) := (hP.1 b).sub (hP.1 a)
      rw [noiseIncrement_phaseWithReversedCanonicalSignedSwapNoise,
        ← Measure.map_map reversedCanonicalSignedSwap.measurable hI, hLaw]
      exact (measurePreserving_reversedCanonicalSignedSwap_gaussian (Real.toNNReal (b-a))).map_eq
    · rwa [noisePast_phaseWithReversedCanonicalSignedSwapNoise,
        comap_noiseIncrement_phaseWithReversedCanonicalSignedSwapNoise]

/-- A concrete driver observation on continuous two-sided paths has the
same law after the signed interchange. -/
theorem law_reversedCanonicalSignedSwapDriver_eq {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {B : P.Sample → BrownianDriverPath} (hB : Measurable B)
    (hEq : ∀ᵐ ω ∂P.law, ∀ t, B ω t = P.noise t ω) :
    P.law.map (reversedCanonicalSignedSwapDriver ∘ B) = P.law.map B := by
  let Q := phaseWithReversedCanonicalSignedSwapNoise P
  have hQ : IsBrownianNoise Q := isBrownianNoise_phaseWithReversedCanonicalSignedSwapNoise hP
  have hObs : ∀ᵐ ω ∂Q.law, ∀ t, (reversedCanonicalSignedSwapDriver ∘ B) ω t = Q.noise t ω := by
    filter_upwards [hEq] with ω hω t
    exact congrArg reversedCanonicalSignedSwap (hω t)
  exact brownianPathObservation_law_eq hQ hP (measurable_reversedCanonicalSignedSwapDriver.comp hB) hB hObs hEq

private theorem measurePreserving_neg_oneSidedBrownianPath {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ) :
    MeasurePreserving (fun p : OneSidedRealPath => -p) μ μ := by
  have hm : Measurable (fun p : OneSidedRealPath => -p) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval u).neg
  refine ⟨hm, oneSidedBrownianPathLaw_eq ?_ hB⟩
  refine ⟨fun I => ?_⟩
  have hI : Measurable (fun p : OneSidedRealPath => I.restrict (fun u => p u)) :=
    Measurable.of_eval fun u : I => ContinuousMap.measurable_eval u.val
  refine ⟨hI.aemeasurable, ?_⟩
  rw [Measure.map_map hI hm]
  exact (hB.neg.hasLaw I).map_eq

/-- The signed interchange can be carried out on the underlying ordered
pair of one-sided Brownian paths. -/
def reversedCanonicalSignedSwapOneSided (p : OneSidedRealPath × OneSidedRealPath) :
    OneSidedRealPath × OneSidedRealPath := (-p.2, -p.1)

theorem measurePreserving_reversedCanonicalSignedSwapOneSided {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ) :
    MeasurePreserving reversedCanonicalSignedSwapOneSided (μ.prod μ) (μ.prod μ) := by
  have hN := measurePreserving_neg_oneSidedBrownianPath hB
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  exact (hN.prod hN).comp Measure.measurePreserving_swap

theorem negativeBrownianDriver_reversedCanonicalSignedSwapOneSided
    (p : OneSidedRealPath × OneSidedRealPath) (t : ℝ) :
    negativeBrownianDriver (reversedCanonicalSignedSwapOneSided p) t =
      reversedCanonicalSignedSwap (negativeBrownianDriver p t) := by
  simp [negativeBrownianDriver, reversedCanonicalSignedSwapOneSided, sub_eq_add_neg, add_comm]

/-- Exact negative record law for the phase driver, for any collection of
negative sampling times, including the complete coordinate array. -/
theorem law_negativeBrownianDriver_reversedCanonicalSignedSwap {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {ι : Type*} (t : ι → ℝ) :
    (μ.prod μ).map (fun p i => reversedCanonicalSignedSwap (negativeBrownianDriver p (t i))) =
      (μ.prod μ).map (fun p i => negativeBrownianDriver p (t i)) := by
  let R (p : OneSidedRealPath × OneSidedRealPath) (i : ι) := negativeBrownianDriver p (t i)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_negativeBrownianDriver (t i)
  have hS := measurePreserving_reversedCanonicalSignedSwapOneSided hB
  have he : (fun p i => reversedCanonicalSignedSwap (negativeBrownianDriver p (t i))) =
      R ∘ reversedCanonicalSignedSwapOneSided := by
    funext p i
    exact (negativeBrownianDriver_reversedCanonicalSignedSwapOneSided p (t i)).symm
  rw [he, ← Measure.map_map hR hS.measurable, hS.map_eq]

/-- The jointly continuous canonical phase admits exact raw-past versions
for the signed source phase driver on one event simultaneous in spectrum
and negative time. -/
theorem exists_reversedCanonicalRawPastPhase_signedSwap_of_weightedLeftSums
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂μB.prod μW, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a))
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) :
    ∃ raw : ℝ → ℝ → BrownianDriverPath → ℝ,
      (∀ z t, t ≤ 0 →
        @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance (raw z t)) ∧
      ∀ᵐ p ∂μB.prod μW,
        ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
          (hyperbolicDecayRate β δ) (1/8) ∧
        ∀ B : BrownianDriverPath, (∀ r ≤ 0, B r = reversedCanonicalSignedSwap (negativeBrownianDriver p r)) →
          ∀ (z t : ℝ), t ≤ 0 → raw z t B = reversedCanonicalUpwardLogPhase hβ hδ hX endpoint p (z,t) := by
  obtain ⟨raw, hRaw, hEq⟩ :=
    exists_reversedCanonicalRawPastPhase_of_weightedLeftSums hB hW hβ hδ hX h0 hLeft endpoint
  refine ⟨fun z t => raw z t ∘ reversedCanonicalSignedSwapDriver,
    fun z t ht => (hRaw z t ht).comp (measurable_reversedCanonicalSignedSwapDriver_rawPast t), ?_⟩
  filter_upwards [hEq] with p hp
  refine ⟨hp.1, fun B hB z t ht => ?_⟩
  rw [reversedCanonicalUpwardLogPhase_apply_of_nonpos hβ hδ hX endpoint p z ht]
  apply hp.2 (reversedCanonicalSignedSwapDriver B) ?_ z t ht
  intro r hr
  rw [reversedCanonicalSignedSwapDriver_apply, hB r hr, reversedCanonicalSignedSwap_involutive]

end SineBetaMom

end
