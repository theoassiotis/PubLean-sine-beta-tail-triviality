module

public import SineBetaMom.BrownianNoiseExistenceScalar

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace SineBetaMom

abbrev TwoSidedScalarSample := OneSidedRealPath × OneSidedRealPath

/-- Four independent real one-sided Brownian paths produce the two
coordinates of the two-sided driver. -/
noncomputable def twoSidedBrownianDriver (p : TwoSidedScalarSample × TwoSidedScalarSample) :
    BrownianDriverPath :=
  ⟨fun t => (twoSidedScalarPath t p.1, twoSidedScalarPath t p.2),
    (continuous_twoSidedScalarPath p.1).prodMk (continuous_twoSidedScalarPath p.2)⟩

theorem measurable_twoSidedBrownianDriver : Measurable twoSidedBrownianDriver :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((measurable_twoSidedScalarPath t).comp measurable_fst).prodMk
      ((measurable_twoSidedScalarPath t).comp measurable_snd)

noncomputable def twoSidedBrownianSourceLaw (μ : Measure OneSidedRealPath) :
    Measure (TwoSidedScalarSample × TwoSidedScalarSample) :=
  (μ.prod μ).prod (μ.prod μ)

instance {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (twoSidedBrownianSourceLaw μ) := by
  unfold twoSidedBrownianSourceLaw
  infer_instance

/-- The exact noise contract on the independent product. The raw past
is the array of all past increments, including intervals spanning zero. -/
theorem isBrownianNoise_twoSidedBrownianDriver {μ : Measure OneSidedRealPath}
    [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    (φ : ℝ → ℝ → TwoSidedScalarSample × TwoSidedScalarSample → ℝ)
    (η : TwoSidedScalarSample × TwoSidedScalarSample → ℝ) :
    IsBrownianNoise (phaseModelWithDriverPath (twoSidedBrownianSourceLaw μ)
      twoSidedBrownianDriver φ η) := by
  let P := phaseModelWithDriverPath (twoSidedBrownianSourceLaw μ) twoSidedBrownianDriver φ η
  change IsBrownianNoise P
  refine ⟨fun t => (ContinuousMap.measurable_eval t).comp measurable_twoSidedBrownianDriver, ?_, ?_⟩
  · exact Eventually.of_forall fun p => ⟨(twoSidedBrownianDriver p).continuous, by
      change (twoSidedScalarPath 0 p.1, twoSidedScalarPath 0 p.2) = ((0 : ℝ), (0 : ℝ))
      simp⟩
  · intro a b hab
    let X (p : TwoSidedScalarSample) := twoSidedScalarPath b p - twoSidedScalarPath a p
    have hX : Measurable X := (measurable_twoSidedScalarPath b).sub (measurable_twoSidedScalarPath a)
    have hXL := twoSidedScalar_increment_law hW hab
    refine ⟨?_, ?_⟩
    · change ((μ.prod μ).prod (μ.prod μ)).map (Prod.map X X) = _
      have hXL' : (μ.prod μ).map X = gaussianReal 0 (b - a).toNNReal := hXL
      rw [← Measure.map_prod_map _ _ hX hX, hXL']
    · have hI := indepFun_twoSidedScalarPast_increment hW hab
      have hMerge := indepFun_prod_blocks (μ := μ.prod μ) (ν := μ.prod μ)
        (measurable_twoSidedScalarPast a) hX (measurable_twoSidedScalarPast a) hX hI hI
      let F (w : (NoisePastInterval a → ℝ) × (NoisePastInterval a → ℝ)) (u : NoisePastInterval a) :=
        (w.1 u, w.2 u)
      have hF : Measurable F := Measurable.of_eval fun u =>
        ((measurable_pi_apply u).comp measurable_fst).prodMk
          ((measurable_pi_apply u).comp measurable_snd)
      have hPInd : IndepFun (noisePastRecord P a) (noiseIncrement P a b) P.law := by
        exact hMerge.comp hF measurable_id
      rwa [IndepFun_iff_Indep, ← noisePast_eq_comap_record] at hPInd

/-- Push the product driver onto the canonical space of two-sided
continuous planar paths. -/
noncomputable def twoSidedBrownianPathLaw (μ : Measure OneSidedRealPath) : Measure BrownianDriverPath :=
  (twoSidedBrownianSourceLaw μ).map twoSidedBrownianDriver

instance {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (twoSidedBrownianPathLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_twoSidedBrownianDriver.aemeasurable).2 inferInstance

/-- The canonical law meets the noise contract independently of which
phase and terminal coordinates are later constructed. -/
theorem isBrownianNoise_twoSidedBrownianPathLaw {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ]
    (hW : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ)
    (φ : ℝ → ℝ → BrownianDriverPath → ℝ) (η : BrownianDriverPath → ℝ) :
    IsBrownianNoise (phaseModelWithDriverPath (twoSidedBrownianPathLaw μ) id φ η) := by
  let φ₀ : ℝ → ℝ → TwoSidedScalarSample × TwoSidedScalarSample → ℝ := fun _ _ _ => 0
  let η₀ : TwoSidedScalarSample × TwoSidedScalarSample → ℝ := fun _ => 0
  let P := phaseModelWithDriverPath (twoSidedBrownianSourceLaw μ) twoSidedBrownianDriver φ₀ η₀
  let : IsProbabilityMeasure P.law :=
    show IsProbabilityMeasure (twoSidedBrownianSourceLaw μ) from inferInstance
  have h : IsBrownianNoise P := isBrownianNoise_twoSidedBrownianDriver hW φ₀ η₀
  exact isBrownianNoise_of_driverPathLaw (P := P) (μ := twoSidedBrownianPathLaw μ) h measurable_twoSidedBrownianDriver
    (Eventually.of_forall fun _ _ => rfl) measurable_id Measure.map_id φ η

end SineBetaMom

end
