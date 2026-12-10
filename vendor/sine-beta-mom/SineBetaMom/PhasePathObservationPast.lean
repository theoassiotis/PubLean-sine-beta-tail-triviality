module

public import SineBetaMom.PhasePathObservation
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory

namespace SineBetaMom

/-- Intervals whose increments are observed by time `t`. -/
def NoisePastInterval (t : ℝ) := {u : ℝ × ℝ // u.1 ≤ u.2 ∧ u.2 ≤ t}

def noisePastRecord (P : PhaseModel) (t : ℝ) (ω : P.Sample) (u : NoisePastInterval t) :
    ℝ × ℝ :=
  noiseIncrement P u.val.1 u.val.2 ω

/-- The natural past is exactly the pullback along the array of all past
increments. No Brownian level anchored at zero enters this record. -/
theorem noisePast_eq_comap_record (P : PhaseModel) (t : ℝ) :
    noisePast P t =
      (inferInstance : MeasurableSpace (NoisePastInterval t → ℝ × ℝ)).comap (noisePastRecord P t) := by
  rw [MeasurableSpace.comap_process_pi]
  apply le_antisymm
  · unfold noisePast
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hbt => ?_
    exact le_iSup
      (fun u : NoisePastInterval t => MeasurableSpace.comap (noiseIncrement P u.val.1 u.val.2)
        inferInstance) ⟨(a, b), hab, hbt⟩
  · exact iSup_le fun u => (measurable_noiseIncrement_past P u.property.1 u.property.2).comap_le

/-- The raw past record of a continuous driver contains only increments
whose right endpoints have already been observed. -/
def continuousDriverPastRecord (t : ℝ) (B : BrownianDriverPath) (u : NoisePastInterval t) :
    ℝ × ℝ :=
  B u.val.2 - B u.val.1

@[instance_reducible] noncomputable def continuousDriverPast (t : ℝ) :
    MeasurableSpace BrownianDriverPath :=
  (inferInstance : MeasurableSpace (NoisePastInterval t → ℝ × ℝ)).comap
    (continuousDriverPastRecord t)

theorem measurable_continuousDriverPastRecord (t : ℝ) :
    Measurable (continuousDriverPastRecord t) :=
  Measurable.of_eval fun u =>
    (ContinuousMap.measurable_eval u.val.2).sub (ContinuousMap.measurable_eval u.val.1)

theorem continuousDriverPast_le (t : ℝ) :
    continuousDriverPast t ≤ (inferInstance : MeasurableSpace BrownianDriverPath) :=
  (measurable_continuousDriverPastRecord t).comap_le

/-- Each adapted phase evaluation factors through the raw past. The chosen
factors agree for every spectral parameter and time on a single event. -/
theorem exists_adaptedPhasePathFactors {P : PhaseModel} {β δ : ℝ}
    (hP : SolvesPhaseSDE P β δ) {B : P.Sample → BrownianDriverPath}
    (hB : ∀ᵐ ω ∂P.law, ∀ t, B ω t = P.noise t ω) :
    ∃ F : ℝ → ℝ → BrownianDriverPath → ℝ,
      (∀ spectral t, @Measurable BrownianDriverPath ℝ (continuousDriverPast t)
        inferInstance (F spectral t)) ∧
      ∀ᵐ ω ∂P.law, ∀ spectral t, F spectral t (B ω) = P.phase spectral t ω := by
  have hFactor (spectral t : ℝ) :
      ∃ f : (NoisePastInterval t → ℝ × ℝ) → ℝ, Measurable f ∧
        P.phase spectral t = f ∘ noisePastRecord P t := by
    have h := (hP spectral).1 t
    rw [noisePast_eq_comap_record] at h
    exact h.exists_eq_measurable_comp
  choose f hf hfEq using hFactor
  refine ⟨fun spectral t => f spectral t ∘ continuousDriverPastRecord t,
    fun spectral t => (hf spectral t).comp
      (comap_measurable (continuousDriverPastRecord t)), ?_⟩
  filter_upwards [hB] with ω hω spectral t
  have hPast : continuousDriverPastRecord t (B ω) = noisePastRecord P t ω := by
    funext u
    simp only [continuousDriverPastRecord, noisePastRecord, noiseIncrement, hω]
  rw [Function.comp_apply, hPast, hfEq spectral t]
  rfl

/-- Put an observed continuous driver and phase evaluations on one space. -/
def phaseModelWithDriverPath {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → BrownianDriverPath) (φ : ℝ → ℝ → Ω → ℝ) (η : Ω → ℝ) : PhaseModel where
  Sample := Ω
  space := inferInstance
  law := μ
  noise t ω := B ω t
  phase := φ
  terminal := η

theorem noisePast_phaseModelWithDriverPath {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → BrownianDriverPath) (φ : ℝ → ℝ → Ω → ℝ) (η : Ω → ℝ) (t : ℝ) :
    noisePast (phaseModelWithDriverPath μ B φ η) t = (continuousDriverPast t).comap B := by
  rw [noisePast_eq_comap_record, continuousDriverPast, MeasurableSpace.comap_comp]
  rfl

/-- The Brownian-noise contract is a property of the law of the whole
continuous driver path. This includes independence from its raw increment
past on an enlarged observation space. -/
theorem isBrownianNoise_of_driverPathLaw {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {D : P.Sample → BrownianDriverPath}
    (hD : Measurable D) (hDAE : ∀ᵐ p ∂P.law, ∀ t, D p t = P.noise t p)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → BrownianDriverPath} (hB : Measurable B) (hLaw : μ.map B = P.law.map D)
    (φ : ℝ → ℝ → Ω → ℝ) (η : Ω → ℝ) :
    IsBrownianNoise (phaseModelWithDriverPath μ B φ η) := by
  let Q := phaseModelWithDriverPath μ B φ η
  change IsBrownianNoise Q
  refine ⟨fun t => (ContinuousMap.measurable_eval t).comp hB, ?_, ?_⟩
  · have hZ : MeasurableSet {w : BrownianDriverPath | w 0 = 0} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    have hD0 : ∀ᵐ p ∂P.law, D p 0 = 0 := by
      filter_upwards [hDAE, hP.2.1] with p hp hp'
      exact (hp 0).trans hp'.2
    have h0 : ∀ᵐ w ∂μ.map B, w 0 = 0 := by
      rw [hLaw]
      exact (ae_map_iff hD.aemeasurable hZ).mpr hD0
    exact ((ae_map_iff hB.aemeasurable hZ).mp h0).mono
      fun ω hω => ⟨(B ω).continuous, hω⟩
  · intro a b hab
    let R := continuousDriverPastRecord a
    let I (w : BrownianDriverPath) := w b - w a
    have hR : Measurable R := measurable_continuousDriverPastRecord a
    have hI : Measurable I :=
      (ContinuousMap.measurable_eval b).sub (ContinuousMap.measurable_eval a)
    obtain ⟨hIncLaw, hIndep⟩ := hP.2.2 a b hab
    have hDAPast : R ∘ D =ᵐ[P.law] noisePastRecord P a := by
      filter_upwards [hDAE] with p hp
      funext u
      simp only [Function.comp_apply, R, continuousDriverPastRecord, noisePastRecord, noiseIncrement,
        hp]
    have hDAInc : I ∘ D =ᵐ[P.law] noiseIncrement P a b := by
      filter_upwards [hDAE] with p hp
      simp only [Function.comp_apply, I, noiseIncrement, hp]
    have hRmap : μ.map (R ∘ B) = P.law.map (R ∘ D) := by
      rw [← Measure.map_map hR hB, ← Measure.map_map hR hD, hLaw]
    have hImap : μ.map (I ∘ B) = P.law.map (I ∘ D) := by
      rw [← Measure.map_map hI hB, ← Measure.map_map hI hD, hLaw]
    refine ⟨hImap.trans ((Measure.map_congr hDAInc).trans hIncLaw), ?_⟩
    have hIndepP : IndepFun (noisePastRecord P a) (noiseIncrement P a b) P.law := by
      rw [IndepFun_iff_Indep, ← noisePast_eq_comap_record]
      exact hIndep
    have hIndepD : IndepFun (R ∘ D) (I ∘ D) P.law :=
      hIndepP.congr hDAPast.symm hDAInc.symm
    have hPair : μ.map (fun ω => (R (B ω), I (B ω))) =
        P.law.map (fun p => (R (D p), I (D p))) := by
      let H (w : BrownianDriverPath) := (R w, I w)
      have hH : Measurable H := hR.prodMk hI
      change μ.map (H ∘ B) = P.law.map (H ∘ D)
      rw [← Measure.map_map hH hB, ← Measure.map_map hH hD, hLaw]
    have hIndepB : IndepFun (R ∘ B) (I ∘ B) μ := by
      apply (indepFun_iff_map_prod_eq_prod_map_map (hR.comp hB).aemeasurable
        (hI.comp hB).aemeasurable).mpr
      rw [hRmap, hImap]
      exact hPair.trans (hIndepD.map_prod_eq_prod_map_map (hR.comp hD).aemeasurable
        (hI.comp hD).aemeasurable)
    rw [IndepFun_iff_Indep] at hIndepB
    rw [noisePast_eq_comap_record]
    exact hIndepB

end SineBetaMom

end
