module

public import SineBetaMom.PhasePathObservationPast
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem continuousDriverPast_mono : Monotone continuousDriverPast := by
  intro s t hst
  unfold continuousDriverPast
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
  refine iSup_le fun u => ?_
  exact le_iSup_of_le
    (⟨u.val, u.property.1, u.property.2.trans hst⟩ : NoisePastInterval t) le_rfl

private noncomputable def leftRationalSequence (t : ℝ) : ℕ → ℚ :=
  (Real.exists_seq_rat_strictMono_tendsto t).choose

private theorem leftRationalSequence_lt (t : ℝ) (n : ℕ) :
    (leftRationalSequence t n : ℝ) < t :=
  (Real.exists_seq_rat_strictMono_tendsto t).choose_spec.2.1 n

private theorem leftRationalSequence_tendsto (t : ℝ) :
    Tendsto (fun n => (leftRationalSequence t n : ℝ)) atTop (𝓝 t) :=
  (Real.exists_seq_rat_strictMono_tendsto t).choose_spec.2.2

/-- The entrance event is measurable for continuous paths. Rational times
give the same condition since every real time is a limit from the left. -/
theorem measurableSet_continuousPath_entrance :
    MeasurableSet {u : C(ℝ, ℝ) | Tendsto (fun t => u t) atBot (𝓝 0)} := by
  have hEq (u : C(ℝ, ℝ)) : Tendsto (fun t => u t) atBot (𝓝 0) ↔
      Tendsto (fun q : ℚ => u (q : ℝ)) atBot (𝓝 0) := by
    constructor
    · intro h
      exact h.comp ((tendsto_ratCast_atBot_iff (R := ℝ)).2 tendsto_id)
    · intro h
      rw [Metric.tendsto_nhds] at h ⊢
      intro ε hε
      obtain ⟨q, hq⟩ := eventually_atBot.mp (h (ε/2) (half_pos hε))
      refine eventually_atBot.mpr ⟨(q : ℝ), fun t ht => ?_⟩
      have hlim : Tendsto (fun n => dist (u (leftRationalSequence t n : ℝ)) 0)
          atTop (𝓝 (dist (u t) 0)) :=
        (u.continuous.continuousAt.tendsto.comp (leftRationalSequence_tendsto t)).dist
          tendsto_const_nhds
      have hle : dist (u t) 0 ≤ ε/2 := le_of_tendsto hlim (Eventually.of_forall fun n =>
        (hq _ (Rat.cast_le.mp ((leftRationalSequence_lt t n).le.trans ht))).le)
      exact hle.trans_lt (half_lt_self hε)
  simpa only [hEq] using
    (measurableSet_tendsto_fun (l := (atBot : Filter ℚ))
      (fun q => ContinuousMap.measurable_eval (q : ℝ))
      (measurable_const : Measurable (fun _ : C(ℝ, ℝ) => (0 : ℝ))))

/-- Recover a continuous real function from its rational evaluations, using
the zero function outside the image of the evaluation map. -/
noncomputable def phasePathFromRationalValues (v : ℚ → ℝ) : C(ℝ, ℝ) :=
  (rationalPathEvaluation : C(ℝ, ℝ) → ℚ → ℝ).extend id (fun _ => 0) v

theorem measurable_phasePathFromRationalValues :
    Measurable phasePathFromRationalValues :=
  rationalPathEvaluation_measurableEmbedding.measurable_extend measurable_id measurable_const

theorem phasePathFromRationalValues_leftInverse (p : C(ℝ, ℝ)) :
    phasePathFromRationalValues (rationalPathEvaluation p) = p :=
  rationalPathEvaluation_measurableEmbedding.injective.extend_apply _ _ _

private noncomputable def phasePathRecovery
    (F : ℝ → ℝ → BrownianDriverPath → ℝ) (spectral : ℝ) (B : BrownianDriverPath) :
    C(ℝ, ℝ) :=
  phasePathFromRationalValues (fun q => F spectral (q : ℝ) B)

private theorem measurable_phasePathRecovery
    {F : ℝ → ℝ → BrownianDriverPath → ℝ}
    (hF : ∀ spectral t, @Measurable BrownianDriverPath ℝ (continuousDriverPast t)
      inferInstance (F spectral t)) (spectral : ℝ) :
    Measurable (phasePathRecovery F spectral) :=
  measurable_phasePathFromRationalValues.comp (Measurable.of_eval fun q =>
    (hF spectral (q : ℝ)).mono (continuousDriverPast_le _) le_rfl)

private noncomputable def adaptedDriverPhase
    (F : ℝ → ℝ → BrownianDriverPath → ℝ) (spectral t : ℝ) (B : BrownianDriverPath) : ℝ :=
  limUnder atTop fun n => F spectral (leftRationalSequence t n : ℝ) B

private theorem measurable_adaptedDriverPhase
    {F : ℝ → ℝ → BrownianDriverPath → ℝ}
    (hF : ∀ spectral t, @Measurable BrownianDriverPath ℝ (continuousDriverPast t)
      inferInstance (F spectral t)) (spectral t : ℝ) :
    @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance
      (adaptedDriverPhase F spectral t) := by
  let : MeasurableSpace BrownianDriverPath := continuousDriverPast t
  have hm (n : ℕ) : Measurable (F spectral (leftRationalSequence t n : ℝ)) :=
    (hF spectral _).mono (continuousDriverPast_mono (leftRationalSequence_lt t n).le) le_rfl
  exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hm n).stronglyMeasurable).measurable

private theorem adaptedDriverPhase_eq_of_rational (F : ℝ → ℝ → BrownianDriverPath → ℝ)
    (spectral : ℝ) (B : BrownianDriverPath) (u : C(ℝ, ℝ))
    (h : ∀ q : ℚ, F spectral (q : ℝ) B = u (q : ℝ)) (t : ℝ) :
    adaptedDriverPhase F spectral t B = u t := by
  unfold adaptedDriverPhase
  simp_rw [h]
  exact (u.continuous.continuousAt.tendsto.comp (leftRationalSequence_tendsto t)).limUnder_eq

private theorem phasePathRecovery_of_rational
    (F : ℝ → ℝ → BrownianDriverPath → ℝ) (spectral : ℝ) (B : BrownianDriverPath)
    (u : C(ℝ, ℝ)) (h : ∀ q : ℚ, F spectral (q : ℝ) B = u (q : ℝ)) :
    phasePathRecovery F spectral B = u := by
  have h' : (fun q : ℚ => F spectral (q : ℝ) B) = rationalPathEvaluation u := funext h
  rw [phasePathRecovery, h', phasePathFromRationalValues_leftInverse]

private def phaseEquationPathModel : PhaseModel :=
  phaseModelWithDriverPath (0 : Measure (BrownianDriverPath × C(ℝ, ℝ))) Prod.fst
    (fun _ t p => p.2 t) (fun _ => 0)

private noncomputable def phaseEquationPathResidual
    (β δ spectral a b : ℝ) (n : ℕ) (p : BrownianDriverPath × C(ℝ, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal ((p.2 b - p.2 a -
    (∫ t in Icc a b, phaseDrift β δ spectral t (p.2 t)) -
    phaseNoiseSum phaseEquationPathModel spectral a b n p)^2)

private theorem measurable_phaseEquationPathResidual
    (β δ spectral a b : ℝ) (n : ℕ) :
    Measurable (phaseEquationPathResidual β δ spectral a b n) := by
  have hDrift : Measurable (fun p : C(ℝ, ℝ) × ℝ => phaseDrift β δ spectral p.2 (p.1 p.2)) := by
    apply Continuous.measurable
    unfold phaseDrift
    fun_prop
  have hm : Measurable
      (fun u : C(ℝ, ℝ) => ∫ t in Icc a b, phaseDrift β δ spectral t (u t)) :=
    hDrift.stronglyMeasurable.integral_prod_right'.measurable
  have hSum : Measurable (phaseNoiseSum phaseEquationPathModel spectral a b n) := by
    unfold phaseNoiseSum
    dsimp only
    apply Finset.measurable_sum
    intro i _
    let t := a + (i : ℝ) * ((b - a) / (n : ℝ))
    let s := a + ((i + 1 : ℕ) : ℝ) * ((b - a) / (n : ℝ))
    have hφ := (ContinuousMap.measurable_eval (Y := ℝ) t).comp
      (measurable_snd : Measurable (Prod.snd : BrownianDriverPath × C(ℝ, ℝ) → C(ℝ, ℝ)))
    have hB (r : ℝ) := (ContinuousMap.measurable_eval (Y := ℝ × ℝ) r).comp
      (measurable_fst : Measurable (Prod.fst : BrownianDriverPath × C(ℝ, ℝ) → BrownianDriverPath))
    have hI := (hB s).sub (hB t)
    exact (((Real.continuous_cos.measurable.comp hφ).sub_const 1).mul hI.fst).add
      ((Real.continuous_sin.measurable.comp hφ).mul hI.snd)
  unfold phaseEquationPathResidual
  have hEval (t : ℝ) := (ContinuousMap.measurable_eval (Y := ℝ) t).comp
    (measurable_snd : Measurable (Prod.snd : BrownianDriverPath × C(ℝ, ℝ) → C(ℝ, ℝ)))
  exact (((((hEval b).sub (hEval a)).sub (hm.comp measurable_snd)).sub hSum).pow_const 2).ennreal_ofReal

private noncomputable def phaseEquationResidual
    (P : PhaseModel) (β δ spectral a b : ℝ) (n : ℕ) (ω : P.Sample) : ℝ≥0∞ :=
  ENNReal.ofReal ((P.phase spectral b ω - P.phase spectral a ω -
    (∫ t in Icc a b, phaseDrift β δ spectral t (P.phase spectral t ω)) -
    phaseNoiseSum P spectral a b n ω)^2)

private theorem phaseEquationPathResidual_eq
    {P : PhaseModel} {ω : P.Sample} {p : BrownianDriverPath × C(ℝ, ℝ)}
    {spectral : ℝ}
    (hB : ∀ t, p.1 t = P.noise t ω) (hφ : ∀ t, p.2 t = P.phase spectral t ω)
    (β δ a b : ℝ) (n : ℕ) :
    phaseEquationPathResidual β δ spectral a b n p =
      phaseEquationResidual P β δ spectral a b n ω := by
  have hSum : phaseNoiseSum phaseEquationPathModel spectral a b n p =
      phaseNoiseSum P spectral a b n ω := by
    unfold phaseNoiseSum noiseIncrement
    simp only [phaseEquationPathModel, phaseModelWithDriverPath, hB, hφ]
  simp only [phaseEquationPathResidual, phaseEquationResidual, hφ, hSum]

/-- Transport a solution to another space with the same continuous driver
law. The new solution is adapted to the raw increment past, and the
terminal array laws agree for the specified countable spectral set. -/
theorem exists_driverPathPhaseSolution
    {P : PhaseModel} (hP : IsBrownianNoise P) {β δ : ℝ} (hS : SolvesPhaseSDE P β δ)
    {D : P.Sample → BrownianDriverPath} (hD : Measurable D)
    (hDAE : ∀ᵐ p ∂P.law, ∀ t, D p t = P.noise t p)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → BrownianDriverPath} (hB : Measurable B) (hLaw : μ.map B = P.law.map D)
    (η : Ω → ℝ) {ι : Type*} [Countable ι] (s : ι → ℝ) :
    ∃ φ : ℝ → ℝ → Ω → ℝ,
      SolvesPhaseSDE (phaseModelWithDriverPath μ B φ η) β δ ∧
        μ.map (fun ω i => φ (s i) 0 ω) =
          P.law.map (fun p i => P.phase (s i) 0 p) := by
  obtain ⟨F, hF, hFAE⟩ := exists_adaptedPhasePathFactors hS hDAE
  let R := phasePathRecovery F
  let φ (spectral t : ℝ) (ω : Ω) := adaptedDriverPhase F spectral t (B ω)
  let Q := phaseModelWithDriverPath μ B φ η
  have hR (spectral : ℝ) : Measurable (R spectral) := measurable_phasePathRecovery hF spectral
  have hPathP (spectral : ℝ) : ∀ᵐ p ∂P.law, ∀ t, R spectral (D p) t = P.phase spectral t p := by
    obtain ⟨U, _, hU⟩ := exists_spectralPhasePathObservation hP hS spectral
    filter_upwards [hFAE, hU] with p hp hU t
    have hREq : R spectral (D p) = U p := phasePathRecovery_of_rational F spectral (D p)
      (U p) fun q => (hp spectral (q : ℝ)).trans (hU (q : ℝ)).symm
    rw [hREq, hU]
  have hGoodSet (spectral : ℝ) : MeasurableSet {w : BrownianDriverPath |
      Tendsto (fun t => R spectral w t) atBot (𝓝 0) ∧
        ∀ q : ℚ, F spectral (q : ℝ) w = R spectral w (q : ℝ)} := by
    change MeasurableSet
      ((R spectral) ⁻¹' {u : C(ℝ, ℝ) | Tendsto (fun t => u t) atBot (𝓝 0)} ∩
        {w : BrownianDriverPath | ∀ q : ℚ, F spectral (q : ℝ) w = R spectral w (q : ℝ)})
    refine (measurableSet_continuousPath_entrance.preimage (hR spectral)).inter ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_eq_fun
      ((hF spectral (q : ℝ)).mono (continuousDriverPast_le _) le_rfl)
      ((ContinuousMap.measurable_eval (q : ℝ)).comp (hR spectral))
  have hGoodP (spectral : ℝ) : ∀ᵐ p ∂P.law,
      Tendsto (fun t => R spectral (D p) t) atBot (𝓝 0) ∧
        ∀ q : ℚ, F spectral (q : ℝ) (D p) = R spectral (D p) (q : ℝ) := by
    filter_upwards [hPathP spectral, hFAE, (hS spectral).2.1] with p hp hF hC
    exact ⟨by simpa only [hp] using hC.2,
      fun q => (hF spectral (q : ℝ)).trans (hp (q : ℝ)).symm⟩
  have hGoodQ (spectral : ℝ) : ∀ᵐ ω ∂μ,
      Tendsto (fun t => R spectral (B ω) t) atBot (𝓝 0) ∧
        ∀ q : ℚ, F spectral (q : ℝ) (B ω) = R spectral (B ω) (q : ℝ) := by
    apply (ae_map_iff hB.aemeasurable (hGoodSet spectral)).mp
    rw [hLaw]
    exact (ae_map_iff hD.aemeasurable (hGoodSet spectral)).mpr (hGoodP spectral)
  have hPathQ (spectral : ℝ) : ∀ᵐ ω ∂μ, ∀ t, φ spectral t ω = R spectral (B ω) t := by
    filter_upwards [hGoodQ spectral] with ω hω t
    exact adaptedDriverPhase_eq_of_rational F spectral (B ω) (R spectral (B ω)) hω.2 t
  refine ⟨φ, ?_, ?_⟩
  · change SolvesPhaseSDE Q β δ
    intro spectral
    refine ⟨fun t => ?_, ?_, ?_⟩
    · change @Measurable Ω ℝ (noisePast Q t) inferInstance (φ spectral t)
      rw [show noisePast Q t = (continuousDriverPast t).comap B from
        noisePast_phaseModelWithDriverPath μ B φ η t]
      exact (measurable_adaptedDriverPhase hF spectral t).comp (comap_measurable B)
    · filter_upwards [hGoodQ spectral, hPathQ spectral] with ω hω hp
      change Continuous (fun t => φ spectral t ω) ∧
        Tendsto (fun t => φ spectral t ω) atBot (𝓝 0)
      rw [funext hp]
      exact ⟨(R spectral (B ω)).continuous, hω.1⟩
    · intro a b hab
      have hLim := (hS spectral).2.2 a b hab
      change Tendsto (fun n => ∫⁻ ω, phaseEquationResidual Q β δ spectral a b n ω ∂μ)
        atTop (𝓝 0)
      apply hLim.congr
      intro n
      let e (w : BrownianDriverPath) : ℝ≥0∞ :=
        phaseEquationPathResidual β δ spectral a b n (w, R spectral w)
      have he : Measurable e :=
        (measurable_phaseEquationPathResidual β δ spectral a b n).comp
          (measurable_id.prodMk (hR spectral))
      have hQ : (fun ω => e (B ω)) =ᵐ[μ] phaseEquationResidual Q β δ spectral a b n := by
        filter_upwards [hPathQ spectral] with ω hω
        exact phaseEquationPathResidual_eq (fun _ => rfl) (fun t => (hω t).symm) β δ a b n
      have hP' : (fun p => e (D p)) =ᵐ[P.law] phaseEquationResidual P β δ spectral a b n := by
        filter_upwards [hPathP spectral, hDAE] with p hp hDp
        exact phaseEquationPathResidual_eq hDp hp β δ a b n
      change (∫⁻ p, phaseEquationResidual P β δ spectral a b n p ∂P.law) = _
      rw [← lintegral_congr_ae hP', ← lintegral_congr_ae hQ, ← lintegral_map he hD,
        ← lintegral_map he hB, hLaw]
  · let e (w : BrownianDriverPath) (i : ι) := R (s i) w 0
    have he : Measurable e := Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval 0).comp (hR (s i))
    have hQE : e ∘ B =ᵐ[μ] fun ω i => φ (s i) 0 ω := by
      filter_upwards [ae_all_iff.2 fun i => hPathQ (s i)] with ω hω
      exact funext fun i => (hω i 0).symm
    have hPE : e ∘ D =ᵐ[P.law] fun p i => P.phase (s i) 0 p := by
      filter_upwards [ae_all_iff.2 fun i => hPathP (s i)] with p hp
      exact funext fun i => hp i 0
    rw [← Measure.map_congr hQE, ← Measure.map_congr hPE,
      ← Measure.map_map he hB, ← Measure.map_map he hD, hLaw]

end SineBetaMom

end
