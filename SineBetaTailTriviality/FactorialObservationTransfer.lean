module

public import SineBetaTailTriviality.CriticalCorrelationRepulsion

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace SineBetaTailTriviality

open SineBetaDLR SineBetaMom

/-- Finite-dimensional joint observation laws determine the complete array law. -/
theorem map_array_eq_of_finite_joint
    {Ω Ω' ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ι → E} {Y : Ω' → ι → E} (hX : Measurable X) (hY : Measurable Y)
    (hFinite : ∀ (m : ℕ) (a : Fin m → ι),
      μ.map (fun ω j => X ω (a j)) = ν.map (fun ω j => Y ω (a j))) :
    μ.map X = ν.map Y := by
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  refine ext_of_generate_finite (measurableCylinders (fun _ : ι => E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro B hB
  obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders B).mp hB
  have hProj : Measurable (fun u : ι → E => fun i : s => u i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hCyl : MeasurableSet (cylinder s T) := hProj hT
  let e := s.equivFin.symm
  let g (v : Fin s.card → E) (i : s) := v (s.equivFin i)
  have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
  let U (ω : Ω) (j : Fin s.card) := X ω (e j)
  let V (ω : Ω') (j : Fin s.card) := Y ω (e j)
  have hU : Measurable U := Measurable.of_eval fun j => (measurable_pi_apply _).comp hX
  have hV : Measurable V := Measurable.of_eval fun j => (measurable_pi_apply _).comp hY
  have hUV : μ.map U = ν.map V := hFinite s.card (fun i => (e i).val)
  have hPush := congrArg (Measure.map g) hUV
  rw [Measure.map_map hg hU, Measure.map_map hg hV] at hPush
  have hR₁ : g ∘ U = fun (ω : Ω) (i : s) => X ω i := by funext ω i; simp [g, U, e]
  have hR₂ : g ∘ V = fun (ω : Ω') (i : s) => Y ω i := by funext ω i; simp [g, V, e]
  rw [hR₁, hR₂] at hPush
  have hMX : Measurable (fun ω (i : s) => X ω i) := Measurable.of_eval fun i =>
    (measurable_pi_apply i.val).comp hX
  have hMY : Measurable (fun ω (i : s) => Y ω i) := Measurable.of_eval fun i =>
    (measurable_pi_apply i.val).comp hY
  have hSame := congrArg (fun η : Measure (s → E) => η T) hPush
  rw [Measure.map_apply hMX hT, Measure.map_apply hMY hT] at hSame
  rw [Measure.map_apply hX hCyl, Measure.map_apply hY hCyl]
  exact hSame

/-- Phase local finiteness realizes the observation as an ordinary locally
finite integer-valued configuration, with a measurable version on all samples. -/
theorem exists_measurable_phaseConfiguration {β δ : ℝ} (S : PhaseModel)
    (hS : IsPhaseModel S β δ) :
    ∃ X : S.Sample → Configuration, Measurable X ∧
      (∀ᵐ ω ∂S.law, (X ω).measure = phasePointObservation S ω) := by
  classical
  let Local (ω : S.Sample) := ∀ R : ℝ, (phasePoints S ω ∩ Icc (-R) R).Finite
  have hLocal : ∀ᵐ ω ∂S.law, Local ω := hS.2.2.2.2.2.2.2.mono fun _ h => h.2
  obtain ⟨B, hSub, hB, hBzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hLocal)
  have hOutside (ω : S.Sample) (hω : ω ∉ B) : Local ω := by
    by_contra hn
    exact hω (hSub hn)
  let X (ω : S.Sample) : Configuration := if hω : ω ∈ B then Configuration.ofTuple (fun i : Fin 0 => Fin.elim0 i)
    else ⟨phasePointObservation S ω, by
      intro A hA hAb
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hAb
      have hf : (phasePoints S ω ∩ A).Finite := (hOutside ω hω R).subset (by
        intro x hx
        exact ⟨hx.1, abs_le.mp (by simpa only [Real.norm_eq_abs] using hR x hx.2)⟩)
      refine ⟨hf.toFinset.card, ?_⟩
      rw [phasePointObservation_apply S ω hA]
      simp only [pointCount, hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]⟩
  have hMeasure : (fun ω => (X ω).measure) =
      B.piecewise (fun _ => (0 : Measure ℝ)) (phasePointObservation S) := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [X, hω, Configuration.ofTuple]
  refine ⟨X, Configuration.measurable_of_measure ?_, ?_⟩
  · rw [hMeasure]
    exact Measurable.piecewise hB measurable_const (measurable_phasePointObservation hS)
  · filter_upwards [show ∀ᵐ ω ∂S.law, ω ∉ B from by simpa [ae_iff] using hBzero] with ω hω
    simp [X, hω]

/-- Rational closed-interval joint count laws determine a configuration law. -/
theorem configuration_law_eq_of_joint_Icc_counts
    (μ ν : Measure Configuration) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hFinite : ∀ (m : ℕ) (a b : Fin m → ℚ),
      μ.map (fun γ i => γ.measure (Icc (a i : ℝ) (b i : ℝ))) =
        ν.map (fun γ i => γ.measure (Icc (a i : ℝ) (b i : ℝ)))) : μ = ν := by
  have hArray : μ.map Configuration.rationalIntervalCounts = ν.map Configuration.rationalIntervalCounts := by
    apply map_array_eq_of_finite_joint μ ν Configuration.measurable_rationalIntervalCounts
      Configuration.measurable_rationalIntervalCounts
    intro m a
    let g (v : Fin m → ℝ≥0∞) (i : Fin m) : ℕ := ⌊(v i).toReal⌋₊
    have hg : Measurable g := measurable_pi_iff.mpr fun i =>
      Nat.measurable_floor.comp ((measurable_pi_apply i).ennreal_toReal)
    have h := congrArg (Measure.map g) (hFinite m (fun i => (a i).1) (fun i => (a i).2))
    rw [Measure.map_map hg (measurable_pi_iff.mpr fun _ => Configuration.measurable_apply measurableSet_Icc),
      Measure.map_map hg (measurable_pi_iff.mpr fun _ => Configuration.measurable_apply measurableSet_Icc)] at h
    exact h
  ext B hB
  rw [Configuration.measurableSpace_eq_comap_rationalIntervalCounts] at hB
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  rw [← Measure.map_apply Configuration.measurable_rationalIntervalCounts hT,
    ← Measure.map_apply Configuration.measurable_rationalIntervalCounts hT, hArray]

/-- The actual raw DLR counting measure and the checked phase counting measure
have the same full law, beyond all finite interval-count observations. -/
theorem sineBeta_raw_pointObservation_law (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) :
    ((((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))).map Configuration.measure) =
      S.law.map (phasePointObservation S) := by
  classical
  obtain ⟨X, hX, hObs⟩ := exists_measurable_phaseConfiguration S hS
  let μ := (((sineBetaLaw β hβ) : Measure Configuration).map
    (Configuration.dilate (2*Real.pi) (by positivity)))
  have : IsProbabilityMeasure S.law := hS.1
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (Configuration.measurable_dilate (by positivity)).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (S.law.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hConfig : μ = S.law.map X := by
    apply configuration_law_eq_of_joint_Icc_counts
    intro m a b
    have hRaw : (fun γ : Configuration => fun i : Fin m => γ.measure (Icc (a i : ℝ) (b i : ℝ))) =ᵐ[μ]
        (fun γ i => γ.measure (Ioc (a i : ℝ) (b i : ℝ))) := by
      have hEnds := ae_all_iff.mpr (fun i : Fin m => sineBeta_raw_ae_measure_singleton_eq_zero β hβ (a i))
      filter_upwards [hEnds] with γ hγ
      funext i
      exact (Configuration.measure_Ioc_eq_Icc γ (a i) (b i) (hγ i)).symm
    have hPhase : (fun ω => fun i : Fin m => (X ω).measure (Icc (a i : ℝ) (b i : ℝ))) =ᵐ[S.law]
        (fun ω i => pointCount S (Ioc (a i : ℝ) (b i : ℝ)) ω) := by
      have hEnds := ae_all_iff.mpr (fun i : Fin m => ae_notMem_phasePoints hS (a i))
      filter_upwards [hObs, hEnds] with ω hω hEnds
      funext i
      rw [hω, phasePointObservation_apply S ω measurableSet_Icc]
      apply congrArg (fun A : Set ℝ => A.encard.toENNReal)
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hx,ha,hb⟩
        exact ⟨hx,lt_of_le_of_ne ha (fun he => hEnds i (he ▸ hx)),hb⟩
      · rintro ⟨hx,ha,hb⟩
        exact ⟨hx,ha.le,hb⟩
    rw [Measure.map_map (measurable_pi_iff.mpr fun _ => Configuration.measurable_apply measurableSet_Icc) hX]
    change μ.map (fun γ i => γ.measure (Icc (a i : ℝ) (b i : ℝ))) =
      S.law.map (fun ω i => (X ω).measure (Icc (a i : ℝ) (b i : ℝ)))
    rw [Measure.map_congr hRaw, Measure.map_congr hPhase]
    exact sineBeta_raw_joint_Ioc_measure_law β hβ S hS _ _
  change μ.map Configuration.measure = _
  rw [hConfig, Measure.map_map Configuration.measurable_measure hX]
  exact Measure.map_congr hObs

/-- Every measurable functional of the full raw observation transports,
including general marks depending on the exterior or the whole observation. -/
theorem sineBeta_raw_observation_function_law (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0)
    {E : Type*} [MeasurableSpace E] (F : Measure ℝ → E) (hF : Measurable F) :
    (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))).map (fun γ => F γ.measure) =
      S.law.map (fun ω => F (phasePointObservation S ω)) := by
  have h := congrArg (Measure.map F) (sineBeta_raw_pointObservation_law β hβ S hS)
  simpa only [Measure.map_map hF Configuration.measurable_measure,
    Measure.map_map hF (measurable_phasePointObservation hS), Function.comp_def] using h

/-- In particular the entire random factorial measure, in every order, has
exactly the checked phase factorial-kernel law. -/
theorem sineBeta_raw_observationFactorialKernel_law (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) (m : ℕ) :
    (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))).map
        (fun γ => observationFactorialKernel m γ.measure) =
      S.law.map (fun ω => observationFactorialKernel m (phasePointObservation S ω)) :=
  sineBeta_raw_observation_function_law β hβ S hS _ (observationFactorialKernel m).measurable

/-- The mean factorial measure of the actual raw DLR observation is exactly
the mean factorial measure on any checked phase realization. -/
theorem sineBeta_raw_mean_observationFactorialKernel (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) (m : ℕ) :
    (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))).bind
        (fun γ => observationFactorialKernel m γ.measure) =
      S.law.bind (fun ω => observationFactorialKernel m (phasePointObservation S ω)) := by
  rw [← Measure.bind_map Configuration.measurable_measure.aemeasurable
    (observationFactorialKernel m).measurable.aemeasurable,
    sineBeta_raw_pointObservation_law β hβ S hS,
    Measure.bind_map (measurable_phasePointObservation hS).aemeasurable
      (observationFactorialKernel m).measurable.aemeasurable]

/-- Arbitrary nonnegative configuration-and-tuple marks transport through the
full observation law once their factorial integrals are measurable. -/
theorem sineBeta_raw_marked_factorial_lintegral (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) (m : ℕ)
    (F : Measure ℝ → Angles m → ℝ≥0∞)
    (hG : Measurable (fun ν : Measure ℝ => ∫⁻ x, F ν x ∂observationFactorialKernel m ν)) :
    (∫⁻ γ, ∫⁻ x, F γ.measure x ∂observationFactorialKernel m γ.measure
      ∂(((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity)))) =
      ∫⁻ ω, ∫⁻ x, F (phasePointObservation S ω) x
        ∂observationFactorialKernel m (phasePointObservation S ω) ∂S.law := by
  rw [← lintegral_map hG Configuration.measurable_measure,
    sineBeta_raw_pointObservation_law β hβ S hS,
    lintegral_map hG (measurable_phasePointObservation hS)]

/-- The full mean factorial measure, on all Borel tuple sets, has exactly the
explicit checked Theorem 1.8 density. This is stronger than rectangle identities. -/
theorem sineBeta_raw_mean_factorial_eq_correlationFormula
    (β : ℝ) (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (S P : PhaseModel) (ζ : P.Sample → ℂ → ℂ)
    (hS : IsPhaseModel S β 0) (hP : IsPhaseModel P β ((m : ℝ)*β/2)) (hζ : IsZeta P ζ) :
    (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))).bind
        (fun γ => observationFactorialKernel m γ.measure) =
      volume.withDensity (fun x => ENNReal.ofReal
        (correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x)) := by
  have hRef := liValkoSecularReference_of_pointwiseDeterminant
    (liValkoPointwiseDeterminantReference_of_sharp
      (liValkoPointwiseSecularReference_of_operatorAndPhase liValkoOperatorAndPhaseReference_checked)
        prove_theorem2_11)
  have hCoupling := jacobiZetaCouplingExistence_of_liValkoSecularReference hRef
    realZeroCartwrightFactorization_checked prove_phaseCountLawUnique prove_theorem2_11
  obtain ⟨C⟩ := hCoupling β ((m : ℝ)*β/2) hβ (by positivity) P ζ hP hζ
  obtain ⟨L⟩ := sineBetaFactorialLocalLimitExistence_checked β m hβ hm S hS
  have hSq := finiteCorrelationTestSquareBound_of_uniform
    (finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11 prove_lemma2_6 prove_theorem2_11) hβ m
  rw [sineBeta_raw_mean_observationFactorialKernel β hβ S hS m]
  have hKernel : (fun ω => observationFactorialKernel m (phasePointObservation S ω)) =ᵐ[S.law] L.kernel := by
    filter_upwards [hS.2.2.2.2.2.2.2, L.realizes] with ω hω hL
    rw [observationFactorialKernel_apply_of_phaseLocalFinite S ω hω.2 m, hL]
  rw [Measure.bind_congr_right hKernel]
  exact meanFactorialMeasure_eq_withDensity_of_localLimit hm hβ hS C L prove_theorem2_11
    prove_lemma2_6 hP hζ hSq

/-- A common all-order density family has the full mean factorial-measure
identity and local Vandermonde repulsion, as well as the raw rectangle certificate.
Consequently the linear/cubic consequences in CriticalCorrelationRepulsion apply
to the very same full-density witness. -/
theorem exists_sineBeta_raw_repulsive_full_density_family (β : ℝ) (hβ : 0 < β)
    (S : PhaseModel) (hS : IsPhaseModel S β 0) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      (∀ m, 0 < m → IsCorrelationDensity S (ρ m)) ∧
      RawDisjointRectangleCorrelation
        (((sineBetaLaw β hβ) : Measure Configuration).map
          (Configuration.dilate (2*Real.pi) (by positivity))) ρ ∧
      LocalVandermondeBound β ρ ∧
      ∀ m, 0 < m →
        (((sineBetaLaw β hβ) : Measure Configuration).map
          (Configuration.dilate (2*Real.pi) (by positivity))).bind
            (fun γ => observationFactorialKernel m γ.measure) =
          volume.withDensity (fun x => ENNReal.ofReal (ρ m x)) := by
  classical
  let μ := (((sineBetaLaw β hβ) : Measure Configuration).map
    (Configuration.dilate (2*Real.pi) (by positivity)))
  have hEach (m : ℕ) : ∃ f : (Fin m → ℝ) → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧
      (0 < m → IsCorrelationDensity S f) ∧
      (0 < m → ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → ℝ,
        (∀ i, |x i| ≤ R) → f x ≤ C * pairProduct (fun i j => |x i-x j|^β)) ∧
      (0 < m → μ.bind (fun γ => observationFactorialKernel m γ.measure) =
        volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
    by_cases hm : 0 < m
    · obtain ⟨P, ζ, hP, hζ⟩ := zetaExistence_checked β ((m : ℝ)*β/2) hβ (by positivity)
      have h := theorem1_8_checked β m hm hβ S P ζ hS hP hζ
      obtain ⟨C, _, hC⟩ := h.2.1
      refine ⟨_, h.1.1, h.1.2.1, ⟨C, fun x => ?_⟩, fun _ => h.1,
        fun _ R => correlationFormula_local_vandermonde hm P ζ β _ h.2.2.2.1 R,
        fun _ => sineBeta_raw_mean_factorial_eq_correlationFormula β hβ hm S P ζ hS hP hζ⟩
      rw [abs_of_nonneg (h.1.2.1 x)]
      exact hC x
    · exact ⟨fun _ => 1, measurable_const, fun _ => zero_le_one,
        ⟨1, fun _ => by norm_num⟩, fun h => (hm h).elim,
        fun h => (hm h).elim, fun h => (hm h).elim⟩
  choose ρ hMeas hNonneg hBound hCorr hLocal hMean using hEach
  exact ⟨ρ, hMeas, hNonneg, hBound, hCorr,
    rawDisjointRectangleCorrelation_of_phase_count_law _ S hS ρ hCorr hBound
      (sineBeta_hasRawPhaseCountLaw β hβ S hS), hLocal, hMean⟩

/-- A full factorial density certificate integrates every nonnegative Borel
tuple test, including tests supported at touching or overlapping rectangles. -/
theorem factorial_lintegral_of_observation_density
    (μ : Measure Configuration) (m : ℕ) (ρ : Angles m → ℝ) (hρ : Measurable ρ)
    (hDensity : μ.bind (fun γ => observationFactorialKernel m γ.measure) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (f : Angles m → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ γ, ∫⁻ x, f x ∂observationFactorialKernel m γ.measure ∂μ) =
      ∫⁻ x, ENNReal.ofReal (ρ x) * f x := by
  have hK : Measurable (fun γ : Configuration => observationFactorialKernel m γ.measure) :=
    (observationFactorialKernel m).measurable.comp Configuration.measurable_measure
  rw [← Measure.lintegral_bind hK.aemeasurable hf.aemeasurable, hDensity,
    lintegral_withDensity_eq_lintegral_mul volume hρ.ennreal_ofReal hf]
  rfl

/-- General configuration-dependent marks dominated by a deterministic tuple
test satisfy the same factorial density estimate. No product-mark restriction
or interval-disjointness condition is imposed. -/
theorem factorial_marked_lintegral_le_observation_density
    (μ : Measure Configuration) (m : ℕ) (ρ : Angles m → ℝ) (hρ : Measurable ρ)
    (hDensity : μ.bind (fun γ => observationFactorialKernel m γ.measure) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (F : Configuration → Angles m → ℝ≥0∞)
    (f : Angles m → ℝ≥0∞) (hf : Measurable f)
    (hBound : ∀ᵐ γ ∂μ, ∀ x, F γ x ≤ f x) :
    (∫⁻ γ, ∫⁻ x, F γ x ∂observationFactorialKernel m γ.measure ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (ρ x) * f x := by
  rw [← factorial_lintegral_of_observation_density μ m ρ hρ hDensity f hf]
  exact lintegral_mono_ae (hBound.mono fun γ hγ => lintegral_mono (hγ))

end SineBetaTailTriviality

end
