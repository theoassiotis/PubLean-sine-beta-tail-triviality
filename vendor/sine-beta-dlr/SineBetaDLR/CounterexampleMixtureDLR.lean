module

public import SineBetaDLR.CounterexampleEnergy
public import SineBetaDLR.Conditioning
public import SineBetaDLR.DLRSimplicity
public import SineBetaDLR.EnergyUnitIntensity
public import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

private theorem completed_measurable_nullMeasurable {P : PointProcess} (Λ : Window) {f : Configuration → ℝ}
    (hf : @Measurable Configuration ℝ (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) inferInstance f) :
    NullMeasurable f P.toMeasure := by
  intro S hS
  obtain ⟨T,hT,hEq⟩ := hf hS
  exact ⟨T,canonicalSigma_le Λ _ hT,hEq⟩

/-- A completed canonical kernel has integrable bounded resampling averages. -/
theorem integrable_canonicalKernel_average (P : PointProcess) (Λ : Window)
    (K : Configuration → Measure Configuration)
    (hKprob : ∀ γ, IsProbabilityMeasure (K γ))
    (hK : ∀ S : Set Configuration, MeasurableSet S →
      @Measurable Configuration ℝ≥0∞ (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ))
        inferInstance (fun γ => K γ S))
    {F : Configuration → ℝ} (hF : Measurable F) (hbF : Bornology.IsBounded (range F)) :
    Integrable (fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ)
      P.toMeasure := by
  have hKM : @Measurable Configuration (@Measure Configuration Configuration.instMeasurableSpace) (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) inferInstance K :=
    Measure.measurable_of_measurable_coe K hK
  let κ := @Kernel.mk Configuration Configuration
    (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) Configuration.instMeasurableSpace K hKM
  have : @IsMarkovKernel Configuration Configuration (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) Configuration.instMeasurableSpace κ :=
    ⟨hKprob⟩
  have hout : @Measurable Configuration Configuration (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) Configuration.instMeasurableSpace
      (fun γ => γ.restrict Λ.carrierᶜ Λ.measurable.compl) := by
    have hbase : @Measurable Configuration Configuration (exteriorSigma Λ.carrier)
        Configuration.instMeasurableSpace (fun γ => γ.restrict Λ.carrierᶜ Λ.measurable.compl) := by
      rw [exteriorSigma_eq_comap_restrict Λ.measurable]
      exact comap_measurable _
    exact hbase.mono (le_trans le_sup_left le_eventuallyMeasurableSpace) le_rfl
  have hj : @Measurable (Configuration × Configuration) ℝ
      ((completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)).prod Configuration.instMeasurableSpace) inferInstance
      (fun p => F (p.2.add (p.1.restrict Λ.carrierᶜ Λ.measurable.compl))) :=
    hF.comp (Configuration.measurable_add.comp (measurable_snd.prodMk (hout.comp measurable_fst)))
  have havg : @Measurable Configuration ℝ (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) inferInstance
      (fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ) :=
    (hj.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hAE := (completed_measurable_nullMeasurable Λ havg).aemeasurable.aestronglyMeasurable
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hbF
  apply (integrable_const M).mono' hAE
  filter_upwards [] with γ
  have : IsProbabilityMeasure (K γ) := hKprob γ
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := K γ)
      (ae_of_all _ (fun η => hM (F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl))) (mem_range_self _))))

private theorem measurable_completed_piecewise_halfMixture {P Q : PointProcess}
    (Λ : Window) (D : Set Configuration) (hD : @MeasurableSet Configuration (canonicalSigma Λ) D)
    (hP : ∀ᵐ γ ∂P.toMeasure, γ ∉ D)
    (hQ : ∀ᵐ γ ∂Q.toMeasure, γ ∈ D)
    {α : Type*} [MeasurableSpace α] (f g : Configuration → α)
    (hf : @Measurable Configuration α (completedSigma P (canonicalSigma Λ) (canonicalSigma_le Λ)) inferInstance f)
    (hg : @Measurable Configuration α (completedSigma Q (canonicalSigma Λ) (canonicalSigma_le Λ)) inferInstance g) :
    @Measurable Configuration α (completedSigma (halfMixture P Q) (canonicalSigma Λ) (canonicalSigma_le Λ)) inferInstance
      (fun γ => if γ ∈ D then g γ else f γ) := by
  intro S hS
  obtain ⟨U,hU,hfU⟩ := hf hS
  obtain ⟨V,hV,hgV⟩ := hg hS
  refine ⟨(Dᶜ ∩ U) ∪ (D ∩ V), (hD.compl.inter hU).union (hD.inter hV), ?_⟩
  apply (ae_halfMixture_iff P Q _).mpr
  constructor
  · filter_upwards [hP,hfU] with γ hγ hγU
    simpa [hγ] using hγU
  · filter_upwards [hQ,hgV] with γ hγ hγV
    simpa [hγ] using hγV



/-- Canonical DLR is stable under mixing laws separated by a canonical
conditioning event in every window. The completed conditioning fields and
the real DLR integrals are transported explicitly. -/
theorem CanonicalDLR.halfMixture_of_canonical_separation {β : ℝ} {P Q : PointProcess}
    (hP : CanonicalDLR β P) (hQ : CanonicalDLR β Q)
    (hsep : ∀ Λ : Window, ∃ D : Set Configuration,
      @MeasurableSet Configuration (canonicalSigma Λ) D ∧
      (∀ᵐ γ ∂P.toMeasure, γ ∉ D) ∧ (∀ᵐ γ ∂Q.toMeasure, γ ∈ D)) :
    CanonicalDLR β (halfMixture P Q) := by
  refine ⟨hP.1, fun Λ => ?_⟩
  obtain ⟨D,hD,hPD,hQD⟩ := hsep Λ
  obtain ⟨AP,KP,hAP,hPA,hKP,hKPm,hKPA,hPI⟩ := hP.2 Λ
  obtain ⟨AQ,KQ,hAQ,hQA,hKQ,hKQm,hKQA,hQI⟩ := hQ.2 Λ
  let A := (Dᶜ ∩ AP) ∪ (D ∩ AQ)
  let K := fun γ : Configuration => if γ ∈ D then KQ γ else KP γ
  have hDm : MeasurableSet D := canonicalSigma_le Λ _ hD
  refine ⟨A,K,?_,?_,?_,?_,?_,?_⟩
  · intro R
    exact (hDm.compl.nullMeasurableSet.inter (hAP R)).union (hDm.nullMeasurableSet.inter (hAQ R))
  · apply (ae_halfMixture_iff P Q _).mpr
    constructor
    · filter_upwards [hPD,hPA] with γ hγD hγA
      exact Or.inl ⟨hγD,hγA⟩
    · filter_upwards [hQD,hQA] with γ hγD hγA
      exact Or.inr ⟨hγD,hγA⟩
  · intro γ
    by_cases hγ : γ ∈ D
    · simpa only [K, ite_eq_left hγ] using hKQ γ
    · simpa only [K, ite_eq_right hγ] using hKP γ
  · intro S hS
    have hh := measurable_completed_piecewise_halfMixture Λ D hD hPD hQD
      (fun γ => KP γ S) (fun γ => KQ γ S) (hKPm S hS) (hKQm S hS)
    have he : (fun γ => K γ S) = (fun γ => if γ ∈ D then KQ γ S else KP γ S) := by
      funext γ
      by_cases hγ : γ ∈ D <;> simp only [K, hγ, ite_true, ite_false]
    exact he.symm ▸ hh
  · intro γ hγ
    rcases hγ with hγ | hγ
    · obtain ⟨M,hM,hZ,hZT,hKM⟩ := hKPA γ hγ.2
      exact ⟨M,hM,hZ,hZT,by simpa only [K, ite_eq_right hγ.1] using hKM⟩
    · obtain ⟨M,hM,hZ,hZT,hKM⟩ := hKQA γ hγ.2
      exact ⟨M,hM,hZ,hZT,by simpa only [K, ite_eq_left hγ.1] using hKM⟩
  · intro F hF hbF
    let JP := fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂KP γ
    let JQ := fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂KQ γ
    let J := fun γ => ∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K γ
    have hJP : Integrable JP P.toMeasure :=
      integrable_canonicalKernel_average P Λ KP (fun γ => (hKP γ).1) hKPm hF hbF
    have hJQ : Integrable JQ Q.toMeasure :=
      integrable_canonicalKernel_average Q Λ KQ (fun γ => (hKQ γ).1) hKQm hF hbF
    have heP : J =ᵐ[P.toMeasure] JP := hPD.mono (fun γ hγ => by simp only [J,JP,K,ite_eq_right hγ])
    have heQ : J =ᵐ[Q.toMeasure] JQ := hQD.mono (fun γ hγ => by simp only [J,JQ,K,ite_eq_left hγ])
    have hJP' : Integrable J P.toMeasure := hJP.congr heP.symm
    have hJQ' : Integrable J Q.toMeasure := hJQ.congr heQ.symm
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hbF
    have hFP : Integrable F P.toMeasure := (integrable_const M).mono' hF.aestronglyMeasurable
      (ae_of_all _ (fun γ => hM (F γ) (mem_range_self γ)))
    have hFQ : Integrable F Q.toMeasure := (integrable_const M).mono' hF.aestronglyMeasurable
      (ae_of_all _ (fun γ => hM (F γ) (mem_range_self γ)))
    have hh : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
    change (∫ γ, F γ ∂((2 : ℝ≥0∞)⁻¹ • P.toMeasure + (2 : ℝ≥0∞)⁻¹ • Q.toMeasure)) =
      ∫ γ, J γ ∂((2 : ℝ≥0∞)⁻¹ • P.toMeasure + (2 : ℝ≥0∞)⁻¹ • Q.toMeasure)
    rw [integral_add_measure (hFP.smul_measure hh) (hFQ.smul_measure hh),
      integral_add_measure (hJP'.smul_measure hh) (hJQ'.smul_measure hh)]
    simp_rw [integral_smul_measure]
    rw [integral_congr_ae heP, integral_congr_ae heQ, hPI F hF hbF, hQI F hF hbF]


/-- Symmetric density measured only in the exterior of the current window. -/
def exteriorSymmetricDensity (Λ : Window) (γ : Configuration) (R : ℝ) : ℝ :=
  (γ.measure (Icc (-R) R \ Λ.carrier)).toReal/(2*R)

/-- Removing the bounded window changes the normalized density by a
vanishing amount, without any stochastic integrability premise. -/
theorem tendsto_exteriorDensity_difference (Λ : Window) (γ : Configuration) :
    Tendsto (fun R : ℝ => symmetricCountDensity γ R - exteriorSymmetricDensity Λ γ R)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => (γ.measure Λ.carrier).toReal/(2*R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  apply squeeze_zero' _ _ ht
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hfin := γ.measure_ne_top_of_bounded measurableSet_Icc (Metric.isBounded_Icc (-R) R)
    have he := measureReal_sdiff_add_inter (μ := γ.measure) (s := Icc (-R) R) Λ.measurable hfin
    have hfull : (γ.count (Icc (-R) R) : ℝ) = (γ.measure (Icc (-R) R)).toReal := by
      rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
      simp
    change 0 ≤ (γ.count (Icc (-R) R) : ℝ)/(2*R) - (γ.measure (Icc (-R) R \ Λ.carrier)).toReal/(2*R)
    rw [hfull, ← sub_div]
    apply div_nonneg _ (by positivity)
    dsimp only [measureReal_def] at he
    linarith [ENNReal.toReal_nonneg (a := γ.measure (Icc (-R) R ∩ Λ.carrier))]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hfin := γ.measure_ne_top_of_bounded measurableSet_Icc (Metric.isBounded_Icc (-R) R)
    have he := measureReal_sdiff_add_inter (μ := γ.measure) (s := Icc (-R) R) Λ.measurable hfin
    have hb := measureReal_mono (μ := γ.measure) (s₁ := Icc (-R) R ∩ Λ.carrier)
      (s₂ := Λ.carrier) inter_subset_right (γ.measure_ne_top_of_bounded Λ.measurable Λ.bounded)
    have hfull : (γ.count (Icc (-R) R) : ℝ) = (γ.measure (Icc (-R) R)).toReal := by
      rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
      simp
    change (γ.count (Icc (-R) R) : ℝ)/(2*R) - (γ.measure (Icc (-R) R \ Λ.carrier)).toReal/(2*R) ≤ _
    rw [hfull, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [measureReal_def] at he hb
    linarith

theorem tendsto_exteriorSymmetricDensity (Λ : Window) {γ : Configuration} {ρ : ℝ}
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 ρ)) :
    Tendsto (exteriorSymmetricDensity Λ γ) atTop (𝓝 ρ) := by
  have ht := hγ.sub (tendsto_exteriorDensity_difference Λ γ)
  simpa only [sub_sub_cancel, sub_zero] using ht

/-- The source's exterior density sector, using integer radii and their
corresponding total interval length. -/
def exteriorDensitySector (Λ : Window) (ρ : ℝ) : Set Configuration :=
  {γ | Tendsto (fun n : ℕ => exteriorSymmetricDensity Λ γ (n : ℝ)) atTop (𝓝 ρ)}

theorem measurableSet_exteriorDensitySector (Λ : Window) (ρ : ℝ) :
    @MeasurableSet Configuration (exteriorSigma Λ.carrier) (exteriorDensitySector Λ ρ) := by
  apply measurableSet_tendsto (𝓝 ρ)
  intro n
  let B := Icc (-(n : ℝ)) (n : ℝ) \ Λ.carrier
  have hB : MeasurableSet B := measurableSet_Icc.diff Λ.measurable
  have hb : Bornology.IsBounded B := (Metric.isBounded_Icc _ _).subset sdiff_subset
  have hs : B ⊆ Λ.carrierᶜ := sdiff_subset_compl _ _
  let i : {B : Set ℝ // MeasurableSet B ∧ Bornology.IsBounded B ∧ B ⊆ Λ.carrierᶜ} := ⟨B,hB,hb,hs⟩
  have hEval : @Measurable Configuration ℝ≥0∞ (exteriorSigma Λ.carrier) inferInstance
      (fun γ => γ.measure B) :=
    (comap_measurable (fun γ : Configuration => γ.measure B)).iSup' i
  exact hEval.ennreal_toReal.div_const (2*(n : ℝ))

theorem mem_exteriorDensitySector_of_tendsto (Λ : Window) {γ : Configuration} {ρ : ℝ}
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 ρ)) : γ ∈ exteriorDensitySector Λ ρ :=
  (tendsto_exteriorSymmetricDensity Λ hγ).comp tendsto_natCast_atTop_atTop

theorem empty_not_mem_exteriorDensitySector_two (Λ : Window) :
    Configuration.empty ∉ exteriorDensitySector Λ 2 := by
  intro h
  have ht : Tendsto (fun n : ℕ => exteriorSymmetricDensity Λ Configuration.empty (n : ℝ)) atTop (𝓝 0) := by
    simp [exteriorSymmetricDensity]
  have he : (0 : ℝ) = 2 := tendsto_nhds_unique ht h
  norm_num at he

/-- The exact source mixture is canonical DLR. Its conditional kernel is
patched on the exterior-measurable density-two sector for each window. -/
theorem CanonicalDLR.vacuumCompressionMixture {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P)
    (hDensity : ∀ᵐ γ ∂P.toMeasure, Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) :
    CanonicalDLR β (vacuumCompressionMixture P) := by
  apply CanonicalDLR.halfMixture_of_canonical_separation (vacuumProcess_canonicalDLR hP.1)
    (hP.compress (by norm_num : 0 < (2 : ℕ)))
  intro Λ
  refine ⟨exteriorDensitySector Λ 2, ?_, ?_, ?_⟩
  · exact (show exteriorSigma Λ.carrier ≤ canonicalSigma Λ from le_sup_left) _
      (measurableSet_exteriorDensitySector Λ 2)
  · have hVac : ∀ᵐ γ ∂(vacuumProcess : Measure Configuration), γ = Configuration.empty := by
      apply ae_iff.mpr
      change Measure.dirac Configuration.empty {γ | γ = Configuration.empty}ᶜ = 0
      rw [Measure.dirac_apply' _ measurableSet_eq_empty.compl]
      simp
    exact hVac.mono (fun γ hγ => hγ ▸ empty_not_mem_exteriorDensitySector_two Λ)
  · apply (Configuration.compressionEquiv (by norm_num : 0 < (2 : ℕ))).measurableEmbedding.ae_map_iff.mpr
    apply hDensity.mono
    intro γ hγ
    apply mem_exteriorDensitySector_of_tendsto Λ
    have ht : Tendsto (symmetricCountDensity (γ.compress 2 (by norm_num))) atTop (𝓝 (2 : ℝ)) := by
      simpa using tendsto_symmetricCountDensity_compress (by norm_num : 0 < (2 : ℕ)) hγ
    exact ht

/-- The complete source Section 9.4 counterexample package, with no
conditional premise about the mixture's DLR law. -/
theorem vacuumCompressionMixture_counterexample_full {q β : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess} (hDLR : CanonicalDLR β P) (hS : IsStationary P) (hI : UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂P.toMeasure, γ.Simple)
    (hDensity : ∀ᵐ γ ∂P.toMeasure, Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) :
    IsStationary (vacuumCompressionMixture P) ∧ UnitIntensity (vacuumCompressionMixture P) ∧
      (∀ᵐ γ ∂(vacuumCompressionMixture P : Measure Configuration), γ.Simple) ∧
      CanonicalDLR β (vacuumCompressionMixture P) ∧
      processEnergy q (vacuumCompressionMixture P) = ⊤ ∧
      ((vacuumCompressionMixture P : Measure Configuration) ⟂ₘ P.toMeasure) :=
  vacuumCompressionMixture_counterexample hq hq₂ hS hI hSimple hDensity (hDLR.vacuumCompressionMixture hDensity)


/-- A stationary finite-energy canonical solution supplies all source-law
hypotheses needed by the Section 9.4 construction. -/
theorem vacuumCompressionMixture_counterexample_of_finiteEnergy {q β : ℝ} {P : PointProcess}
    (hq : 1 ≤ q) (hq₂ : q < 2) (hD : CanonicalDLR β P) (hS : IsStationary P)
    (hP : processEnergy q P < ⊤) :
    IsStationary (vacuumCompressionMixture P) ∧ UnitIntensity (vacuumCompressionMixture P) ∧
      (∀ᵐ γ ∂(vacuumCompressionMixture P : Measure Configuration), γ.Simple) ∧
      CanonicalDLR β (vacuumCompressionMixture P) ∧
      processEnergy q (vacuumCompressionMixture P) = ⊤ ∧
      ((vacuumCompressionMixture P : Measure Configuration) ⟂ₘ P.toMeasure) :=
  vacuumCompressionMixture_counterexample_full hq hq₂ hD hS
    (unitIntensity_of_stationary_processEnergy_lt_top hq hq₂ P hS hP) hD.ae_simple
    (ae_tendsto_symmetricCountDensity_of_processEnergy_lt_top hq hq₂ P hP)

/-- Every integer compression by at least two of a stationary finite-energy
canonical solution gives the Section 9 infinite-energy example of intensity m. -/
theorem CanonicalDLR.compress_counterexample_of_finiteEnergy {q β : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hq : 1 ≤ q) (hq₂ : q < 2) (hS : IsStationary P)
    (hP : processEnergy q P < ⊤) {m : ℕ} (hm : 0 < m) (hm₂ : 2 ≤ m) :
    IsStationary (compressProcess hm P) ∧ CanonicalDLR β (compressProcess hm P) ∧
      (∀ᵐ γ ∂(compressProcess hm P : Measure Configuration), γ.Simple) ∧
      (∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B →
        (∫⁻ γ, γ.measure B ∂(compressProcess hm P : Measure Configuration)) =
          (m : ℝ≥0∞) * volume B) ∧
      processEnergy q (compressProcess hm P) = ⊤ := by
  have hI := unitIntensity_of_stationary_processEnergy_lt_top hq hq₂ P hS hP
  have hD' := hD.compress hm
  refine ⟨hS.compress hm, hD', hD'.ae_simple, fun _ hB hBound => hI.lintegral_compress hm hB hBound, ?_⟩
  exact processEnergy_compress_eq_top_of_ae_density_one hq hq₂
    (ae_tendsto_symmetricCountDensity_of_processEnergy_lt_top hq hq₂ P hP) hm (by omega)

end
end SineBetaDLR
end
