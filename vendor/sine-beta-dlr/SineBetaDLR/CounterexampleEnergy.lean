module

public import SineBetaDLR.FieldDensity
public import SineBetaDLR.CompressionIntensity
public import SineBetaDLR.ProcessEnergySemantics
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.MeasureTheory.Measure.MutuallySingular

@[expose] public section

open Filter MeasureTheory Set Function
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Any existing density other than one excludes finite point energy. -/
theorem pointEnergy_eq_top_of_density_ne_one {q ρ : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {γ : Configuration} (hρ : Tendsto (symmetricCountDensity γ) atTop (𝓝 ρ))
    (hρ1 : ρ ≠ 1) : pointEnergy q γ = ⊤ := by
  by_contra hne
  exact hρ1 (tendsto_nhds_unique hρ
    (tendsto_symmetricCountDensity_of_pointEnergy_lt_top hq hq₂ (lt_top_iff_ne_top.mpr hne)))

/-- Equivalent pathwise obstruction using the counting measure. -/
theorem pointEnergy_eq_top_of_measureDensity_ne_one {q ρ : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {γ : Configuration}
    (hρ : Tendsto (fun R : ℝ => (γ.measure (Icc (-R) R)).toReal/(2*R)) atTop (𝓝 ρ))
    (hρ1 : ρ ≠ 1) : pointEnergy q γ = ⊤ := by
  by_contra hne
  exact hρ1 (tendsto_nhds_unique hρ
    (tendsto_symmetricMeasureDensity_of_pointEnergy_lt_top hq hq₂ (lt_top_iff_ne_top.mpr hne)))

/-- The exact symmetric interval pullback under compression. -/
theorem preimage_compress_symmetricIcc {m : ℕ} (hm : 0 < m) (R : ℝ) :
    (fun x : ℝ => integerCompressionFactor m*x) ⁻¹' Icc (-R) R =
      Icc (-((m : ℝ)*R)) ((m : ℝ)*R) := by
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  ext x
  change (-R ≤ integerCompressionFactor m*x ∧ integerCompressionFactor m*x ≤ R) ↔ _
  constructor
  · intro h
    constructor
    · have hh := mul_le_mul_of_nonneg_left h.1 hM.le
      simpa only [integerCompressionFactor, mul_neg, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] using hh
    · have hh := mul_le_mul_of_nonneg_left h.2 hM.le
      simpa only [integerCompressionFactor, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] using hh
  · intro h
    constructor
    · have hh := mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hM.le)
      simpa only [integerCompressionFactor, mul_neg, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] using hh
    · have hh := mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hM.le)
      simpa only [integerCompressionFactor, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] using hh

theorem symmetricCountDensity_compress {m : ℕ} (hm : 0 < m) (γ : Configuration) (R : ℝ) :
    symmetricCountDensity (γ.compress m hm) R =
      (m : ℝ)*symmetricCountDensity γ ((m : ℝ)*R) := by
  rw [symmetricCountDensity, Configuration.compress_count hm γ measurableSet_Icc,
    preimage_compress_symmetricIcc hm R, symmetricCountDensity]
  by_cases hR : R = 0
  · simp [hR]
  · field_simp

theorem tendsto_symmetricCountDensity_compress {m : ℕ} (hm : 0 < m)
    {γ : Configuration} {ρ : ℝ}
    (hρ : Tendsto (symmetricCountDensity γ) atTop (𝓝 ρ)) :
    Tendsto (symmetricCountDensity (γ.compress m hm)) atTop (𝓝 ((m : ℝ)*ρ)) := by
  have ht := (hρ.comp (tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hm))).const_mul (m : ℝ)
  have he : symmetricCountDensity (γ.compress m hm) =
      (fun R : ℝ => (m : ℝ)*symmetricCountDensity γ ((m : ℝ)*R)) :=
    funext (symmetricCountDensity_compress hm γ)
  rw [he]
  simpa only [Function.comp_def, id_eq] using ht

/-- A density-one path has infinite energy after nontrivial integer compression. -/
theorem pointEnergy_compress_eq_top_of_density_one {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {γ : Configuration} (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) : pointEnergy q (γ.compress m hm) = ⊤ := by
  apply pointEnergy_eq_top_of_density_ne_one hq hq₂
    (by simpa only [mul_one] using tendsto_symmetricCountDensity_compress hm hγ)
  exact_mod_cast hm1

/-- Finite-energy paths give the preceding density premise automatically. -/
theorem pointEnergy_compress_eq_top_of_pointEnergy_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {γ : Configuration} (hγ : pointEnergy q γ < ⊤)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) : pointEnergy q (γ.compress m hm) = ⊤ :=
  pointEnergy_compress_eq_top_of_density_one hq hq₂
    (tendsto_symmetricCountDensity_of_pointEnergy_lt_top hq hq₂ hγ) hm hm1

/-- An almost surely infinite point energy gives exactly infinite signed
process energy. No global energy measurability premise is needed here. -/
theorem processEnergy_eq_top_of_ae_pointEnergy_eq_top {q : ℝ} {P : PointProcess}
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), pointEnergy q γ = ⊤) : processEnergy q P = ⊤ := by
  unfold processEnergy
  rw [lintegral_congr_ae (hP.mono (fun _ h => congrArg EReal.toENNReal h)),
    lintegral_congr_ae (hP.mono (fun _ h => congrArg (fun x : EReal => (-x).toENNReal) h))]
  simp

/-- Compression of an almost surely density-one law has infinite energy.
This does not use stationarity, DLR, or an intensity-transfer assumption. -/
theorem processEnergy_compress_eq_top_of_ae_density_one {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess}
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) : processEnergy q (compressProcess hm P) = ⊤ := by
  apply processEnergy_eq_top_of_ae_pointEnergy_eq_top
  exact (Configuration.compressionEquiv hm).measurableEmbedding.ae_map_iff.mpr
    (hP.mono (fun γ hγ => pointEnergy_compress_eq_top_of_density_one hq hq₂ hγ hm hm1))

theorem processEnergy_compress_eq_top_of_ae_pointEnergy_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess} (hP : ∀ᵐ γ ∂(P : Measure Configuration), pointEnergy q γ < ⊤)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) : processEnergy q (compressProcess hm P) = ⊤ :=
  processEnergy_compress_eq_top_of_ae_density_one hq hq₂
    (hP.mono (fun _ hγ => tendsto_symmetricCountDensity_of_pointEnergy_lt_top hq hq₂ hγ)) hm hm1

/-- Process-energy formulation. The measurability and finite real lower
bound required to pass from signed expectation to almost sure finiteness
are stated explicitly. -/
theorem processEnergy_compress_eq_top_of_processEnergy_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess} (B : ℝ)
    (hw : AEMeasurable (pointEnergy q) (P : Measure Configuration))
    (hB : ∀ γ, (B : EReal) ≤ pointEnergy q γ) (hP : processEnergy q P < ⊤)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) : processEnergy q (compressProcess hm P) = ⊤ := by
  apply processEnergy_compress_eq_top_of_ae_pointEnergy_lt_top hq hq₂ _ hm hm1
  exact (pointEnergy_ae_eq_coe_toReal q P B hw hB hP).mono
    (fun γ hγ => hγ ▸ EReal.coe_lt_top _)

/-- Section 9's compressed stationary DLR counterexamples, conditional only
on an explicit almost sure density-one premise for the input law. -/
theorem CanonicalDLR.compress_stationary_infiniteEnergy {q β : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess} (hD : CanonicalDLR β P) (hS : IsStationary P)
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) :
    IsStationary (compressProcess hm P) ∧ CanonicalDLR β (compressProcess hm P) ∧
      processEnergy q (compressProcess hm P) = ⊤ :=
  ⟨hS.compress hm, hD.compress hm, processEnergy_compress_eq_top_of_ae_density_one hq hq₂ hP hm hm1⟩


/-- Equal mixture of two point-process laws. -/
def halfMixture (P Q : PointProcess) : PointProcess :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (P : Measure Configuration) + (2 : ℝ≥0∞)⁻¹ • (Q : Measure Configuration),
    ⟨by
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)⟩⟩

@[simp] theorem halfMixture_toMeasure (P Q : PointProcess) :
    (halfMixture P Q : Measure Configuration) =
      (2 : ℝ≥0∞)⁻¹ • (P : Measure Configuration) + (2 : ℝ≥0∞)⁻¹ • (Q : Measure Configuration) := rfl

/-- The exact mixture in v1 Section 9.4. -/
def vacuumCompressionMixture (P : PointProcess) : PointProcess :=
  halfMixture vacuumProcess (compressProcess (by norm_num : 0 < (2 : ℕ)) P)

theorem ae_halfMixture_iff (P Q : PointProcess) (p : Configuration → Prop) :
    (∀ᵐ γ ∂(halfMixture P Q : Measure Configuration), p γ) ↔
      (∀ᵐ γ ∂(P : Measure Configuration), p γ) ∧ (∀ᵐ γ ∂(Q : Measure Configuration), p γ) := by
  change (∀ᵐ γ ∂(2 : ℝ≥0∞)⁻¹ • (P : Measure Configuration) + (2 : ℝ≥0∞)⁻¹ • (Q : Measure Configuration), p γ) ↔ _
  rw [ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (by norm_num), Measure.ae_ennreal_smul_measure_iff (by norm_num)]

theorem IsStationary.halfMixture {P Q : PointProcess} (hP : IsStationary P) (hQ : IsStationary Q) :
    IsStationary (halfMixture P Q) := by
  intro t
  change ((2 : ℝ≥0∞)⁻¹ • (P : Measure Configuration) + (2 : ℝ≥0∞)⁻¹ • (Q : Measure Configuration)).map
      (Configuration.translate t) = _
  rw [Measure.map_add _ _ (Configuration.measurable_translate t),
    Measure.map_smul _ (Configuration.measurable_translate t).aemeasurable,
    Measure.map_smul _ (Configuration.measurable_translate t).aemeasurable, hP t, hQ t]
  rfl

theorem IsStationary.vacuumCompressionMixture {P : PointProcess} (hP : IsStationary P) :
    IsStationary (vacuumCompressionMixture P) :=
  vacuumProcess_stationary.halfMixture (hP.compress (by norm_num))

private theorem ae_vacuum_eq_empty : ∀ᵐ γ ∂(vacuumProcess : Measure Configuration), γ = Configuration.empty := by
  apply ae_iff.mpr
  change Measure.dirac Configuration.empty {γ | γ = Configuration.empty}ᶜ = 0
  rw [Measure.dirac_apply' _ measurableSet_eq_empty.compl]
  simp

/-- The mixture has the source's unit intensity exactly. -/
theorem UnitIntensity.vacuumCompressionMixture {P : PointProcess} (hP : UnitIntensity P) :
    UnitIntensity (vacuumCompressionMixture P) := by
  intro B hB hb
  change (∫⁻ γ, γ.measure B ∂((2 : ℝ≥0∞)⁻¹ • (vacuumProcess : Measure Configuration) +
      (2 : ℝ≥0∞)⁻¹ • (compressProcess (by norm_num : 0 < (2 : ℕ)) P : Measure Configuration))) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    hP.lintegral_compress (by norm_num : 0 < (2 : ℕ)) hB hb]
  have hz : (∫⁻ γ, γ.measure B ∂(vacuumProcess : Measure Configuration)) = 0 := by
    change (∫⁻ γ, γ.measure B ∂Measure.dirac Configuration.empty) = 0
    rw [lintegral_dirac' _ (Configuration.measurable_apply hB)]
    simp
  rw [hz]
  norm_num
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Simplicity is retained when the input law is almost surely simple. -/
theorem ae_simple_vacuumCompressionMixture {P : PointProcess}
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    ∀ᵐ γ ∂(vacuumCompressionMixture P : Measure Configuration), γ.Simple := by
  apply (ae_halfMixture_iff _ _ _).mpr
  constructor
  · exact ae_vacuum_eq_empty.mono (fun _ h => h ▸ Configuration.empty_simple)
  · exact (Configuration.compressionEquiv (by norm_num : 0 < (2 : ℕ))).measurableEmbedding.ae_map_iff.mpr
      (hP.mono (fun γ hγ => (Configuration.compress_simple_iff (by norm_num) γ).mpr hγ))

/-- Both components of the source mixture have infinite point energy. -/
theorem ae_pointEnergy_vacuumCompressionMixture_eq_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess}
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) :
    ∀ᵐ γ ∂(vacuumCompressionMixture P : Measure Configuration), pointEnergy q γ = ⊤ := by
  apply (ae_halfMixture_iff _ _ _).mpr
  constructor
  · exact ae_vacuum_eq_empty.mono (fun _ h => h ▸ pointEnergy_empty_eq_top q)
  · exact (Configuration.compressionEquiv (by norm_num : 0 < (2 : ℕ))).measurableEmbedding.ae_map_iff.mpr
      (hP.mono (fun γ hγ => pointEnergy_compress_eq_top_of_density_one hq hq₂ hγ (by norm_num) (by norm_num)))

theorem processEnergy_vacuumCompressionMixture_eq_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess}
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) :
    processEnergy q (vacuumCompressionMixture P) = ⊤ :=
  processEnergy_eq_top_of_ae_pointEnergy_eq_top (ae_pointEnergy_vacuumCompressionMixture_eq_top hq hq₂ hP)

/-- A measurable sector used to separate the three different asymptotic
densities; only the integer-radius sequence is needed for measurability. -/
def symmetricDensitySector (ρ : ℝ) : Set Configuration :=
  {γ | Tendsto (fun n : ℕ => symmetricCountDensity γ (n : ℝ)) atTop (𝓝 ρ)}

theorem measurableSet_symmetricDensitySector (ρ : ℝ) : MeasurableSet (symmetricDensitySector ρ) := by
  apply measurableSet_tendsto (𝓝 ρ)
  intro n
  exact (((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
    (Configuration.measurable_count measurableSet_Icc)).div_const (2*(n : ℝ)))

private theorem densitySector_of_tendsto {γ : Configuration} {ρ : ℝ}
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 ρ)) : γ ∈ symmetricDensitySector ρ :=
  hγ.comp tendsto_natCast_atTop_atTop

/-- The density-one input law is singular to the source mixture supported
on densities zero and two. -/
theorem vacuumCompressionMixture_mutuallySingular {P : PointProcess}
    (hP : ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) :
    (vacuumCompressionMixture P : Measure Configuration) ⟂ₘ (P : Measure Configuration) := by
  have hnot : ∀ᵐ γ ∂(vacuumCompressionMixture P : Measure Configuration), γ ∉ symmetricDensitySector 1 := by
    apply (ae_halfMixture_iff _ _ _).mpr
    constructor
    · apply ae_vacuum_eq_empty.mono
      intro γ hγ hsector
      subst γ
      have hz : Tendsto (fun n : ℕ => symmetricCountDensity Configuration.empty (n : ℝ)) atTop (𝓝 0) := by
        simp [symmetricCountDensity, Configuration.count]
      exact zero_ne_one (tendsto_nhds_unique hz hsector)
    · apply (Configuration.compressionEquiv (by norm_num : 0 < (2 : ℕ))).measurableEmbedding.ae_map_iff.mpr
      apply hP.mono
      intro γ hγ hsector
      have ht : Tendsto (symmetricCountDensity (γ.compress 2 (by norm_num))) atTop (𝓝 2) := by
        simpa using tendsto_symmetricCountDensity_compress (by norm_num : 0 < (2 : ℕ)) hγ
      have he : (2 : ℝ) = 1 := tendsto_nhds_unique (densitySector_of_tendsto ht) hsector
      norm_num at he
  refine ⟨symmetricDensitySector 1, measurableSet_symmetricDensitySector 1, ?_, ?_⟩
  · have hz := ae_iff.mp hnot
    have he : {γ : Configuration | ¬ γ ∉ symmetricDensitySector 1} = symmetricDensitySector 1 := by
      ext γ
      simp
    rwa [he] at hz
  · exact ae_iff.mp (hP.mono (fun _ hγ => densitySector_of_tendsto hγ))

/-- All energetic, intensity, simplicity and singularity conclusions for the
exact source mixture. The conditional DLR law itself is an explicit premise
until the exterior-sector kernel patch is supplied. -/
theorem vacuumCompressionMixture_counterexample {q β : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {P : PointProcess} (hS : IsStationary P) (hI : UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (hDensity : ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    (hDLR : CanonicalDLR β (vacuumCompressionMixture P)) :
    IsStationary (vacuumCompressionMixture P) ∧ UnitIntensity (vacuumCompressionMixture P) ∧
      (∀ᵐ γ ∂(vacuumCompressionMixture P : Measure Configuration), γ.Simple) ∧
      CanonicalDLR β (vacuumCompressionMixture P) ∧
      processEnergy q (vacuumCompressionMixture P) = ⊤ ∧
      ((vacuumCompressionMixture P : Measure Configuration) ⟂ₘ (P : Measure Configuration)) :=
  ⟨hS.vacuumCompressionMixture, hI.vacuumCompressionMixture, ae_simple_vacuumCompressionMixture hSimple,
    hDLR, processEnergy_vacuumCompressionMixture_eq_top hq hq₂ hDensity,
    vacuumCompressionMixture_mutuallySingular hDensity⟩

end
end SineBetaDLR
end
