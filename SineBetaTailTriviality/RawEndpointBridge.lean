module

public import SineBetaTailTriviality.RawFactorialBridge
public import SineBetaMom.JacobiIntervalCountCoupling

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Eventual exactness of a random observation gives convergence of every
measurable event probability, without any continuity-set qualification. -/
theorem tendsto_map_apply_of_ae_eventually_eq
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hExact : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X n ω = Y ω)
    {B : Set E} (hB : MeasurableSet B) :
    Tendsto (fun n => μ.map (X n) B) atTop (𝓝 (μ.map Y B)) := by
  let F (n : ℕ) (ω : Ω) : ℝ≥0∞ := B.indicator (fun _ => 1) (X n ω)
  let f (ω : Ω) : ℝ≥0∞ := B.indicator (fun _ => 1) (Y ω)
  have hFm (n : ℕ) : Measurable (F n) := (measurable_const.indicator hB).comp (hX n)
  have hBound (n : ℕ) : F n ≤ᵐ[μ] (fun _ => (1 : ℝ≥0∞)) := ae_of_all _ fun ω => by
    dsimp [F]
    by_cases h : X n ω ∈ B <;> simp [h]
  have hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hExact] with ω hω
    have he : (fun n => F n ω) =ᶠ[atTop] (fun _ => f ω) := hω.mono fun n hn => by simp [F, f, hn]
    exact tendsto_const_nhds.congr' he.symm
  have ht := tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞)) hFm hBound
    (by simp) hLim
  have hEval (g : Ω → E) (hg : Measurable g) :
      (∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (g ω) ∂μ) = μ.map g B := by
    rw [Measure.map_apply hg hB]
    change (∫⁻ ω, (g ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) = _
    simp [lintegral_indicator (hg hB)]
  simpa only [F, f, hEval _ hY, hEval _ (hX _)] using ht

/-- Two common-space limits of the same eventual sequence of finite
observation laws have the same limiting law. -/
theorem map_eq_of_common_eventually_exact_laws
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure Ω') [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : ℕ → Ω → E} {X' : ℕ → Ω' → E} {Y : Ω → E} {Y' : Ω' → E}
    (hX : ∀ n, Measurable (X n)) (hX' : ∀ n, Measurable (X' n))
    (hY : Measurable Y) (hY' : Measurable Y')
    (hExact : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X n ω = Y ω)
    (hExact' : ∀ᵐ ω ∂ν, ∀ᶠ n : ℕ in atTop, X' n ω = Y' ω)
    (hFinite : ∀ᶠ n : ℕ in atTop, μ.map (X n) = ν.map (X' n)) :
    μ.map Y = ν.map Y' := by
  ext B hB
  have h₁ := tendsto_map_apply_of_ae_eventually_eq μ hX hY hExact hB
  have h₂ := tendsto_map_apply_of_ae_eventually_eq ν hX' hY' hExact' hB
  exact tendsto_nhds_unique h₁ (h₂.congr' (hFinite.mono fun n hn => congrArg (fun M => M B) hn.symm))

/-- An injectively labelled finite tuple counts its range with multiplicity one. -/
theorem ofTuple_measure_eq_range_encard {N : ℕ} (u : Fin N → ℝ)
    (hu : Function.Injective u) {A : Set ℝ} (hA : MeasurableSet A) :
    (Configuration.ofTuple u).measure A = (Set.range u ∩ A).encard.toENNReal := by
  classical
  have hRange : Set.range u ∩ A = u '' {i | u i ∈ A} := by aesop
  rw [hRange, hu.encard_image, Set.encard_eq_coe_toFinset_card]
  change (∑ i, Measure.dirac (u i)) A = _
  simp only [Measure.finsetSum_apply, Measure.dirac_apply' _ hA]
  simp only [Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]
  simp

theorem Configuration.measure_Ioc_eq_Icc (γ : Configuration) (a b : ℝ)
    (ha : γ.measure {a} = 0) : γ.measure (Ioc a b) = γ.measure (Icc a b) := by
  have he : Ioc a b = Icc a b ∩ {a}ᶜ := by
    ext x
    simp only [mem_Ioc, mem_inter_iff, mem_Icc, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨⟨h.1.le,h.2⟩, ne_of_gt h.1⟩
    · rintro ⟨⟨h₁,h₂⟩,hne⟩
      exact ⟨lt_of_le_of_ne h₁ (Ne.symm hne),h₂⟩
  rw [he]
  exact measure_inter_conull (by simpa using ha)

noncomputable local instance : TopologicalSpace Configuration := Configuration.vagueTopology

theorem eventually_measure_singleton_zero_of_vague
    {γs : ℕ → Configuration} {γ : Configuration}
    (h : Tendsto γs atTop (𝓝 γ)) {a : ℝ} (ha : γ.measure {a} = 0) :
    ∀ᶠ n : ℕ in atTop, (γs n).measure {a} = 0 := by
  obtain ⟨r, hr, hBall⟩ := γ.exists_ball_measure_zero_of_singleton_zero ha
  let d := r/2
  have hd : 0 < d := half_pos hr
  have hSub : Icc (a-d) (a+d) ⊆ Metric.ball a r := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [d] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hZero : γ.measure (Icc (a-d) (a+d)) = 0 := measure_mono_null hSub hBall
  have hLeft : γ.measure {a-d} = 0 := measure_mono_null
    (show {a-d} ⊆ Icc (a-d) (a+d) from singleton_subset_iff.mpr ⟨le_rfl,by linarith⟩) hZero
  have hRight : γ.measure {a+d} = 0 := measure_mono_null
    (show {a+d} ⊆ Icc (a-d) (a+d) from singleton_subset_iff.mpr ⟨by linarith,le_rfl⟩) hZero
  filter_upwards [Configuration.eventually_count_Icc_eq h hLeft hRight] with n hn
  have hnZero : (γs n).measure (Icc (a-d) (a+d)) = 0 := by
    rw [(γs n).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hn,
      ← γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hZero]
  exact measure_mono_null (show {a} ⊆ Icc (a-d) (a+d) from singleton_subset_iff.mpr ⟨by linarith,by linarith⟩) hnZero

theorem eventually_measure_Ioc_eq_of_vague
    {γs : ℕ → Configuration} {γ : Configuration}
    (h : Tendsto γs atTop (𝓝 γ)) {a b : ℝ}
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    ∀ᶠ n : ℕ in atTop, (γs n).measure (Ioc a b) = γ.measure (Ioc a b) := by
  filter_upwards [Configuration.eventually_count_Icc_eq h ha hb,
    eventually_measure_singleton_zero_of_vague h ha] with n hn hnAtom
  rw [Configuration.measure_Ioc_eq_Icc (γs n) a b hnAtom, Configuration.measure_Ioc_eq_Icc γ a b ha,
    (γs n).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hn,
    ← γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]

/-- Raw `2π`-scaled interval-measure observation on the DLR carrier. -/
noncomputable def rawIocObservation {m : ℕ} (a b : Fin m → ℝ)
    (γ : Configuration) : Fin m → ℝ≥0∞ := fun i =>
  (γ.dilate (2*Real.pi) (by positivity)).measure (Ioc (a i) (b i))

theorem measurable_rawIocObservation {m : ℕ} (a b : Fin m → ℝ) :
    Measurable (rawIocObservation a b) := measurable_pi_iff.mpr fun i =>
  (Configuration.measurable_apply measurableSet_Ioc).comp (Configuration.measurable_dilate (by positivity))

noncomputable def finiteRawIocObservation {m N : ℕ} (a b : Fin m → ℝ)
    (θ : Fin N → ℝ) : Fin m → ℝ≥0∞ := fun i =>
  SineBetaMom.finiteScaledIntervalCount (a i) (b i) θ

theorem measurable_finiteRawIocObservation (m N : ℕ) (a b : Fin m → ℝ) :
    Measurable (finiteRawIocObservation (N := N) a b) := measurable_pi_iff.mpr fun i =>
  SineBetaMom.measurable_finiteScaledIntervalCount N (a i) (b i)

/-- The angular-law comparison identifies the entire finite joint count law,
not only each separate marginal. -/
theorem finite_raw_joint_count_law_eq {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N)
    {m : ℕ} (a b : Fin m → ℝ) :
    (circularConfigurationLaw β N).map (rawIocObservation a b) =
      (SineBetaMom.circularLaw β N).map (finiteRawIocObservation (N := N) a b) := by
  rw [circularConfigurationLaw, labelledCircularLaw_eq_momentCircularLaw hβ N,
    Measure.map_map (measurable_rawIocObservation a b) (measurable_circularConfigurationTuple N)]
  apply Measure.map_congr
  have hInj := ae_labelledCircularLaw_injective β N
  rw [labelledCircularLaw_eq_momentCircularLaw hβ N] at hInj
  filter_upwards [hInj] with θ hθ
  funext i
  change ((Configuration.ofTuple (fun j => (N : ℝ)/(2*Real.pi)*θ j)).dilate
    (2*Real.pi) (by positivity)).measure (Ioc (a i) (b i)) = _
  rw [Configuration.dilate_ofTuple]
  have he : (fun j => (2*Real.pi) * ((N : ℝ)/(2*Real.pi)*θ j)) =
      (fun j => (N : ℝ)*θ j) := by funext j; field_simp
  rw [he, ofTuple_measure_eq_range_encard _
    (fun j k hjk => hθ ((mul_left_cancel₀ (by exact_mod_cast hN.ne') hjk))) measurableSet_Ioc]
  rfl

theorem rawIocObservation_apply {m : ℕ} (a b : Fin m → ℝ) (γ : Configuration) (i : Fin m) :
    rawIocObservation a b γ i = γ.measure (Ioc (a i/(2*Real.pi)) (b i/(2*Real.pi))) := by
  change (γ.measure.map (fun x : ℝ => (2*Real.pi)*x)) (Ioc (a i) (b i)) = _
  have hf : Measurable (fun x : ℝ => (2*Real.pi)*x) := measurable_id.const_mul _
  rw [Measure.map_apply hf measurableSet_Ioc]
  congr 1
  ext x
  change (a i < (2*Real.pi)*x ∧ (2*Real.pi)*x ≤ b i) ↔
    (a i/(2*Real.pi) < x ∧ x ≤ b i/(2*Real.pi))
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h₁),
      (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h₂)⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by simpa [mul_comm] using (div_lt_iff₀ (by positivity)).mp h₁,
      by simpa [mul_comm] using (le_div_iff₀ (by positivity)).mp h₂⟩

/-- The native DLR coupling is eventually exact jointly for every finite
family of raw half-open interval observations. -/
theorem native_rawIocObservation_eventually_exact (β : ℝ) (hβ : 0 < β)
    {m : ℕ} (a b : Fin m → ℝ) :
    ∀ᵐ ω ∂(OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw β hβ
      nativeZeroHPParameter : Measure OV.InterlacingArray),
      ∀ᶠ n : ℕ in atTop,
        rawIocObservation a b (nativeHuaPickrellCayleyRow n ω) =
          rawIocObservation a b (nativeHuaPickrellCayleyBoundary ω) := by
  let μ := (OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw β hβ
    nativeZeroHPParameter : Measure OV.InterlacingArray)
  have hI := (isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ
  have hEnds (z : ℝ) : ∀ᵐ ω ∂μ, (nativeHuaPickrellCayleyBoundary ω).measure {z} = 0 := by
    exact ae_of_ae_map measurable_nativeHuaPickrellCayleyBoundary.aemeasurable
      (ae_measure_singleton_eq_zero hI z)
  have hEach (i : Fin m) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      rawIocObservation a b (nativeHuaPickrellCayleyRow n ω) i =
        rawIocObservation a b (nativeHuaPickrellCayleyBoundary ω) i := by
    filter_upwards [nativeHuaPickrellCayleyRow_ae_tendsto β hβ,
      hEnds (a i/(2*Real.pi)), hEnds (b i/(2*Real.pi))] with ω hω ha hb
    simpa only [rawIocObservation_apply] using eventually_measure_Ioc_eq_of_vague hω ha hb
  filter_upwards [ae_all_iff.mpr hEach] with ω hω
  filter_upwards [eventually_all.mpr hω] with n hn
  exact funext hn

/-- The actual raw Sineβ law and a checked phase model have the same
joint half-open interval-count laws, via their common exact finite circular laws. -/
theorem sineBeta_raw_joint_Ioc_measure_law (β : ℝ) (hβ : 0 < β)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0)
    {m : ℕ} (a b : Fin m → ℝ) :
    ((((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))).map
        (fun γ i => γ.measure (Ioc (a i) (b i)))) =
      S.law.map (fun ω i => SineBetaMom.pointCount S (Ioc (a i) (b i)) ω) := by
  obtain ⟨C⟩ := SineBetaMom.exists_jacobiIntervalCountCoupling hβ (show 0 ≤ (0 : ℝ) by rfl) hS
  let μ := (OrbitalBetaRandomEntire.nativeHuaPickrellArrayLaw β hβ
    nativeZeroHPParameter : Measure OV.InterlacingArray)
  have : IsProbabilityMeasure S.law := hS.1
  have : IsProbabilityMeasure C.law := ⟨by
    simpa only [C.phaseLaw.map_eq, measure_univ, preimage_univ] using
      (Measure.map_apply (μ := C.law) C.phaseLaw.measurable (MeasurableSet.univ (α := S.Sample))).symm⟩
  have hAngles (n : ℕ) : Measurable (C.angles n) := by
    cases n with
    | zero => exact measurable_of_subsingleton_codomain _
    | succ n => exact (C.finiteLaw (n+1) (Nat.succ_pos n)).measurable
  let G : S.Sample → (Fin m → ℝ≥0∞) := fun ω i => SineBetaMom.pointCount S (Ioc (a i) (b i)) ω
  have hG : Measurable G := measurable_pi_iff.mpr fun i => hS.2.2.2.2.2.2.1 _ measurableSet_Ioc
  have hPhaseExact : ∀ᵐ ω ∂C.law, ∀ᶠ n : ℕ in atTop,
      finiteRawIocObservation a b (C.angles n ω) = G (C.phaseSample ω) := by
    have hAll := ae_all_iff.mpr (fun i : Fin m => C.intervalExact (a i) (b i))
    filter_upwards [hAll] with ω hω
    filter_upwards [eventually_all.mpr hω] with n hn
    exact funext hn
  have hFinite : ∀ᶠ n : ℕ in atTop,
      μ.map (fun ω => rawIocObservation a b (nativeHuaPickrellCayleyRow n ω)) =
        C.law.map (fun ω => finiteRawIocObservation a b (C.angles n ω)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change μ.map (rawIocObservation a b ∘ nativeHuaPickrellCayleyRow n) =
      C.law.map (finiteRawIocObservation a b ∘ C.angles n)
    rw [← Measure.map_map (measurable_rawIocObservation a b) (measurable_nativeHuaPickrellCayleyRow n),
      nativeHuaPickrellCayleyRow_law β hβ n, finite_raw_joint_count_law_eq hβ hn,
      ← Measure.map_map (measurable_finiteRawIocObservation m n a b) (hAngles n),
      (C.finiteLaw n hn).map_eq, SineBetaMom.jacobiLaw_zero_eq_circularLaw β n]
  have hEq := map_eq_of_common_eventually_exact_laws μ C.law
    (fun n => (measurable_rawIocObservation a b).comp (measurable_nativeHuaPickrellCayleyRow n))
    (fun n => (measurable_finiteRawIocObservation m n a b).comp (hAngles n))
    ((measurable_rawIocObservation a b).comp measurable_nativeHuaPickrellCayleyBoundary)
    (hG.comp C.phaseLaw.measurable) (native_rawIocObservation_eventually_exact β hβ a b)
    hPhaseExact hFinite
  have hEval : Measurable (fun γ : Configuration => fun i : Fin m => γ.measure (Ioc (a i) (b i))) :=
    measurable_pi_iff.mpr fun i => Configuration.measurable_apply measurableSet_Ioc
  rw [Measure.map_map hEval (Configuration.measurable_dilate (by positivity))]
  change ((sineBetaLaw β hβ) : Measure Configuration).map (rawIocObservation a b) = _
  rw [← show μ.map nativeHuaPickrellCayleyBoundary = (sineBetaLaw β hβ : Measure Configuration) from rfl,
    Measure.map_map (measurable_rawIocObservation a b) measurable_nativeHuaPickrellCayleyBoundary,
    ← C.phaseLaw.map_eq, Measure.map_map hG C.phaseLaw.measurable]
  exact hEq

/-- Switching the half-open endpoint convention is harmless at null endpoints. -/
theorem measure_Ico_eq_Ioc_of_endpoints {ν : Measure ℝ} {a b : ℝ}
    (ha : ν {a} = 0) (hb : ν {b} = 0) : ν (Ico a b) = ν (Ioc a b) := by
  have hco : Ico a b = Icc a b ∩ {b}ᶜ := by
    ext x
    simp only [mem_Ico, mem_inter_iff, mem_Icc, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro h; exact ⟨⟨h.1,h.2.le⟩, ne_of_lt h.2⟩
    · rintro ⟨⟨h₁,h₂⟩,hne⟩; exact ⟨h₁,lt_of_le_of_ne h₂ hne⟩
  have hoc : Ioc a b = Icc a b ∩ {a}ᶜ := by
    ext x
    simp only [mem_Ioc, mem_inter_iff, mem_Icc, mem_compl_iff, mem_singleton_iff]
    constructor
    · intro h; exact ⟨⟨h.1.le,h.2⟩, ne_of_gt h.1⟩
    · rintro ⟨⟨h₁,h₂⟩,hne⟩; exact ⟨lt_of_le_of_ne h₁ (Ne.symm hne),h₂⟩
  rw [hco, hoc, measure_inter_conull (by simpa using hb),
    measure_inter_conull (by simpa using ha)]

theorem sineBeta_raw_ae_measure_singleton_eq_zero (β : ℝ) (hβ : 0 < β) (z : ℝ) :
    ∀ᵐ γ ∂(((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))), γ.measure {z} = 0 := by
  apply (ae_map_iff (Configuration.measurable_dilate (by positivity)).aemeasurable
    (measurableSet_eq_fun (Configuration.measurable_apply (measurableSet_singleton z)) measurable_const)).mpr
  filter_upwards [ae_measure_singleton_eq_zero
    ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ) (z/(2*Real.pi))] with γ hγ
  change (γ.measure.map (fun x : ℝ => (2*Real.pi)*x)) {z} = 0
  have hf : Measurable (fun x : ℝ => (2*Real.pi)*x) := measurable_id.const_mul _
  rw [Measure.map_apply hf (measurableSet_singleton z)]
  have he : (fun x : ℝ => (2*Real.pi)*x) ⁻¹' {z} = {z/(2*Real.pi)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => (eq_div_iff (by positivity)).mpr (by simpa [mul_comm] using h),
      fun h => by simpa [mul_comm] using (eq_div_iff (by positivity)).mp h⟩
  rw [he, hγ]

/-- The checked DLR limit and the checked phase model agree on every finite
family of bounded half-open counts in raw intensity `1/(2π)` coordinates. -/
theorem sineBeta_hasRawPhaseCountLaw (β : ℝ) (hβ : 0 < β)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0) :
    HasRawPhaseCountLaw (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))) S := by
  intro m I
  let μ := (((sineBetaLaw β hβ) : Measure Configuration).map
    (Configuration.dilate (2*Real.pi) (by positivity)))
  have hRaw : (fun γ : Configuration => fun i => (γ.count (I i).carrier : ℝ≥0∞)) =ᵐ[μ]
      (fun γ i => γ.measure (Ioc (I i).lower (I i).upper)) := by
    have hEnds := ae_all_iff.mpr (fun i : Fin m =>
      (sineBeta_raw_ae_measure_singleton_eq_zero β hβ (I i).lower).and
        (sineBeta_raw_ae_measure_singleton_eq_zero β hβ (I i).upper))
    filter_upwards [hEnds] with γ hγ
    funext i
    rw [← γ.measure_eq_count (I i).measurableSet_carrier (I i).bounded_carrier]
    exact measure_Ico_eq_Ioc_of_endpoints (hγ i).1 (hγ i).2
  have hPhase : (fun ω i => SineBetaMom.pointCount S (I i).carrier ω) =ᵐ[S.law]
      (fun ω i => SineBetaMom.pointCount S (Ioc (I i).lower (I i).upper) ω) := by
    have hEnds := ae_all_iff.mpr (fun i : Fin m =>
      (SineBetaMom.ae_notMem_phasePoints hS (I i).lower).and
        (SineBetaMom.ae_notMem_phasePoints hS (I i).upper))
    filter_upwards [hEnds] with ω hω
    funext i
    apply congrArg (fun A : Set ℝ => A.encard.toENNReal)
    ext x
    simp only [ClusterInterval.carrier, mem_inter_iff, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨hx,ha,hb⟩
      exact ⟨hx,lt_of_le_of_ne ha (fun he => (hω i).1 (he ▸ hx)),hb.le⟩
    · rintro ⟨hx,ha,hb⟩
      exact ⟨hx,ha.le,lt_of_le_of_ne hb (fun he => (hω i).2 (he ▸ hx))⟩
  rw [Measure.map_congr hRaw, Measure.map_congr hPhase]
  exact sineBeta_raw_joint_Ioc_measure_law β hβ S hS _ _

/-- All-order bounded phase correlations therefore describe the actual raw
DLR count covariance, with no additional endpoint identification premise. -/
theorem sineBeta_exists_rawFactorialClusterIdentity (β : ℝ) (hβ : 0 < β)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      HasRawFactorialClusterIdentity (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) ρ :=
  sineBeta_exists_rawFactorialClusterIdentity_of_phase_count_law β hβ S hS
    (sineBeta_hasRawPhaseCountLaw β hβ S hS)

/-- A raw factorial covariance identity exists for the actual DLR limit. -/
theorem sineBeta_exists_rawFactorialClusterIdentity_unconditional (β : ℝ) (hβ : 0 < β) :
    ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      HasRawFactorialClusterIdentity (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) ρ := by
  obtain ⟨S, hS⟩ := SineBetaMom.phaseExistence_checked β 0 hβ le_rfl
  exact sineBeta_exists_rawFactorialClusterIdentity β hβ S hS

/-- A specified checked phase-correlation family transfers to the actual DLR
covariance. This lets a quantitative estimate retain its original family. -/
theorem sineBeta_hasRawFactorialClusterIdentity_of_phase_correlations
    (β : ℝ) (hβ : 0 < β) (S : SineBetaMom.PhaseModel)
    (hS : SineBetaMom.IsPhaseModel S β 0)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hMeas : ∀ m, Measurable (ρ m)) (hNonneg : ∀ m x, 0 ≤ ρ m x)
    (hBound : ∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C)
    (hCorr : ∀ m, 0 < m → SineBetaMom.IsCorrelationDensity S (ρ m)) :
    HasRawFactorialClusterIdentity (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))) ρ :=
  hasRawFactorialClusterIdentity_of_disjoint_rectangles _
    (rawScaledMeasure_stationary ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
      (2*Real.pi) (by positivity)) ρ hMeas hNonneg hBound
    (rawDisjointRectangleCorrelation_of_phase_count_law _ S hS ρ hCorr hBound
      (sineBeta_hasRawPhaseCountLaw β hβ S hS))

/-- For a checked phase-correlation family, the quantitative Dumaz–Malvy bound
is sufficient by itself; the raw/unit endpoint comparison is checked above. -/
theorem sineBeta_countClusterDecay_of_phase_dumazMalvy (β : ℝ) (hβ : 0 < β)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hMeas : ∀ m, Measurable (ρ m)) (hNonneg : ∀ m x, 0 ≤ ρ m x)
    (hBound : ∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C)
    (hCorr : ∀ m, 0 < m → SineBetaMom.IsCorrelationDensity S (ρ m))
    (hDecay : DumazMalvyTheorem12Bound β ρ) : CountClusterDecay (sineBetaLaw β hβ) :=
  sineBeta_countClusterDecay_of_dumazMalvy_theorem12 β hβ ρ
    (sineBeta_hasRawFactorialClusterIdentity_of_phase_correlations β hβ S hS
      ρ hMeas hNonneg hBound hCorr) hDecay

end SineBetaTailTriviality

end
