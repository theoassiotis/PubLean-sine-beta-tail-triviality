module

public import SineBetaDLR.HuaPickrellNativeLimit
public import SineBetaDLR.CircularLimitVariance
public import SineBetaDLR.CircularArcFourierVariance
public import SineBetaDLR.DLRLocalCutoffConvergence
public import SineBetaDLR.DLRExteriorRows
public import SineBetaDLR.DLRUniformRowError
public import SineBetaDLR.DLRUniformMoveFiniteTailMoment
public import SineBetaDLR.DLRUniformMovePeriodicKernel

@[expose] public section

open Filter MeasureTheory Set OrbitalBetaRandomEntire
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

local instance instVagueDLRCircularLimit : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- The periodic error and line tail vanish in expectation in this order:
take the particle rank to infinity at fixed local cutoff, then send that
cutoff to infinity. -/
theorem eventually_lintegral_clippedUniformRowError_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {β : ℝ} (hβ : 0 < β) (hVar : LinearCircularArcCountBound β)
    {X : ℕ → Ω → Configuration} (hmX : ∀ n, Measurable (X n))
    (hXLaw : ∀ n, μ.map (X n) = circularConfigurationLaw β n)
    (Λ : Window) {B : ℝ} (hB : 0 < B) (hΛ : Λ.carrier ⊆ Icc (-B) B)
    (h₀ : (0 : ℝ) ∈ Λ.carrier) (u : ℕ → Λ.carrier)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∫⁻ ω, clippedUniformRowError u
        (fun x => finiteCircularAnchoredRow n Λ (X n ω) x)
        (fun x => dlrAnchoredCutoffRow Λ (X n ω) p x) ∂μ) ≤ ENNReal.ofReal δ := by
  let A := B+1
  have hA : 0 ≤ A := by dsimp [A]; linarith
  obtain ⟨C, hC, hVC⟩ := hVar
  have hHalf : Tendsto (fun p : ℕ => (p : ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hRank : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTail := tendsto_dlrFiniteLineTailBound A B C
  have hCirc := tendsto_lintegral_dlrCircularCorrectionEnvelope hβ ⟨C, hC, hVC⟩ hB.le
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hHalf.eventually (eventually_ge_atTop A), hHalf.eventually (eventually_ge_atTop (2*B)),
    hTail.eventually (eventually_lt_nhds (half_pos hδ))]
    with p hp hpA hpB hpTail
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop p,
    hRank.eventually (eventually_ge_atTop (4*B)),
    ENNReal.tendsto_nhds_zero.mp hCirc (ENNReal.ofReal (δ/2))
      (ENNReal.ofReal_pos.mpr (half_pos hδ))] with n hn hpN hnSize hnCirc
  let E := fun γ => ENNReal.ofReal (dlrCircularCorrectionEnvelope n B γ)
  let T := fun γ => ENNReal.ofReal (dlrFiniteLineTailEnvelope A B p n γ)
  have hE : Measurable E := (measurable_dlrCircularCorrectionEnvelope n B).ennreal_ofReal
  have hT : Measurable T :=
    (measurable_dlrFiniteLineTailEnvelope A B p n).ennreal_ofReal
  have hFibre : ∀ᵐ ω ∂μ, X n ω ∈ Configuration.fibre (circularCell n) n := by
    have h := ae_circularConfigurationLaw_mem_fibre β n
    rw [← hXLaw n] at h
    exact ae_of_ae_map (hmX n).aemeasurable h
  have hEndpoints (x : ℝ) : ∀ᵐ ω ∂μ, (X n ω).measure {x} = 0 := by
    have h := ae_circularConfigurationLaw_measure_singleton_eq_zero hβ hn x
    rw [← hXLaw n] at h
    exact ae_of_ae_map (hmX n).aemeasurable h
  calc
    _ ≤ ∫⁻ ω, E (X n ω) + T (X n ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hFibre, hEndpoints (-A), hEndpoints A] with ω hω hNeg hPos
      let f := fun x : Λ.carrier => finiteCircularAnchoredRow n Λ (X n ω) x
      let m := fun x : Λ.carrier => dlrAnchoredCutoffRow Λ (X n ω) n x
      let g := fun x : Λ.carrier => dlrAnchoredCutoffRow Λ (X n ω) p x
      apply (clippedUniformRowError_triangle u f m g).trans
      apply add_le_add
      · apply clippedUniformRowError_le_of_abs_le
        intro x
        exact abs_finiteCircularExteriorRow_sub_anchor_sub_line_le
          hn hω hB.le hnSize hΛ h₀ x.property
      · apply clippedUniformRowError_le_of_abs_le
        intro x
        exact abs_dlrAnchoredCutoffRow_sub_finite_le hB le_rfl
          hpA hpB hpN hΛ hNeg hPos x.property
    _ = ∫⁻ γ, E γ + T γ ∂circularConfigurationLaw β n := by
      have hET : Measurable (fun γ => E γ + T γ) := hE.add hT
      rw [← hXLaw n, lintegral_map hET (hmX n)]
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := by
      rw [lintegral_add_left hE]
      refine add_le_add hnCirc ?_
      exact (lintegral_dlrFiniteLineTailEnvelope_le hβ hC hVC hA hB.le hp hpA hpN).trans
        (ENNReal.ofReal_le_ofReal hpTail.le)
    _ = _ := by
      rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le]
      congr 1
      ring

/-- A common vague coupling to the exact circular laws transfers the DLR
equations to its limit. The fixed cutoff convergence uses the closed
interval counts with null endpoints, before removing the cutoff. -/
theorem canonicalDLR_of_coupled_circular_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P)
    (hVar : LinearCircularArcCountBound β)
    {X : ℕ → Ω → Configuration} {Y : Ω → Configuration}
    (hmX : ∀ n, Measurable (X n)) (hmY : Measurable Y)
    (hXLaw : ∀ n, μ.map (X n) = circularConfigurationLaw β n)
    (hYLaw : μ.map Y = (P : Measure Configuration))
    (hVague : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    CanonicalDLR β P := by
  have hI := hP.unitIntensity_of_linearCircularArcCountBound hβ hVar
  have hLinear : LinearCountDiscrepancy P := by
    obtain ⟨C, hC, hVC⟩ := hVar
    refine ⟨C, hC, fun a b hab => ?_⟩
    exact countDiscrepancySecondMoment_le_of_coupled_circular_limit μ hβ hI
      (B := fun t => ENNReal.ofReal (C * t)) hVC hmX hmY hXLaw hYLaw hVague hab
  apply canonicalDLR_of_simplicityWindows hβ
  intro m
  let Λ := simplicityWindow m
  let B : ℝ := (m : ℝ)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hΛ : Λ.carrier = Icc (-B) B := rfl
  have h₀ : (0 : ℝ) ∈ Λ.carrier := ⟨by linarith, hB.le⟩
  have hCell : ∀ᶠ n : ℕ in atTop, 0 < n ∧ Λ.carrier ⊆ circularCell n := by
    have hRank : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop (0 : ℕ), hRank.eventually (eventually_gt_atTop (2*B))]
      with n hn hL
    refine ⟨hn, fun x hx => ?_⟩
    change -(n : ℝ)/2 ≤ x ∧ x < (n : ℝ)/2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let G (ω : Ω) : ℝ → ℝ := borelDLRExteriorRow Λ (Y ω)
  have hLimit : ∀ᵐ ω ∂μ, TendstoUniformlyOn (dlrAnchoredCutoffRow Λ (Y ω))
      (G ω) atTop Λ.carrier := by
    have h := hLinear.ae_tendstoUniformlyOn_borelDLRExteriorRow hI Λ hB hΛ.subset
    rw [← hYLaw] at h
    exact ae_of_ae_map hmY.aemeasurable h
  apply canonicalDLRAt_of_coupled_row_convergence μ hβ hP hI hLinear
    hmX hmY hXLaw hYLaw hVague Λ hΛ hCell G hLimit
  let : Nonempty Λ.carrier := ⟨⟨0, h₀⟩⟩
  let u := TopologicalSpace.denseSeq Λ.carrier
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq Λ.carrier
  let F (n : ℕ) (ω : Ω) (x : Λ.carrier) :=
    finiteCircularAnchoredRow n Λ (X n ω) x
  let F₀ (n p : ℕ) (ω : Ω) (x : Λ.carrier) := dlrAnchoredCutoffRow Λ (X n ω) p x
  let G₀ (p : ℕ) (ω : Ω) (x : Λ.carrier) := dlrAnchoredCutoffRow Λ (Y ω) p x
  let G₁ (ω : Ω) (x : Λ.carrier) := G ω x
  have hmF n j : Measurable (fun ω => F n ω (u j)) :=
    (measurable_finiteCircularAnchoredRow n Λ _).comp (hmX n)
  have hmF₀ n p j : Measurable (fun ω => F₀ n p ω (u j)) :=
    (measurable_dlrAnchoredCutoffRow Λ p _).comp (hmX n)
  have hmG₀ p j : Measurable (fun ω => G₀ p ω (u j)) :=
    (measurable_dlrAnchoredCutoffRow Λ p _).comp hmY
  have hmG j : Measurable (fun ω => G₁ ω (u j)) :=
    (measurable_borelDLRExteriorRow Λ _).comp hmY
  have hEnds (x : ℝ) : ∀ᵐ ω ∂μ, (Y ω).measure {x} = 0 := by
    have h := ae_measure_singleton_eq_zero hI x
    rw [← hYLaw] at h
    exact ae_of_ae_map hmY.aemeasurable h
  have hLocal p : ∀ᵐ ω ∂μ, TendstoUniformly (fun n => F₀ n p ω) (G₀ p ω) atTop := by
    filter_upwards [hVague, hEnds (-B), hEnds B, hEnds (-(p : ℝ)/2), hEnds ((p : ℝ)/2)]
      with ω hw h₁ h₂ h₃ h₄
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp
      (tendstoUniformlyOn_dlrAnchoredCutoffRow_of_vague hw Λ hΛ (by linarith) hB.le p h₁ h₂ h₃ h₄)
  have hLimit' : ∀ᵐ ω ∂μ, TendstoUniformly (fun p => G₀ p ω) (G₁ ω) atTop :=
    hLimit.mono fun ω hω => tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hω
  have hExpected := tendsto_lintegral_clippedUniformRowError_of_cutoffs (μ := μ)
    u F F₀ G₀ G₁ hmF₀ hmG₀ hmG
    (eventually_lintegral_clippedUniformRowError_le μ hβ hVar hmX hXLaw Λ hB hΛ.subset h₀ u)
    (fun p => tendsto_lintegral_clippedUniformRowError_of_ae_uniform u (fun n => hmF₀ n p)
      (hmG₀ p) (hLocal p))
    (tendsto_lintegral_clippedUniformRowError_of_ae_uniform u hmG₀ hmG hLimit')
  have hProb := tendstoInMeasure_clippedUniformRowError_toReal u hmF hmG hExpected
  intro ns hns
  obtain ⟨ms, hms, hAE⟩ := (hProb.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, hms.tendsto_atTop, ?_⟩
  filter_upwards [hAE, hLimit] with ω hω hωL
  have hFc : ∀ᶠ n in atTop, Continuous (F (ns (ms n)) ω) := by
    filter_upwards [(hns.comp hms.tendsto_atTop).eventually hCell] with n hn
    exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_finiteCircularAnchoredRow hn.1 Λ hn.2 (X (ns (ms n)) ω))
  have hGc : Continuous (G₁ ω) := continuousOn_iff_continuous_domRestrict.mp
    (hωL.continuousOn (Eventually.of_forall fun p =>
      continuousOn_dlrAnchoredCutoffRow Λ (Y ω) p).frequently)
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact tendstoUniformly_of_tendsto_clippedUniformRowError_toReal hu hFc hGc hω

/-- Lemma 2.9 for the actual constructed circular weak limit. -/
theorem canonicalDLR_nativeHuaPickrell (β : ℝ) (hβ : 0 < β) :
    CanonicalDLR β (nativeHuaPickrellSineBeta β hβ) :=
  canonicalDLR_of_coupled_circular_limit
    (nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter : Measure OV.InterlacingArray)
    hβ (isSineBeta_nativeHuaPickrell β hβ)
    (((angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ).linearCircularArcCountBound hβ)
    measurable_nativeHuaPickrellCayleyRow measurable_nativeHuaPickrellCayleyBoundary
    (nativeHuaPickrellCayleyRow_law β hβ) rfl (nativeHuaPickrellCayleyRow_ae_tendsto β hβ)

theorem IsSineBeta.canonicalDLR {β : ℝ} (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P) :
    CanonicalDLR β P := by
  rw [hP.unique (isSineBeta_nativeHuaPickrell β hβ)]
  exact canonicalDLR_nativeHuaPickrell β hβ

end

end SineBetaDLR

end
