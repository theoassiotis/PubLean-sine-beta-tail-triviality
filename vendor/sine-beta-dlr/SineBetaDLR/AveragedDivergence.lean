module

public import SineBetaDLR.AveragedFieldMean
public import SineBetaDLR.WeakFieldConstraints
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- A compact smooth test commutes with a Bochner average. The only joint
integrability required is on the support of the test. -/
theorem integral_divergencePairing_average
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {F : Plane × Ω → Plane}
    (hF : Integrable F (((volume : Measure Plane).restrict (tsupport φ)).prod ν)) :
    (∫ X, fderiv ℝ φ X (∫ t, F (X,t) ∂ν)) =
      ∫ t, (∫ X, fderiv ℝ φ X (F (X,t))) ∂ν := by
  let μ := (volume : Measure Plane).restrict (tsupport φ)
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  have hp : Integrable (fun z : Plane × Ω => fderiv ℝ φ z.1 (F z)) (μ.prod ν) := by
    apply (hF.norm.const_mul M).mono'
    · exact (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
        hF.aestronglyMeasurable (hd.measurable.comp measurable_fst).aestronglyMeasurable
    · exact ae_of_all _ fun z => ((fderiv ℝ φ z.1).le_opNorm (F z)).trans
        (mul_le_mul_of_nonneg_right (hM z.1) (norm_nonneg _))
  have hrestrict (G : Plane → Plane) :
      (∫ X in tsupport φ, fderiv ℝ φ X (G X)) = ∫ X, fderiv ℝ φ X (G X) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun X hX => by
      rw [fderiv_of_notMem_tsupport ℝ hX]; rfl)
  rw [← hrestrict (fun X => ∫ t, F (X,t) ∂ν)]
  calc
    _ = ∫ X, ∫ t, fderiv ℝ φ X (F (X,t)) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_right_ae] with X hX
      exact ((fderiv ℝ φ X).integral_comp_comm hX).symm
    _ = ∫ t, ∫ X, fderiv ℝ φ X (F (X,t)) ∂μ ∂ν := integral_integral_swap hp
    _ = _ := by simp only [μ, hrestrict]

/-- Joint square integrability on the compact test support suffices for
the preceding Fubini identity. In particular, no global plane L¹ assumption
is imposed on the averaged fields. -/
theorem integral_divergencePairing_average_of_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {F : Plane × Ω → Plane}
    (hF : MemLp F 2 (((volume : Measure Plane).restrict (tsupport φ)).prod ν)) :
    (∫ X, fderiv ℝ φ X (∫ t, F (X,t) ∂ν)) =
      ∫ t, (∫ X, fderiv ℝ φ X (F (X,t))) ∂ν := by
  let : IsFiniteMeasure ((volume : Measure Plane).restrict (tsupport φ)) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  exact integral_divergencePairing_average ν hφ hc (hF.integrable (by norm_num))

/-- Exact averaged weak divergence with an unnormalized good-event weight.
The background receives the same weight as the particle charge. -/
theorem averaged_smeared_pairing_eq
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {F : Plane × Ω → Plane} {w : Ω → ℝ}
    (hF : Integrable F (((volume : Measure Plane).restrict (tsupport φ)).prod ν))
    (ε : ℝ) (γ : Configuration)
    (hpair : ∀ᵐ t ∂ν, (∫ X, fderiv ℝ φ X (F (X,t))) =
      w t * smearedChargeRHS ε φ γ) :
    (∫ X, fderiv ℝ φ X (∫ t, F (X,t) ∂ν)) =
      (∫ t, w t ∂ν) * smearedChargeRHS ε φ γ := by
  rw [integral_divergencePairing_average ν hφ hc hF, integral_congr_ae hpair,
    integral_mul_const]

/-- Stationarity transports one initial full-measure property through the
inverse configuration translation, for almost every configuration and time. -/
theorem stationary_ae_time_translate (P : PointProcess) (hS : IsStationary P)
    (ν : Measure ℝ) [SFinite ν] {p : Configuration → Prop}
    (hp : MeasurableSet {γ | p γ}) (hae : ∀ᵐ γ ∂(P : Measure Configuration), p γ) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∀ᵐ t ∂ν, p (γ.translate (-t)) := by
  have hm : MeasurableSet {z : Configuration × ℝ | p (z.1.translate (-z.2))} :=
    hp.preimage (Configuration.measurable_translate_joint.comp
      (measurable_fst.prodMk measurable_snd.neg))
  apply (Measure.ae_ae_comm hm).mpr
  apply ae_of_all
  intro t
  have ht : MeasurePreserving (fun γ : Configuration => γ.translate (-t))
      (P : Measure Configuration) (P : Measure Configuration) :=
    ⟨Configuration.measurable_translate (-t), hS (-t)⟩
  exact ht.quasiMeasurePreserving.ae hae

/-- Bounded nonnegative weights with vanishing missing mass preserve every
integrable real observable. No pointwise convergence of the weights is assumed. -/
theorem tendsto_integral_weighted_of_missingMass
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (w : ℕ → Ω → ℝ) (hw : ∀ n, Measurable (w n))
    (hb : ∀ n ω, 0 ≤ w n ω ∧ w n ω ≤ 1)
    (hmass : Tendsto (fun n => ∫ ω, 1-w n ω ∂μ) atTop (𝓝 0))
    {f : Ω → ℝ} (hfm : Measurable f) (hf : Integrable f μ) :
    Tendsto (fun n => ∫ ω, w n ω * f ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
  let u (n : ℕ) (ω : Ω) := 1-w n ω
  have hu (n : ℕ) (ω : Ω) : 0 ≤ u n ω ∧ u n ω ≤ 1 := by
    dsimp [u]
    constructor <;> linarith [(hb n ω).1,(hb n ω).2]
  have hum (n : ℕ) : Measurable (u n) := measurable_const.sub (hw n)
  have hui (n : ℕ) : Integrable (u n) μ :=
    Integrable.of_bound (hum n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hu n ω).1]
      exact (hu n ω).2)
  have hwi (n : ℕ) : Integrable (fun ω => w n ω * f ω) μ := by
    apply hf.norm.mono' ((hw n).mul hfm).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖w n ω * f ω‖ ≤ ‖f ω‖
      rw [norm_mul, Real.norm_of_nonneg (hb n ω).1]
      exact (mul_le_mul_of_nonneg_right (hb n ω).2 (norm_nonneg _)).trans_eq (one_mul _)
  have hufi (n : ℕ) : Integrable (fun ω => u n ω * f ω) μ := by
    apply hf.norm.mono' ((hum n).mul hfm).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change ‖u n ω * f ω‖ ≤ ‖f ω‖
      rw [norm_mul, Real.norm_of_nonneg (hu n ω).1]
      exact (mul_le_mul_of_nonneg_right (hu n ω).2 (norm_nonneg _)).trans_eq (one_mul _)
  let tail (M : ℕ) (ω : Ω) := max (|f ω|-(M : ℝ)) 0
  have htailBound (M : ℕ) (ω : Ω) : 0 ≤ tail M ω ∧ tail M ω ≤ ‖f ω‖ := by
    dsimp [tail]
    exact ⟨le_max_right _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (abs_nonneg _)⟩
  have htailm (M : ℕ) : Measurable (tail M) := (hfm.norm.sub measurable_const).max measurable_const
  have htaili (M : ℕ) : Integrable (tail M) μ := by
    apply hf.norm.mono' (htailm M).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (htailBound M ω).1]
      exact (htailBound M ω).2
  have htail : Tendsto (fun M => ∫ ω, tail M ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun ω => ‖f ω‖)
      (fun M => (htailm M).aestronglyMeasurable) hf.norm
      (fun M => ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (htailBound M ω).1]
        exact (htailBound M ω).2)
      (ae_of_all _ fun ω => show Tendsto (fun M => tail M ω) atTop (𝓝 (0 : ℝ)) from by
        obtain ⟨M,hM⟩ := exists_nat_gt |f ω|
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop M] with N hN
        dsimp [tail]
        rw [max_eq_right (by have hMN : (M : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith)])
    simpa using h
  have hbound (n M : ℕ) :
      ‖(∫ ω, w n ω * f ω ∂μ) - ∫ ω, f ω ∂μ‖ ≤
        (M : ℝ) * (∫ ω, u n ω ∂μ) + ∫ ω, tail M ω ∂μ := by
    have heq : (∫ ω, w n ω * f ω ∂μ) - ∫ ω, f ω ∂μ =
        -(∫ ω, u n ω * f ω ∂μ) := by
      rw [← integral_sub (hwi n) hf, ← integral_neg]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by dsimp [u]; ring
    rw [heq, norm_neg]
    apply (norm_integral_le_integral_norm _).trans
    have hmajor : Integrable (fun ω => (M : ℝ)*u n ω + tail M ω) μ :=
      ((hui n).const_mul _).add (htaili M)
    have hcmp := integral_mono (hufi n).norm hmajor (fun ω => by
      rw [norm_mul, Real.norm_of_nonneg (hu n ω).1]
      have hnorm : ‖f ω‖ ≤ (M : ℝ) + tail M ω := by
        dsimp [tail]
        linarith [le_max_left (|f ω|-(M : ℝ)) 0]
      have hm := mul_le_mul_of_nonneg_left hnorm (hu n ω).1
      have ht := mul_le_mul_of_nonneg_right (hu n ω).2 (htailBound M ω).1
      nlinarith)
    rw [integral_add ((hui n).const_mul _) (htaili M), integral_const_mul] at hcmp
    exact hcmp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := (htail.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hz : Tendsto (fun n => (M : ℝ) * (∫ ω, 1-w n ω ∂μ)) atTop (𝓝 0) := by
    simpa using hmass.const_mul (M : ℝ)
  have hn := hz.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  have hh := hbound n M
  have hn' : (M : ℝ) * (∫ ω, u n ω ∂μ) < ε/2 := by simpa [u] using hN n hn
  linarith

open StationaryFieldAverages.HorizontalAction

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- Retained good-event mass at the fixed output configuration. -/
def averagedGoodWeight (g : Configuration → CompatibleLocalFieldCode q)
    (G : Set (ConfigFieldCode q)) (R : ℝ) (γ : Configuration) : ℝ :=
  ∫ t, (if selectedFieldPair q g (γ.translate (-t)) ∈ G then (1 : ℝ) else 0) ∂timeLaw R

private theorem measurable_goodTimeIndicator
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) :
    Measurable (fun z : Configuration × ℝ =>
      if selectedFieldPair q g (z.1.translate (-z.2)) ∈ G then (1 : ℝ) else 0) := by
  have hp : Measurable (selectedFieldPair q g) := measurable_id.prodMk hg
  have ht := hp.comp (Configuration.measurable_translate_joint.comp
    (measurable_fst.prodMk measurable_snd.neg))
  exact measurable_const.piecewise (hG.preimage ht) measurable_const

theorem measurable_averagedGoodWeight
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) {R : ℝ} (hR : 0 < R) :
    Measurable (averagedGoodWeight q g G R) := by
  let := timeLaw_probability hR
  exact (measurable_goodTimeIndicator q hg hG).stronglyMeasurable.integral_prod_right'.measurable

theorem averagedGoodWeight_bounds
    (g : Configuration → CompatibleLocalFieldCode q) (G : Set (ConfigFieldCode q))
    {R : ℝ} (hR : 0 < R) (γ : Configuration) :
    0 ≤ averagedGoodWeight q g G R γ ∧ averagedGoodWeight q g G R γ ≤ 1 := by
  let := timeLaw_probability hR
  constructor
  · exact integral_nonneg fun t => by split_ifs <;> norm_num
  · apply (integral_mono_of_nonneg (ae_of_all _ fun t => by split_ifs <;> norm_num)
      (integrable_const (μ := timeLaw R) (1 : ℝ))
      (ae_of_all _ fun t => by split_ifs <;> norm_num)).trans_eq
    simp

/-- Stationarity identifies the expected retained mass with the original
good-event probability; no conditioning normalization is present. -/
theorem integral_averagedGoodWeight
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) {R : ℝ} (hR : 0 < R) :
    (∫ γ, averagedGoodWeight q g G R γ ∂(P : Measure Configuration)) =
      (P : Measure Configuration).real {γ | selectedFieldPair q g γ ∈ G} := by
  let := timeLaw_probability hR
  let A : Set Configuration := {γ | selectedFieldPair q g γ ∈ G}
  have hA : MeasurableSet A := hG.preimage (measurable_id.prodMk hg)
  let H : Configuration × ℝ → ℝ := fun z =>
    if selectedFieldPair q g (z.1.translate (-z.2)) ∈ G then 1 else 0
  have hm : Measurable H := measurable_goodTimeIndicator q hg hG
  have hi : Integrable H ((P : Measure Configuration).prod (timeLaw R)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      dsimp [H]; split_ifs <;> norm_num)
  change (∫ γ, ∫ t, H (γ,t) ∂timeLaw R ∂(P : Measure Configuration)) = _
  rw [integral_integral_swap hi]
  have he (t : ℝ) : (∫ γ, H (γ,t) ∂(P : Measure Configuration)) =
      (P : Measure Configuration).real A := by
    have hb : Measurable (A.indicator (fun _ : Configuration => (1 : ℝ))) :=
      measurable_const.indicator hA
    have hmap := integral_map (Configuration.measurable_translate (-t)).aemeasurable hb.aestronglyMeasurable
      (μ := (P : Measure Configuration))
    rw [hS (-t)] at hmap
    calc
      _ = ∫ γ, A.indicator (fun _ : Configuration => (1 : ℝ)) γ ∂(P : Measure Configuration) := by
        convert hmap.symm using 1
        rfl
      _ = _ := by rw [integral_indicator hA, setIntegral_const]; simp
  simp_rw [he]
  simp [A]

theorem integral_missing_averagedGoodWeight
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) {R : ℝ} (hR : 0 < R) :
    (∫ γ, 1-averagedGoodWeight q g G R γ ∂(P : Measure Configuration)) =
      1-(P : Measure Configuration).real {γ | selectedFieldPair q g γ ∈ G} := by
  have hi : Integrable (averagedGoodWeight q g G R) (P : Measure Configuration) :=
    Integrable.of_bound (measurable_averagedGoodWeight q hg hG hR).aestronglyMeasurable 1
      (ae_of_all _ fun γ => by
        rw [Real.norm_of_nonneg (averagedGoodWeight_bounds q g G hR γ).1]
        exact (averagedGoodWeight_bounds q g G hR γ).2)
  rw [integral_sub (integrable_const _) hi, integral_averagedGoodWeight q P hS hg hG hR]
  simp

/-- Retention probabilities tending to one suffice for every
integrable source charge observable, regardless of the averaging radii. -/
theorem tendsto_integral_averagedGoodWeight_mul
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (G : ℕ → Set (ConfigFieldCode q)) (hG : ∀ n, MeasurableSet (G n))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hgood : Tendsto (fun n => (P : Measure Configuration).real
      {γ | selectedFieldPair q g γ ∈ G n}) atTop (𝓝 1))
    {f : Configuration → ℝ} (hfm : Measurable f) (hf : Integrable f (P : Measure Configuration)) :
    Tendsto (fun n => ∫ γ, averagedGoodWeight q g (G n) (R n) γ * f γ
      ∂(P : Measure Configuration)) atTop (𝓝 (∫ γ, f γ ∂(P : Measure Configuration))) := by
  apply tendsto_integral_weighted_of_missingMass (P : Measure Configuration)
    (fun n => averagedGoodWeight q g (G n) (R n))
    (fun n => measurable_averagedGoodWeight q hg (hG n) (hR n))
    (fun n γ => averagedGoodWeight_bounds q g (G n) (hR n) γ) _ hfm hf
  simp_rw [integral_missing_averagedGoodWeight q P hS hg (hG _) (hR _)]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hgood

/-- The actual selected-field mean has exactly the weighted source charge.
This deterministic template requires only an almost-everywhere good-field
equation in time and a finite joint square integral on the test support. -/
theorem averagedFieldMean_smeared_pairing
    {g : Configuration → CompatibleLocalFieldCode q} (G : Set (ConfigFieldCode q))
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (hq₂ : q < 2) (γ : Configuration)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ)
    (hD : ∀ᵐ t ∂timeLaw R, selectedFieldPair q g (γ.translate (-t)) ∈ G →
      DivergenceCompatible (γ.translate (-t))
        (fun X => borelLocalFieldRepresentative q (g (γ.translate (-t)), X)))
    (hF : MemLp (fun z : Plane × ℝ => averagedFieldIntegrand q g G ε ((γ,z.1),z.2)) 2
      (((volume : Measure Plane).restrict (tsupport φ)).prod (timeLaw R))) :
    (∫ X, fderiv ℝ φ X (averagedFieldMean q g G ε R (γ,X))) =
      averagedGoodWeight q g G R γ * smearedChargeRHS ε φ γ := by
  let := timeLaw_probability hR
  let : IsFiniteMeasure ((volume : Measure Plane).restrict (tsupport φ)) :=
    isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  apply averaged_smeared_pairing_eq (timeLaw R) hφ hc (hF.integrable (by norm_num)) ε γ
  filter_upwards [hD] with t ht
  by_cases hg : selectedFieldPair q g (γ.translate (-t)) ∈ G
  · rw [ite_eq_left hg, one_mul]
    let E : Plane → Plane := fun X => borelLocalFieldRepresentative q (g (γ.translate (-t)), X)
    have hL := (locallyLq_borelLocalFieldRepresentative q (g (γ.translate (-t)))).translate_horizontal t
    have hDt := (ht hg).translate_horizontal t
    have hγ : (γ.translate (-t)).translate t = γ := by
      rw [Configuration.translate_translate, neg_add_cancel]
      exact StationaryFieldAverages.HorizontalAction.configurationAction.zero_act γ
    rw [hγ] at hDt
    have he := (hDt.truncated hL (ENNReal.one_le_ofReal.mp Fact.out) hq₂ hε) φ hφ hc
    change _ = smearedChargeRHS ε φ γ at he
    rw [← hγ] at he
    simp_rw [truncatedField_translate] at he
    rw [hγ] at he
    convert he using 1
    apply congrArg (fun f : Plane → Plane => ∫ X, fderiv ℝ φ X (f X))
    funext X
    change (if selectedFieldPair q g (γ.translate (-t)) ∈ G then _ else 0) = _
    rw [ite_eq_left hg]
    rfl
  · simp only [averagedFieldIntegrand, goodSelectedTruncatedField, hg, ite_false,
      map_zero, integral_zero, zero_mul]

/-- The initial AE good-field hypothesis is transported with stationarity;
the full-measure set obtained here is common to all smooth tests. -/
theorem stationary_ae_good_selected_divergence
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G)
    (hD : ∀ᵐ γ ∂(P : Measure Configuration), selectedFieldPair q g γ ∈ G →
      DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (g γ,X)))
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∀ᵐ t ∂timeLaw R,
      selectedFieldPair q g (γ.translate (-t)) ∈ G →
        DivergenceCompatible (γ.translate (-t))
          (fun X => borelLocalFieldRepresentative q (g (γ.translate (-t)),X)) := by
  let := timeLaw_probability hR
  have hp : Measurable (selectedFieldPair q g) := measurable_id.prodMk hg
  have hm : MeasurableSet {γ : Configuration | selectedFieldPair q g γ ∈ G →
      DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (g γ,X))} :=
    by
      convert (hG.preimage hp).compl.union
        ((measurableSet_divergenceCompatible_code q).preimage hp) using 1
      ext γ
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, selectedFieldPair,
        imp_iff_not_or]
  exact stationary_ae_time_translate P hS (timeLaw R) hm hD

/-- The stationary specialization combines the common AE good-field set with
the compact-support time L² fibres supplied by expected energy bounds. -/
theorem ae_averagedFieldMean_smeared_pairing
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (hq₂ : q < 2)
    (hD : ∀ᵐ γ ∂(P : Measure Configuration), selectedFieldPair q g γ ∈ G →
      DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (g γ,X)))
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ)
    (hF : ∀ᵐ γ ∂(P : Measure Configuration),
      MemLp (fun z : Plane × ℝ => averagedFieldIntegrand q g G ε ((γ,z.1),z.2)) 2
        (((volume : Measure Plane).restrict (tsupport φ)).prod (timeLaw R))) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      (∫ X, fderiv ℝ φ X (averagedFieldMean q g G ε R (γ,X))) =
        averagedGoodWeight q g G R γ * smearedChargeRHS ε φ γ := by
  filter_upwards [stationary_ae_good_selected_divergence q P hS hg hG hD hR, hF] with γ hγ hFγ
  exact averagedFieldMean_smeared_pairing q G hε hR hq₂ γ hφ hc hγ hFγ

/-- Bounded configuration coefficients can be retained in the limiting weak
charge constraints. Unit intensity supplies the integrable charge observable. -/
theorem tendsto_integral_averagedGoodWeight_smearedChargeRHS
    (P : PointProcess) (hS : IsStationary P) (hI : UnitIntensity P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (G : ℕ → Set (ConfigFieldCode q)) (hG : ∀ n, MeasurableSet (G n))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hgood : Tendsto (fun n => (P : Measure Configuration).real
      {γ | selectedFieldPair q g γ ∈ G n}) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {b : Configuration → ℝ} (hb : Measurable b) {M : ℝ} (hB : ∀ γ, ‖b γ‖ ≤ M) :
    Tendsto (fun n => ∫ γ, averagedGoodWeight q g (G n) (R n) γ *
      (b γ * smearedChargeRHS ε φ γ) ∂(P : Measure Configuration)) atTop
      (𝓝 (∫ γ, b γ * smearedChargeRHS ε φ γ ∂(P : Measure Configuration))) := by
  apply tendsto_integral_averagedGoodWeight_mul q P hS hg G hG R hR hgood
    (hb.mul (measurable_smearedChargeRHS ε hφ.measurable))
  exact (integrable_smearedChargeRHS hI hε hφ hc).bdd_mul hb.aestronglyMeasurable
    (ae_of_all _ hB)

end
end SineBetaDLR

end
