module

public import SineBetaDLR.MeasurableFieldEnergy
public import SineBetaDLR.SlidingStripEnergy
public import SineBetaDLR.FieldTranslations
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR

noncomputable section

open StationaryFieldAverages.HorizontalAction

/-- Probability-space Jensen for the square of a vector norm, in a form which
also covers infinite square integrals and nonintegrable Bochner fibres. -/
theorem ofReal_sq_norm_integral_le_lintegral {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal (‖∫ ω, f ω ∂μ‖ ^ 2) ≤ ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂μ := by
  by_cases hfin : (∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂μ) = ∞
  · rw [hfin]
    exact le_top
  have hsq : Integrable (fun ω => ‖f ω‖ ^ 2) μ :=
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))).mpr
      (lt_top_iff_ne_top.mpr hfin)⟩
  have hLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf).mpr hsq
  have hi : Integrable f μ := hLp.integrable (by norm_num)
  have hc : ConvexOn ℝ univ (fun x : E => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hj := hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (ae_of_all _ (fun _ => mem_univ _)) hi hsq
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ (fun _ => sq_nonneg _)))

/-- Cauchy--Schwarz for a Bochner integral with arbitrary measure, preserving
infinite square integrals. -/
theorem ofReal_sq_norm_integral_le_measure_mul_lintegral
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω} {f : Ω → E}
    (hf : AEStronglyMeasurable f μ) :
    ENNReal.ofReal (‖∫ ω, f ω ∂μ‖ ^ 2) ≤
      μ univ * ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂μ := by
  have hc := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.enorm (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, lintegral_const,
    ENNReal.rpow_two] at hc
  have hp := pow_le_pow_left' hc 2
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast] at hp
  norm_num at hp
  have hb := pow_le_pow_left' (enorm_integral_le_lintegral_enorm f (μ := μ)) 2
  simpa only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
    mul_comm] using hb.trans hp

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- The chosen configuration-field pair, before horizontal translation. -/
def selectedFieldPair (g : Configuration → CompatibleLocalFieldCode q) (γ : Configuration) :
    ConfigFieldCode q := (γ, g γ)

/-- The good-event indicator is retained without renormalizing its mass. -/
def goodSelectedTruncatedField (g : Configuration → CompatibleLocalFieldCode q)
    (G : Set (ConfigFieldCode q)) (ε : ℝ) (z : Configuration × Plane) : Plane :=
  if selectedFieldPair q g z.1 ∈ G then
    codedTruncatedField q ε (selectedFieldPair q g z.1, z.2) else 0

theorem measurable_goodSelectedTruncatedField
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε : ℝ) :
    Measurable (goodSelectedTruncatedField q g G ε) := by
  have hp : Measurable (selectedFieldPair q g) := measurable_id.prodMk hg
  exact ((measurable_codedTruncatedField q ε).comp
    ((hp.comp measurable_fst).prodMk measurable_snd)).piecewise
      (hG.preimage (hp.comp measurable_fst)) measurable_const

/-- The inverse translation on the input configuration ensures that the output
configuration is exactly the original argument of the mean. -/
def averagedFieldIntegrand (g : Configuration → CompatibleLocalFieldCode q)
    (G : Set (ConfigFieldCode q)) (ε : ℝ) (z : (Configuration × Plane) × ℝ) : Plane :=
  goodSelectedTruncatedField q g G ε
    (z.1.1.translate (-z.2), z.1.2 + onAxis z.2)

theorem measurable_averagedFieldIntegrand
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε : ℝ) :
    Measurable (averagedFieldIntegrand q g G ε) := by
  exact (measurable_goodSelectedTruncatedField q hg hG ε).comp
    ((Configuration.measurable_translate_joint.comp
      (measurable_fst.fst.prodMk measurable_snd.neg)).prodMk
        (measurable_fst.snd.add (continuous_onAxis.measurable.comp measurable_snd)))

/-- The time-averaged good selected cutoff field. Time has total mass one. -/
def averagedFieldMean (g : Configuration → CompatibleLocalFieldCode q)
    (G : Set (ConfigFieldCode q)) (ε R : ℝ) (z : Configuration × Plane) : Plane :=
  ∫ t, averagedFieldIntegrand q g G ε (z, t) ∂timeLaw R

theorem measurable_averagedFieldMean
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    Measurable (averagedFieldMean q g G ε R) := by
  let := timeLaw_probability hR
  exact (measurable_averagedFieldIntegrand q hg hG ε).stronglyMeasurable.integral_prod_right'.measurable

/-- The definition is the literal Bochner average on the closed time interval. -/
theorem averagedFieldMean_eq_normalized_integral
    (g : Configuration → CompatibleLocalFieldCode q) (G : Set (ConfigFieldCode q))
    (ε : ℝ) {R : ℝ} (hR : 0 < R) (z : Configuration × Plane) :
    averagedFieldMean q g G ε R z = (2 * R)⁻¹ •
      ∫ t in Icc (-R) R, averagedFieldIntegrand q g G ε (z, t) := by
  simp only [averagedFieldMean, timeLaw, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Icc, show R - -R = 2 * R by ring, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * R)]

/-- Pointwise Jensen. No integrability premise is hidden at exceptional fibres. -/
theorem averagedFieldMean_sq_le
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε : ℝ)
    {R : ℝ} (hR : 0 < R) (z : Configuration × Plane) :
    ENNReal.ofReal (‖averagedFieldMean q g G ε R z‖ ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (‖averagedFieldIntegrand q g G ε (z, t)‖ ^ 2) ∂timeLaw R := by
  let := timeLaw_probability hR
  apply ofReal_sq_norm_integral_le_lintegral
  exact ((measurable_averagedFieldIntegrand q hg hG ε).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

/-- Stationarity permits a time-dependent observable to be pulled back by the
inverse horizontal configuration translation inside a Tonelli integral. -/
theorem stationary_lintegral_time_translate (P : PointProcess) (hS : IsStationary P)
    {ν : Measure ℝ} [SFinite ν] {H : Configuration × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ γ, ∫⁻ t, H (γ.translate (-t), t) ∂ν ∂(P : Measure Configuration)) =
      ∫⁻ γ, ∫⁻ t, H (γ, t) ∂ν ∂(P : Measure Configuration) := by
  have hm : Measurable (fun z : Configuration × ℝ => H (z.1.translate (-z.2), z.2)) :=
    hH.comp ((Configuration.measurable_translate_joint.comp
      (measurable_fst.prodMk measurable_snd.neg)).prodMk measurable_snd)
  rw [lintegral_lintegral_swap (μ := (P : Measure Configuration)) (ν := ν)
      (f := fun (γ : Configuration) (t : ℝ) => H (γ.translate (-t), t)) hm.aemeasurable,
    lintegral_lintegral_swap (μ := (P : Measure Configuration)) (ν := ν)
      (f := fun (γ : Configuration) (t : ℝ) => H (γ, t)) hH.aemeasurable]
  apply lintegral_congr
  intro t
  have ht : Measurable (fun γ : Configuration => H (γ, t)) :=
    hH.comp (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ γ, H (γ, t) ∂((P : Measure Configuration).map (fun γ => γ.translate (-t))) :=
      (lintegral_map' ht.aemeasurable (Configuration.measurable_translate (-t)).aemeasurable).symm
    _ = _ := by rw [hS (-t)]

/-- Tonelli, stationarity, and sliding-strip geometry bound the full time
energy before Jensen. -/
theorem setLIntegral_averagedFieldIntegrand_strip_le
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε r : ℝ)
    (R : ℝ) :
    (∫⁻ γ, ∫⁻ X in strip r,
      (∫⁻ t, ENNReal.ofReal (‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2)
        ∂(volume.restrict (Icc (-R) R))) ∂volume ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal (2 * r) *
        ∫⁻ γ, ∫⁻ X in strip (R + r),
          ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
            ∂volume ∂(P : Measure Configuration) := by
  let H : Configuration × Plane → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε z‖ ^ 2)
  have hH : Measurable H :=
    (measurable_goodSelectedTruncatedField q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  let J : (Configuration × Plane) × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖averagedFieldIntegrand q g G ε z‖ ^ 2)
  have hJ : Measurable J :=
    (measurable_averagedFieldIntegrand q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  let K : Configuration × ℝ → ℝ≥0∞ := fun z =>
    ∫⁻ X in strip r, H (z.1, X + onAxis z.2)
  have hK : Measurable K := by
    change Measurable (fun z : Configuration × ℝ => ∫⁻ X in strip r, H (z.1, X + onAxis z.2))
    have hm : Measurable (fun z : (Configuration × ℝ) × Plane =>
        H (z.1.1, z.2 + onAxis z.1.2)) := hH.comp (measurable_fst.fst.prodMk
      (measurable_snd.add (continuous_onAxis.measurable.comp measurable_fst.snd)))
    exact hm.lintegral_prod_right' (ν := (volume : Measure Plane).restrict (strip r))
  calc
    _ = ∫⁻ γ, ∫⁻ t, K (γ.translate (-t), t) ∂(volume.restrict (Icc (-R) R))
        ∂(P : Measure Configuration) := by
      apply lintegral_congr
      intro γ
      exact lintegral_lintegral_swap
        ((hJ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)
    _ = ∫⁻ γ, ∫⁻ t, K (γ, t) ∂(volume.restrict (Icc (-R) R)) ∂(P : Measure Configuration) :=
      stationary_lintegral_time_translate P hS hK
    _ ≤ ∫⁻ γ, ENNReal.ofReal (2 * r) * ∫⁻ X in strip (R + r), H (γ, X)
          ∂volume ∂(P : Measure Configuration) := by
      apply lintegral_mono
      intro γ
      exact lintegral_time_sliding_strip_le
        (hH.comp (measurable_const.prodMk measurable_id)) r R
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Tonelli, stationarity, and sliding-strip geometry bound the full time
energy before Jensen. -/
theorem lintegral_averagedFieldIntegrand_strip_le
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε r : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ γ, ∫⁻ X in strip r,
      (∫⁻ t, ENNReal.ofReal (‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2)
        ∂timeLaw R) ∂volume ∂(P : Measure Configuration)) ≤
      (ENNReal.ofReal (2 * R))⁻¹ * ENNReal.ofReal (2 * r) *
        ∫⁻ γ, ∫⁻ X in strip (R + r),
          ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
            ∂volume ∂(P : Measure Configuration) := by
  let := timeLaw_probability hR
  let H : Configuration × Plane → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε z‖ ^ 2)
  have hH : Measurable H :=
    (measurable_goodSelectedTruncatedField q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  let J : (Configuration × Plane) × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖averagedFieldIntegrand q g G ε z‖ ^ 2)
  have hJ : Measurable J :=
    (measurable_averagedFieldIntegrand q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  let K : Configuration × ℝ → ℝ≥0∞ := fun z =>
    ∫⁻ X in strip r, H (z.1, X + onAxis z.2)
  have hK : Measurable K := by
    change Measurable (fun z : Configuration × ℝ => ∫⁻ X in strip r, H (z.1, X + onAxis z.2))
    have hm : Measurable (fun z : (Configuration × ℝ) × Plane =>
        H (z.1.1, z.2 + onAxis z.1.2)) := hH.comp (measurable_fst.fst.prodMk
      (measurable_snd.add (continuous_onAxis.measurable.comp measurable_fst.snd)))
    exact hm.lintegral_prod_right' (ν := (volume : Measure Plane).restrict (strip r))
  calc
    _ = ∫⁻ γ, ∫⁻ t, K (γ.translate (-t), t) ∂timeLaw R
        ∂(P : Measure Configuration) := by
      apply lintegral_congr
      intro γ
      exact lintegral_lintegral_swap
        ((hJ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)
    _ = ∫⁻ γ, ∫⁻ t, K (γ, t) ∂timeLaw R ∂(P : Measure Configuration) :=
      stationary_lintegral_time_translate P hS hK
    _ = (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ γ, ∫⁻ t in Icc (-R) R, K (γ, t) ∂volume ∂(P : Measure Configuration) := by
      simp only [timeLaw, ProbabilityTheory.cond, lintegral_smul_measure,
        Real.volume_Icc, show R - -R = 2 * R by ring, smul_eq_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
        (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * R))))]
    _ ≤ (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ γ, ENNReal.ofReal (2 * r) * ∫⁻ X in strip (R + r), H (γ, X)
          ∂volume ∂(P : Measure Configuration) := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro γ
      exact lintegral_time_sliding_strip_le
        (hH.comp (measurable_const.prodMk measurable_id)) r R
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_assoc _ _ _).symm

/-- Averaging and Jensen give the actual expected square-strip bound on the
fixed configuration marginal. The retained good mass is not renormalized. -/
theorem lintegral_averagedFieldMean_strip_le
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε r : ℝ)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ γ, ∫⁻ X in strip r,
      ENNReal.ofReal (‖averagedFieldMean q g G ε R (γ, X)‖ ^ 2)
        ∂volume ∂(P : Measure Configuration)) ≤
      (ENNReal.ofReal (2 * R))⁻¹ * ENNReal.ofReal (2 * r) *
        ∫⁻ γ, ∫⁻ X in strip (R + r),
          ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
            ∂volume ∂(P : Measure Configuration) := by
  let := timeLaw_probability hR
  let H : Configuration × Plane → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε z‖ ^ 2)
  have hH : Measurable H :=
    (measurable_goodSelectedTruncatedField q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  let J : (Configuration × Plane) × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖averagedFieldIntegrand q g G ε z‖ ^ 2)
  have hJ : Measurable J :=
    (measurable_averagedFieldIntegrand q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  let K : Configuration × ℝ → ℝ≥0∞ := fun z =>
    ∫⁻ X in strip r, H (z.1, X + onAxis z.2)
  have hK : Measurable K := by
    change Measurable (fun z : Configuration × ℝ => ∫⁻ X in strip r, H (z.1, X + onAxis z.2))
    have hm : Measurable (fun z : (Configuration × ℝ) × Plane =>
        H (z.1.1, z.2 + onAxis z.1.2)) := hH.comp (measurable_fst.fst.prodMk
      (measurable_snd.add (continuous_onAxis.measurable.comp measurable_fst.snd)))
    exact hm.lintegral_prod_right' (ν := (volume : Measure Plane).restrict (strip r))
  calc
    _ ≤ ∫⁻ γ, ∫⁻ X in strip r, ∫⁻ t, J ((γ, X), t) ∂timeLaw R
        ∂volume ∂(P : Measure Configuration) := by
      apply lintegral_mono
      intro γ
      exact lintegral_mono (fun X => averagedFieldMean_sq_le q hg hG ε hR (γ, X))
    _ = ∫⁻ γ, ∫⁻ t, K (γ.translate (-t), t) ∂timeLaw R
        ∂(P : Measure Configuration) := by
      apply lintegral_congr
      intro γ
      exact lintegral_lintegral_swap
        ((hJ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)
    _ = ∫⁻ γ, ∫⁻ t, K (γ, t) ∂timeLaw R ∂(P : Measure Configuration) :=
      stationary_lintegral_time_translate P hS hK
    _ = (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ γ, ∫⁻ t in Icc (-R) R, K (γ, t) ∂volume ∂(P : Measure Configuration) := by
      simp only [timeLaw, ProbabilityTheory.cond, lintegral_smul_measure,
        Real.volume_Icc, show R - -R = 2 * R by ring, smul_eq_mul]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
        (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * R))))]
    _ ≤ (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ γ, ENNReal.ofReal (2 * r) * ∫⁻ X in strip (R + r), H (γ, X)
          ∂volume ∂(P : Measure Configuration) := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono
      intro γ
      exact lintegral_time_sliding_strip_le
        (hH.comp (measurable_const.prodMk measurable_id)) r R
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (mul_assoc _ _ _).symm

/-- Exact covariance of the integrand, including its good-event indicator. -/
theorem averagedFieldIntegrand_translate
    (g : Configuration → CompatibleLocalFieldCode q) (G : Set (ConfigFieldCode q))
    (ε : ℝ) (γ : Configuration) (X : Plane) (s t : ℝ) :
    averagedFieldIntegrand q g G ε ((γ.translate s, X - onAxis s), t) =
      averagedFieldIntegrand q g G ε ((γ, X), t - s) := by
  unfold averagedFieldIntegrand
  rw [Configuration.translate_translate]
  have ht : s + -t = -(t - s) := by ring
  have hx : X - onAxis s + onAxis t = X + onAxis (t - s) := by
    have ha : onAxis (t - s) = onAxis t - onAxis s := by
      ext i
      fin_cases i <;> simp [onAxis]
    rw [ha]
    abel
  rw [ht, hx]

private theorem integral_Icc_comp_sub (f : ℝ → Plane) (a b s : ℝ) :
    (∫ t in Icc a b, f (t - s)) = ∫ u in Icc (a - s) (b - s), f u := by
  have hp : (fun t : ℝ => t + -s) ⁻¹' Icc (a - s) (b - s) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have he := (Homeomorph.addRight (-s)).measurableEmbedding
  have hm := (measurePreserving_add_right (volume : Measure ℝ) (-s)).restrict_preimage_emb
    he (Icc (a - s) (b - s))
  rw [hp] at hm
  simpa only [sub_eq_add_neg] using hm.integral_comp he f

/-- A horizontal translate of the mean changes only its time window. This
identity is unconditional, even on nonintegrable Bochner fibres. -/
theorem averagedFieldMean_translate_eq
    (g : Configuration → CompatibleLocalFieldCode q) (G : Set (ConfigFieldCode q))
    (ε : ℝ) {R : ℝ} (hR : 0 < R) (γ : Configuration) (X : Plane) (s : ℝ) :
    averagedFieldMean q g G ε R (γ.translate s, X - onAxis s) =
      (2 * R)⁻¹ • ∫ t in Icc (-R - s) (R - s),
        averagedFieldIntegrand q g G ε ((γ, X), t) := by
  rw [averagedFieldMean_eq_normalized_integral q g G ε hR]
  simp_rw [averagedFieldIntegrand_translate]
  congr 1
  exact integral_Icc_comp_sub (fun t => averagedFieldIntegrand q g G ε ((γ, X), t)) (-R) R s

/-- The exact shift defect is supported on the symmetric difference of the two
time windows. Integrability is needed only to split their common part. -/
theorem averagedFieldMean_translate_sub_eq
    (g : Configuration → CompatibleLocalFieldCode q) (G : Set (ConfigFieldCode q))
    (ε : ℝ) {R : ℝ} (hR : 0 < R) (γ : Configuration) (X : Plane) (s : ℝ)
    (h₀ : IntegrableOn (fun t => averagedFieldIntegrand q g G ε ((γ, X), t))
      (Icc (-R) R))
    (h₁ : IntegrableOn (fun t => averagedFieldIntegrand q g G ε ((γ, X), t))
      (Icc (-R - s) (R - s))) :
    averagedFieldMean q g G ε R (γ.translate s, X - onAxis s) -
        averagedFieldMean q g G ε R (γ, X) =
      (2 * R)⁻¹ •
        ((∫ t in Icc (-R - s) (R - s) \ Icc (-R) R,
          averagedFieldIntegrand q g G ε ((γ, X), t)) -
         (∫ t in Icc (-R) R \ Icc (-R - s) (R - s),
          averagedFieldIntegrand q g G ε ((γ, X), t))) := by
  rw [averagedFieldMean_translate_eq q g G ε hR,
    averagedFieldMean_eq_normalized_integral q g G ε hR, ← smul_sub]
  congr 1
  have hA := integral_inter_add_sdiff (t := Icc (-R - s) (R - s)) measurableSet_Icc h₀
  have hB := integral_inter_add_sdiff (t := Icc (-R) R) measurableSet_Icc h₁
  rw [inter_comm (Icc (-R - s) (R - s))] at hB
  rw [← hB, ← hA]
  abel

private theorem volume_Icc_shift_sdiff_le (a b s : ℝ) :
    (volume : Measure ℝ) (Icc (a - s) (b - s) \ Icc a b) ≤ ENNReal.ofReal |s| := by
  rcases le_total 0 s with hs | hs
  · calc
      _ ≤ volume (Icc (a - s) a) := measure_mono (by
        rintro t ⟨ht, hn⟩
        refine ⟨ht.1, ?_⟩
        by_contra ha
        exact hn ⟨(not_le.mp ha).le, by linarith [ht.2]⟩)
      _ = _ := by rw [Real.volume_Icc, abs_of_nonneg hs]; congr 1; ring
  · calc
      _ ≤ volume (Icc b (b - s)) := measure_mono (by
        rintro t ⟨ht, hn⟩
        refine ⟨?_, ht.2⟩
        by_contra hb
        exact hn ⟨by linarith [ht.1], (not_le.mp hb).le⟩)
      _ = _ := by rw [Real.volume_Icc, abs_of_nonpos hs]; congr 1; ring

/-- The square defect is controlled by the energy on the enlarged time window,
with the boundary-to-volume factor visible. -/
theorem averagedFieldMean_translate_sub_sq_le
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G)
    (ε : ℝ) {R : ℝ} (hR : 0 < R) (γ : Configuration) (X : Plane) (s : ℝ)
    (h₀ : IntegrableOn (fun t => averagedFieldIntegrand q g G ε ((γ, X), t))
      (Icc (-R) R))
    (h₁ : IntegrableOn (fun t => averagedFieldIntegrand q g G ε ((γ, X), t))
      (Icc (-R - s) (R - s))) :
    ENNReal.ofReal (‖averagedFieldMean q g G ε R (γ.translate s, X - onAxis s) -
        averagedFieldMean q g G ε R (γ, X)‖ ^ 2) ≤
      ENNReal.ofReal ((2 * R)⁻¹) ^ 2 * (2 * ENNReal.ofReal |s|) *
        ∫⁻ t in Icc (-R - |s|) (R + |s|),
          ENNReal.ofReal (‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2) := by
  let f : ℝ → Plane := fun t => averagedFieldIntegrand q g G ε ((γ, X), t)
  let A := Icc (-R - s) (R - s) \ Icc (-R) R
  let B := Icc (-R) R \ Icc (-R - s) (R - s)
  have hf : Measurable f := (measurable_averagedFieldIntegrand q hg hG ε).comp
    (measurable_const.prodMk measurable_id)
  have hA : volume A ≤ ENNReal.ofReal |s| := volume_Icc_shift_sdiff_le (-R) R s
  have hB : volume B ≤ ENNReal.ofReal |s| := by
    simpa only [sub_neg_eq_add, sub_add_cancel, abs_neg] using
      volume_Icc_shift_sdiff_le (-R - s) (R - s) (-s)
  have hiA := ofReal_sq_norm_integral_le_measure_mul_lintegral
    (hf.aestronglyMeasurable (μ := volume.restrict A))
  have hiB := ofReal_sq_norm_integral_le_measure_mul_lintegral
    (hf.aestronglyMeasurable (μ := volume.restrict B))
  rw [Measure.restrict_apply_univ] at hiA hiB
  have hd : Disjoint A B := disjoint_left.mpr (fun t hta htb => hta.2 htb.1)
  have hsub : A ∪ B ⊆ Icc (-R - |s|) (R + |s|) := by
    intro t ht
    rcases ht with ht | ht
    · constructor <;> linarith [ht.1.1, ht.1.2, le_abs_self s, neg_abs_le s]
    · constructor <;> linarith [ht.1.1, ht.1.2, abs_nonneg s]
  have hsquare (u v : Plane) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have hh := norm_sub_le u v
    have hn := norm_nonneg (u - v)
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hdiff : ENNReal.ofReal (‖(∫ t in A, f t) - ∫ t in B, f t‖ ^ 2) ≤
      (2 * ENNReal.ofReal |s|) * ∫⁻ t in Icc (-R - |s|) (R + |s|),
        ENNReal.ofReal (‖f t‖ ^ 2) := by
    calc
      _ ≤ 2 * ENNReal.ofReal (‖∫ t in A, f t‖ ^ 2) +
          2 * ENNReal.ofReal (‖∫ t in B, f t‖ ^ 2) := by
        have hh := ENNReal.ofReal_le_ofReal (hsquare (∫ t in A, f t) (∫ t in B, f t))
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)] at hh
        norm_num only [ENNReal.ofReal_ofNat] at hh
        exact hh
      _ ≤ 2 * (ENNReal.ofReal |s| * ∫⁻ t in A, ENNReal.ofReal (‖f t‖ ^ 2)) +
          2 * (ENNReal.ofReal |s| * ∫⁻ t in B, ENNReal.ofReal (‖f t‖ ^ 2)) := by
        exact add_le_add (mul_le_mul' le_rfl (hiA.trans (mul_le_mul' hA le_rfl)))
          (mul_le_mul' le_rfl (hiB.trans (mul_le_mul' hB le_rfl)))
      _ = (2 * ENNReal.ofReal |s|) * ∫⁻ t in A ∪ B, ENNReal.ofReal (‖f t‖ ^ 2) := by
        rw [lintegral_union (measurableSet_Icc.diff measurableSet_Icc) hd, mul_add]
        simp only [mul_assoc, B]
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hsub)
  rw [averagedFieldMean_translate_sub_eq q g G ε hR γ X s h₀ h₁,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * R)),
    mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  exact (mul_le_mul' le_rfl hdiff).trans_eq (mul_assoc _ _ _).symm

/-- Finite expected enlarged-strip energy removes all nonintegrable time
fibres on the target product strip. -/
theorem ae_integrable_averagedFieldIntegrand
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G) (ε r : ℝ)
    {R : ℝ} (hR : 0 < R)
    (hfin : (∫⁻ γ, ∫⁻ X in strip (R + r),
      ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
        ∂volume ∂(P : Measure Configuration)) ≠ ∞) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∀ᵐ X ∂volume.restrict (strip r),
      IntegrableOn (fun t => averagedFieldIntegrand q g G ε ((γ, X), t)) (Icc (-R) R) := by
  let := timeLaw_probability hR
  let J : (Configuration × Plane) × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖averagedFieldIntegrand q g G ε z‖ ^ 2)
  have hJ : Measurable J :=
    (measurable_averagedFieldIntegrand q hg hG ε).norm.pow_const 2 |>.ennreal_ofReal
  have ht := hJ.lintegral_prod_right' (ν := timeLaw R)
  have htot : (∫⁻ γ, ∫⁻ X in strip r, ∫⁻ t, J ((γ, X), t) ∂timeLaw R
      ∂volume ∂(P : Measure Configuration)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (lintegral_averagedFieldIntegrand_strip_le q P hS hg hG ε r hR)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
      ENNReal.ofReal_ne_top) hfin
  filter_upwards [ae_lt_top (ht.lintegral_prod_right' (ν := volume.restrict (strip r))) htot] with γ hγ
  filter_upwards [ae_lt_top (ht.comp (measurable_const.prodMk measurable_id)) hγ.ne] with X hX
  have hf : AEStronglyMeasurable (fun t => averagedFieldIntegrand q g G ε ((γ, X), t))
      (timeLaw R) := ((measurable_averagedFieldIntegrand q hg hG ε).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hsq : Integrable (fun t => ‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2)
      (timeLaw R) := ⟨hf.norm.pow 2,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => sq_nonneg _))).mpr hX⟩
  have hi := ((memLp_two_iff_integrable_sq_norm hf).mpr hsq).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change Integrable _ ((volume : Measure ℝ).restrict (Icc (-R) R))
  apply (integrable_smul_measure (c := (ENNReal.ofReal (2 * R))⁻¹)
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))).mp
  simpa only [timeLaw, ProbabilityTheory.cond, Real.volume_Icc,
    show R - -R = 2 * R by ring] using hi

/-- The actual translation defect in mean square on the fixed marginal. The
coefficient is O(|s|/R) times a normalized enlarged-strip energy. -/
theorem lintegral_averagedFieldMean_translate_sub_sq_le
    (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {G : Set (ConfigFieldCode q)} (hG : MeasurableSet G)
    (ε r : ℝ) {R : ℝ} (hR : 0 < R) (s : ℝ)
    (hfin : (∫⁻ γ, ∫⁻ X in strip (R + |s| + r),
      ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
        ∂volume ∂(P : Measure Configuration)) ≠ ∞) :
    (∫⁻ γ, ∫⁻ X in strip r,
      ENNReal.ofReal (‖averagedFieldMean q g G ε R (γ.translate s, X - onAxis s) -
        averagedFieldMean q g G ε R (γ, X)‖ ^ 2) ∂volume ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal ((2 * R)⁻¹) ^ 2 * (2 * ENNReal.ofReal |s|) *
        ENNReal.ofReal (2 * r) * ∫⁻ γ, ∫⁻ X in strip (R + |s| + r),
          ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
            ∂volume ∂(P : Measure Configuration) := by
  have hT : 0 < R + |s| := add_pos_of_pos_of_nonneg hR (abs_nonneg s)
  have hi := ae_integrable_averagedFieldIntegrand q P hS hg hG ε r hT hfin
  let C := ENNReal.ofReal ((2 * R)⁻¹) ^ 2 * (2 * ENNReal.ofReal |s|)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  calc
    _ ≤ ∫⁻ γ, ∫⁻ X in strip r, C *
        (∫⁻ t in Icc (-(R + |s|)) (R + |s|),
          ENNReal.ofReal (‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2))
            ∂volume ∂(P : Measure Configuration) := by
      apply lintegral_mono_ae
      filter_upwards [hi] with γ hγ
      apply lintegral_mono_ae
      filter_upwards [hγ] with X hX
      have h₀ : Icc (-R) R ⊆ Icc (-(R + |s|)) (R + |s|) := by
        intro t ht
        constructor <;> linarith [ht.1, ht.2, abs_nonneg s]
      have h₁ : Icc (-R - s) (R - s) ⊆ Icc (-(R + |s|)) (R + |s|) := by
        intro t ht
        constructor <;> linarith [ht.1, ht.2, le_abs_self s, neg_abs_le s]
      simpa only [C, neg_add_rev, add_comm (-|s|) (-R), sub_eq_add_neg] using
        averagedFieldMean_translate_sub_sq_le q hg hG ε hR γ X s
          (hX.mono_set h₀) (hX.mono_set h₁)
    _ = C * ∫⁻ γ, ∫⁻ X in strip r,
        (∫⁻ t in Icc (-(R + |s|)) (R + |s|),
          ENNReal.ofReal (‖averagedFieldIntegrand q g G ε ((γ, X), t)‖ ^ 2))
            ∂volume ∂(P : Measure Configuration) := by
      simp_rw [lintegral_const_mul' _ _ hC]
    _ ≤ C * (ENNReal.ofReal (2 * r) * ∫⁻ γ, ∫⁻ X in strip (R + |s| + r),
          ENNReal.ofReal (‖goodSelectedTruncatedField q g G ε (γ, X)‖ ^ 2)
            ∂volume ∂(P : Measure Configuration)) :=
      mul_le_mul' le_rfl (setLIntegral_averagedFieldIntegrand_strip_le q P hS hg hG ε r (R + |s|))
    _ = _ := (mul_assoc _ _ _).symm

end

end SineBetaDLR

end
