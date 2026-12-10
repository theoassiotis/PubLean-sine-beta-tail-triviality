module

public import SineBetaDLR.ReducedPalm
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
namespace StationaryFieldAverages
noncomputable section

/-- An explicit measurable horizontal action. No topology or field compactness is assumed. -/
structure HorizontalAction (Ω : Type*) [MeasurableSpace Ω] where
  act : ℝ → Ω → Ω
  measurable_act : Measurable (fun p : ℝ × Ω => act p.1 p.2)
  zero_act : ∀ ω, act 0 ω = ω
  add_act : ∀ s t ω, act s (act t ω) = act (s + t) ω

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

namespace HorizontalAction

theorem measurable_fixed (A : HorizontalAction Ω) (t : ℝ) : Measurable (A.act t) :=
  A.measurable_act.comp (measurable_const.prodMk measurable_id)

/-- Product action for a configuration and an explicitly supplied field action. -/
def prod (A : HorizontalAction Ω) (B : HorizontalAction X) : HorizontalAction (Ω × X) where
  act t p := (A.act t p.1, B.act t p.2)
  measurable_act :=
    (A.measurable_act.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (B.measurable_act.comp (measurable_fst.prodMk measurable_snd.snd))
  zero_act p := by simp only [A.zero_act, B.zero_act]
  add_act s t p := by simp only [A.add_act, B.add_act]

                                                                                   
def configurationAction : HorizontalAction Configuration where
  act t γ := γ.translate t
  measurable_act := Configuration.measurable_translate_joint.comp measurable_swap
  zero_act γ := by
    apply Configuration.ext_measure
    change γ.measure.map (fun x : ℝ => x - 0) = γ.measure
    simp
  add_act s t γ := by
    rw [Configuration.translate_translate, add_comm]

/-- Uniform probability on the closed averaging interval; used only for positive radius. -/
def timeLaw (R : ℝ) : Measure ℝ := ProbabilityTheory.cond volume (Icc (-R) R)

theorem timeLaw_probability {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (timeLaw R) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  · simp [Real.volume_Icc]

/-- Restrict to the good event, normalize, then average horizontal translates. -/
def average (A : HorizontalAction Ω) (μ : Measure Ω) (G : Set Ω) (R : ℝ) : Measure Ω :=
  ((timeLaw R).prod (ProbabilityTheory.cond μ G)).map (fun p => A.act p.1 p.2)

theorem average_probability (A : HorizontalAction Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : μ G ≠ 0) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (A.average μ G R) := by
  let := timeLaw_probability hR
  let := cond_isProbabilityMeasure hG
  exact Measure.isProbabilityMeasure_map_iff A.measurable_act.aemeasurable |>.mpr inferInstance

end HorizontalAction

/-- Conditioning on an event of large probability changes a bounded expectation
by at most twice its bound times the discarded mass. -/
theorem integral_cond_sub_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hb : ∀ ω, ‖f ω‖ ≤ M) :
    ‖(∫ ω, f ω ∂ProbabilityTheory.cond μ G) - ∫ ω, f ω ∂μ‖ ≤
      2 * M * μ.real Gᶜ := by
  let := cond_isProbabilityMeasure hGpos
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hb)
  have hp : μ.real G ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hGpos, measure_ne_top μ G⟩
  have hcond : (∫ ω, f ω ∂ProbabilityTheory.cond μ G) =
      (μ.real G)⁻¹ * ∫ ω in G, f ω ∂μ := by
    simp [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real_def,
      smul_eq_mul]
  have hrec : (∫ ω in G, f ω ∂μ) = μ.real G * ∫ ω, f ω ∂ProbabilityTheory.cond μ G := by
    rw [hcond]
    field_simp
  have hcomp : μ.real G + μ.real Gᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) hG
  have hc : ‖∫ ω, f ω ∂ProbabilityTheory.cond μ G‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := ProbabilityTheory.cond μ G) (ae_of_all _ hb)
  have hd : ‖∫ ω in Gᶜ, f ω ∂μ‖ ≤ M * μ.real Gᶜ := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ.restrict Gᶜ) (ae_of_all _ hb)
  have heq : (∫ ω, f ω ∂ProbabilityTheory.cond μ G) - ∫ ω, f ω ∂μ =
      μ.real Gᶜ * (∫ ω, f ω ∂ProbabilityTheory.cond μ G) - ∫ ω in Gᶜ, f ω ∂μ := by
    rw [← integral_add_compl hG hi, hrec]
    have he : 1 - μ.real G = μ.real Gᶜ := by linarith
    calc
      _ = (1 - μ.real G) * (∫ ω, f ω ∂ProbabilityTheory.cond μ G) - ∫ ω in Gᶜ, f ω ∂μ := by ring
      _ = _ := by rw [he]
  rw [heq]
  calc
    _ ≤ ‖μ.real Gᶜ * ∫ ω, f ω ∂ProbabilityTheory.cond μ G‖ + ‖∫ ω in Gᶜ, f ω ∂μ‖ := norm_sub_le _ _
    _ ≤ μ.real Gᶜ * M + M * μ.real Gᶜ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)]
      exact add_le_add (mul_le_mul_of_nonneg_left hc measureReal_nonneg) hd
    _ = _ := by ring

namespace HorizontalAction

/-- Exact expectation formula for the normalized time average. -/
theorem integral_average (A : HorizontalAction Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hGpos : μ G ≠ 0) {R : ℝ} (hR : 0 < R)
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ M) :
    (∫ ω, f ω ∂A.average μ G R) =
      (2 * R)⁻¹ * ∫ t in Icc (-R) R, ∫ ω, f (A.act t ω) ∂ProbabilityTheory.cond μ G := by
  let := timeLaw_probability hR
  let := cond_isProbabilityMeasure hGpos
  have hm := hf.comp A.measurable_act
  have hi : Integrable (fun p : ℝ × Ω => f (A.act p.1 p.2))
      ((timeLaw R).prod (ProbabilityTheory.cond μ G)) :=
    Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun p => hb _)
  rw [average, integral_map A.measurable_act.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hi, timeLaw, ProbabilityTheory.cond, integral_smul_measure]
  simp only [Real.volume_Icc, show R - -R = 2 * R by ring, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * R), smul_eq_mul]

/-- The probability-valued form of the averaging expectation formula. -/
theorem integral_average_time (A : HorizontalAction Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hGpos : μ G ≠ 0) {R : ℝ} (hR : 0 < R)
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ M) :
    (∫ ω, f ω ∂A.average μ G R) =
      ∫ t, ∫ ω, f (A.act t ω) ∂ProbabilityTheory.cond μ G ∂timeLaw R := by
  let := timeLaw_probability hR
  let := cond_isProbabilityMeasure hGpos
  have hm := hf.comp A.measurable_act
  have hi : Integrable (fun p : ℝ × Ω => f (A.act p.1 p.2))
      ((timeLaw R).prod (ProbabilityTheory.cond μ G)) :=
    Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun p => hb _)
  rw [average, integral_map A.measurable_act.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hi]

/-- A stationary projected marginal survives conditioning and averaging with
an explicit error depending only on the discarded probability. -/
theorem integral_average_marginal_sub_le (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Q : Measure X) [IsProbabilityMeasure Q]
    (π : Ω → X) (hπ : Measurable π)
    (hMarginal : ∀ t : ℝ, μ.map (fun ω => π (A.act t ω)) = Q)
    {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    {R : ℝ} (hR : 0 < R) {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ ω, f (π ω) ∂A.average μ G R) - ∫ x, f x ∂Q‖ ≤
      2 * M * μ.real Gᶜ := by
  let := timeLaw_probability hR
  let := cond_isProbabilityMeasure hGpos
  let g : ℝ → ℝ := fun t => ∫ ω, f (π (A.act t ω)) ∂ProbabilityTheory.cond μ G
  have hgm : Measurable g :=
    (hf.comp (hπ.comp A.measurable_act)).stronglyMeasurable.integral_prod_right'.measurable
  have hgb (t : ℝ) : ‖g t‖ ≤ M := by
    simpa [g] using norm_integral_le_of_norm_le_const
      (μ := ProbabilityTheory.cond μ G) (ae_of_all _ fun ω => hb _)
  have hgi : Integrable g (timeLaw R) :=
    Integrable.of_bound hgm.aestronglyMeasurable M (ae_of_all _ hgb)
  have hgerr (t : ℝ) : ‖g t - ∫ x, f x ∂Q‖ ≤ 2 * M * μ.real Gᶜ := by
    have hmap := integral_map (μ := μ) (φ := fun ω => π (A.act t ω))
      (hπ.comp (A.measurable_fixed t)).aemeasurable hf.aestronglyMeasurable
    rw [hMarginal t] at hmap
    rw [hmap]
    exact integral_cond_sub_le μ hG hGpos
      (hf.comp (hπ.comp (A.measurable_fixed t))) hM (fun ω => hb _)
  rw [integral_average_time A μ hGpos hR (f := fun ω => f (π ω))
    (hf.comp hπ) (fun ω => hb (π ω))]
  change ‖(∫ t, g t ∂timeLaw R) - ∫ x, f x ∂Q‖ ≤ _
  have hc : (∫ _ : ℝ, (∫ x, f x ∂Q) ∂timeLaw R) = ∫ x, f x ∂Q := by simp
  rw [← hc, ← integral_sub hgi (integrable_const _)]
  simpa using norm_integral_le_of_norm_le_const
    (μ := timeLaw R) (ae_of_all _ hgerr)

/-- Convergence of the marginal for every bounded measurable test when the
probabilities of the good events tend to one. The radii need only be positive. -/
theorem tendsto_integral_average_marginal (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Q : Measure X) [IsProbabilityMeasure Q]
    (π : Ω → X) (hπ : Measurable π)
    (hMarginal : ∀ t : ℝ, μ.map (fun ω => π (A.act t ω)) = Q)
    (G : ℕ → Set Ω) (hG : ∀ n, MeasurableSet (G n)) (hGpos : ∀ n, μ (G n) ≠ 0)
    (hGlim : Tendsto (fun n => μ.real (G n)) atTop (𝓝 1))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    {f : X → ℝ} (hf : Measurable f) (hB : Bornology.IsBounded (range f)) :
    Tendsto (fun n => ∫ ω, f (π ω) ∂A.average μ (G n) (R n)) atTop
      (𝓝 (∫ x, f x ∂Q)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB
  have hb (x : X) : ‖f x‖ ≤ |M| := (hM (f x) (mem_range_self x)).trans (le_abs_self M)
  have hc : Tendsto (fun n => μ.real (G n)ᶜ) atTop (𝓝 0) := by
    have he (n : ℕ) : μ.real (G n)ᶜ = 1 - μ.real (G n) := by
      simpa using measureReal_compl (μ := μ) (hG n)
    simp_rw [he]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hGlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    integral_average_marginal_sub_le A μ Q π hπ hMarginal (hG n) (hGpos n)
      (hR n) hf (abs_nonneg M) hb) (by simpa using hc.const_mul (2 * |M|))

/-- Configuration specialization: equivariance and stationarity supply the
stationary projected-marginal hypothesis, with no assumption on field space. -/
theorem configuration_marginal_sub_le (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : PointProcess) (hS : IsStationary P)
    (π : Ω → Configuration) (hπ : Measurable π) (hLaw : μ.map π = (P : Measure Configuration))
    (hEquiv : ∀ t ω, π (A.act t ω) = (π ω).translate t)
    {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    {R : ℝ} (hR : 0 < R) {f : Configuration → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ γ, ‖f γ‖ ≤ M) :
    ‖(∫ ω, f (π ω) ∂A.average μ G R) - ∫ γ, f γ ∂(P : Measure Configuration)‖ ≤
      2 * M * μ.real Gᶜ := by
  apply integral_average_marginal_sub_le A μ (P : Measure Configuration) π hπ
    (fun t => ?_) hG hGpos hR hf hM hb
  have he : (fun ω => π (A.act t ω)) = (fun γ => γ.translate t) ∘ π := by
    funext ω
    exact hEquiv t ω
  rw [he, ← Measure.map_map (Configuration.measurable_translate t) hπ, hLaw]
  exact hS t

/-- Every bounded Borel test of the configuration marginal converges to the
stationary initial law if the retained probabilities tend to one. -/
theorem tendsto_configuration_marginal (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : PointProcess) (hS : IsStationary P)
    (π : Ω → Configuration) (hπ : Measurable π) (hLaw : μ.map π = (P : Measure Configuration))
    (hEquiv : ∀ t ω, π (A.act t ω) = (π ω).translate t)
    (G : ℕ → Set Ω) (hG : ∀ n, MeasurableSet (G n)) (hGpos : ∀ n, μ (G n) ≠ 0)
    (hGlim : Tendsto (fun n => μ (G n)) atTop (𝓝 1))
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    {f : Configuration → ℝ} (hf : Measurable f) (hB : Bornology.IsBounded (range f)) :
    Tendsto (fun n => ∫ ω, f (π ω) ∂A.average μ (G n) (R n)) atTop
      (𝓝 (∫ γ, f γ ∂(P : Measure Configuration))) := by
  have hMarginal (t : ℝ) : μ.map (fun ω => π (A.act t ω)) = (P : Measure Configuration) := by
    have he : (fun ω => π (A.act t ω)) = (fun γ => γ.translate t) ∘ π := by
      funext ω
      exact hEquiv t ω
    rw [he, ← Measure.map_map (Configuration.measurable_translate t) hπ, hLaw]
    exact hS t
  have hlim : Tendsto (fun n => μ.real (G n)) atTop (𝓝 1) := by
    simpa [Measure.real_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hGlim
  exact tendsto_integral_average_marginal A μ (P : Measure Configuration) π hπ
    hMarginal G hG hGpos hlim R hR hf hB

/-- Tonelli formula for a nonnegative measurable energy observable. Normalizing
the good event and the time interval are kept explicit. -/
theorem lintegral_average (A : HorizontalAction Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hGpos : μ G ≠ 0) {R : ℝ} (hR : 0 < R)
    {e : Ω → ℝ≥0∞} (he : Measurable e) :
    (∫⁻ ω, e ω ∂A.average μ G R) =
      (ENNReal.ofReal (2 * R))⁻¹ * (μ G)⁻¹ *
        ∫⁻ ω in G, (∫⁻ t in Icc (-R) R, e (A.act t ω) ∂volume) ∂μ := by
  let := timeLaw_probability hR
  let := cond_isProbabilityMeasure hGpos
  rw [average, lintegral_map' he.aemeasurable A.measurable_act.aemeasurable,
    lintegral_prod_symm' (fun p : ℝ × Ω => e (A.act p.1 p.2)) (he.comp A.measurable_act)]
  simp_rw [timeLaw, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
    Real.volume_Icc, show R - -R = 2 * R by ring]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < 2 * R))))]
  ring

/-- Abstract expected-energy transfer: a deterministic window bound on the good
event passes to the averaged law. Supplying that window bound for an actual
field is a separate geometric obligation. -/
theorem lintegral_average_le (A : HorizontalAction Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0) {R : ℝ} (hR : 0 < R)
    {e : Ω → ℝ≥0∞} (he : Measurable e) (B : Ω → ℝ≥0∞)
    (hWindow : ∀ ω ∈ G, (∫⁻ t in Icc (-R) R, e (A.act t ω)) ≤ B ω) :
    (∫⁻ ω, e ω ∂A.average μ G R) ≤
      (ENNReal.ofReal (2 * R))⁻¹ * (μ G)⁻¹ * ∫⁻ ω in G, B ω ∂μ := by
  rw [lintegral_average A μ hGpos hR he]
  have h : (∫⁻ ω in G, (∫⁻ t in Icc (-R) R, e (A.act t ω)) ∂μ) ≤ ∫⁻ ω in G, B ω ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hG] with ω hω
    exact hWindow ω hω
  exact mul_le_mul_right h _

/-- Energy in a horizontal strip of width one; vertical integration may already
have been absorbed in the nonnegative horizontal density `D`. -/
def unitStripEnergy (D : Ω → ℝ → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x in Icc (0 : ℝ) 1, D ω x

/-- Normalized energy on the centered horizontal window of radius `r`. -/
def normalizedWindowEnergy (D : Ω → ℝ → ℝ≥0∞) (r : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ x in Icc (-r) r, D ω x

theorem measurable_unitStripEnergy {D : Ω → ℝ → ℝ≥0∞}
    (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2)) : Measurable (unitStripEnergy D) :=
  hD.lintegral_prod_right'

/-- Deterministic unit-strip averaging bound. Translation covariance and Tonelli
place the averaged unit strip inside the radius-`R+1` energy window. -/
theorem time_integral_unitStrip_le (A : HorizontalAction Ω)
    {D : Ω → ℝ → ℝ≥0∞} (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hCov : ∀ t ω x, D (A.act t ω) x = D ω (t + x))
    {R : ℝ} (_hR : 0 < R) (ω : Ω) :
    (∫⁻ t in Icc (-R) R, unitStripEnergy D (A.act t ω)) ≤
      ∫⁻ x in Icc (-(R+1)) (R+1), D ω x := by
  have hm : Measurable (D ω) := hD.comp (measurable_const.prodMk measurable_id)
  simp only [unitStripEnergy, hCov]
  rw [lintegral_lintegral_swap]
  · calc
      _ ≤ ∫⁻ _x in Icc (0 : ℝ) 1, (∫⁻ z in Icc (-(R+1)) (R+1), D ω z) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hsub : Icc (-R) R ⊆ (fun t : ℝ => t + x) ⁻¹' Icc (-(R+1)) (R+1) := by
          intro t ht
          constructor <;> dsimp <;> linarith [ht.1, ht.2, hx.1, hx.2]
        calc
          _ ≤ ∫⁻ t in (fun t : ℝ => t+x) ⁻¹' Icc (-(R+1)) (R+1), D ω (t+x) :=
            lintegral_mono_set hsub
          _ = _ := (measurePreserving_add_right volume x).setLIntegral_comp_preimage
            measurableSet_Icc hm
      _ = _ := by simp [Real.volume_Icc]
  · exact (hm.comp (measurable_fst.add measurable_snd)).aemeasurable

/-- Tonelli transfers a genuine strip density to an averaged expected energy.
This statement makes no assertion that a chosen field has such a measurable density. -/
theorem lintegral_average_unitStrip_le (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    {R : ℝ} (hR : 0 < R) {D : Ω → ℝ → ℝ≥0∞}
    (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hCov : ∀ t ω x, D (A.act t ω) x = D ω (t + x)) :
    (∫⁻ ω, unitStripEnergy D ω ∂A.average μ G R) ≤
      (ENNReal.ofReal (2 * R))⁻¹ * (μ G)⁻¹ *
        ∫⁻ ω in G, (∫⁻ x in Icc (-(R+1)) (R+1), D ω x) ∂μ := by
  exact lintegral_average_le A μ hG hGpos hR (measurable_unitStripEnergy hD)
    (fun ω => ∫⁻ x in Icc (-(R+1)) (R+1), D ω x)
    (fun ω _ => time_integral_unitStrip_le A hD hCov hR ω)

/-- For `R ≥ 1`, the expected unit-strip energy is bounded by twice the
conditional expected normalized energy in the radius-`R+1` window. -/
theorem lintegral_average_unitStrip_le_normalized (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) {D : Ω → ℝ → ℝ≥0∞}
    (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hCov : ∀ t ω x, D (A.act t ω) x = D ω (t + x)) :
    (∫⁻ ω, unitStripEnergy D ω ∂A.average μ G R) ≤
      2 * (μ G)⁻¹ * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ := by
  have hRp : 0 < R := by linarith
  let w : ℝ≥0∞ := ENNReal.ofReal (2 * (R+1))
  have hw0 : w ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < 2 * (R+1)))
  have hwt : w ≠ ⊤ := ENNReal.ofReal_ne_top
  have he (ω : Ω) : (∫⁻ x in Icc (-(R+1)) (R+1), D ω x) =
      w * normalizedWindowEnergy D (R+1) ω := by
    rw [normalizedWindowEnergy, ← mul_assoc, ENNReal.mul_inv_cancel hw0 hwt, one_mul]
  have hb := lintegral_average_unitStrip_le A μ hG hGpos hRp hD hCov
  simp_rw [he] at hb
  rw [lintegral_const_mul' w _ hwt] at hb
  have hfactor : (ENNReal.ofReal (2 * R))⁻¹ * w ≤ 2 := by
    apply (ENNReal.inv_mul_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith : 0 < 2 * R)))
      ENNReal.ofReal_ne_top).mpr
    change ENNReal.ofReal (2 * (R+1)) ≤ ENNReal.ofReal (2 * R) * 2
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc
    _ ≤ (ENNReal.ofReal (2 * R))⁻¹ * (μ G)⁻¹ *
        (w * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ) := hb
    _ = ((ENNReal.ofReal (2 * R))⁻¹ * w) *
        ((μ G)⁻¹ * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ) := by ring
    _ ≤ 2 * ((μ G)⁻¹ * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ) :=
      mul_le_mul_left hfactor _
    _ = _ := by ring

/-- Once the good event has probability at least one half, the uniform constant
is four, independent of the averaging radius and of the good event. -/
theorem lintegral_average_unitStrip_le_four (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    (hHalf : (2 : ℝ≥0∞)⁻¹ ≤ μ G) {R : ℝ} (hR : 1 ≤ R)
    {D : Ω → ℝ → ℝ≥0∞} (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hCov : ∀ t ω x, D (A.act t ω) x = D ω (t + x)) :
    (∫⁻ ω, unitStripEnergy D ω ∂A.average μ G R) ≤
      4 * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ := by
  have hinv : (μ G)⁻¹ ≤ 2 := by
    simpa using ENNReal.inv_le_inv.mpr hHalf
  calc
    _ ≤ 2 * (μ G)⁻¹ * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ :=
      lintegral_average_unitStrip_le_normalized A μ hG hGpos hR hD hCov
    _ ≤ (2 * 2) * ∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ := by
      gcongr
    _ = _ := by norm_num

/-- An integrable good-event normalized window bound yields finite averaged
expected strip energy, without any field-space compactness assumption. -/
theorem lintegral_average_unitStrip_lt_top (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G) (hGpos : μ G ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) {D : Ω → ℝ → ℝ≥0∞}
    (hD : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hCov : ∀ t ω x, D (A.act t ω) x = D ω (t + x))
    (hInt : (∫⁻ ω in G, normalizedWindowEnergy D (R+1) ω ∂μ) < ⊤) :
    (∫⁻ ω, unitStripEnergy D ω ∂A.average μ G R) < ⊤ := by
  apply (lintegral_average_unitStrip_le_normalized A μ hG hGpos hR hD hCov).trans_lt
  apply ENNReal.mul_lt_top
  · exact ENNReal.mul_lt_top (by norm_num)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hGpos))
  · exact hInt

/-- A convenient interval-integrability fact for bounded Borel real functions. -/
private theorem bounded_intervalIntegrable {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ t, ‖g t‖ ≤ M) (a b : ℝ) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff, uIoc]
  exact Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hb)

/-- The deterministic boundary estimate behind Cesàro asymptotic invariance.
It follows by cancelling the common interval and bounding two pieces of length `|s|`. -/
theorem integral_shift_sub_le {g : ℝ → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ t, ‖g t‖ ≤ M) (a b s : ℝ) :
    ‖(∫ t in (a+s)..(b+s), g t) - ∫ t in a..b, g t‖ ≤ 2 * M * |s| := by
  have hi := bounded_intervalIntegrable hg hb
  rw [intervalIntegral.integral_interval_sub_interval_comm (hi (a+s) (b+s))
    (hi a b) (hi (a+s) a)]
  calc
    _ ≤ ‖∫ t in (a+s)..a, g t‖ + ‖∫ t in (b+s)..b, g t‖ := norm_sub_le _ _
    _ ≤ M * |a - (a+s)| + M * |b - (b+s)| :=
      add_le_add (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t))
        (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t))
    _ = _ := by simp only [sub_add_cancel_left, abs_neg]; ring

/-- Quantitative stationarity defect of an average, for every bounded Borel test.
The bound is `M |s| / R`, with no relation between `s` and `R` required. -/
theorem integral_average_translate_sub_le (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : Set Ω} (hGpos : μ G ≠ 0)
    {R : ℝ} (hR : 0 < R) (s : ℝ) {f : Ω → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ M) :
    ‖(∫ ω, f (A.act s ω) ∂A.average μ G R) - ∫ ω, f ω ∂A.average μ G R‖ ≤
      M * |s| / R := by
  let := cond_isProbabilityMeasure hGpos
  let g : ℝ → ℝ := fun t => ∫ ω, f (A.act t ω) ∂ProbabilityTheory.cond μ G
  have hg : Measurable g := (hf.comp A.measurable_act).stronglyMeasurable.integral_prod_right'.measurable
  have hgb (t : ℝ) : ‖g t‖ ≤ M := by
    simpa [g] using norm_integral_le_of_norm_le_const
      (μ := ProbabilityTheory.cond μ G) (ae_of_all _ fun ω => hb (A.act t ω))
  have hleft := integral_average A μ hGpos hR (f := fun ω => f (A.act s ω))
    (hf.comp (A.measurable_fixed s))
    (fun ω => hb (A.act s ω))
  have hright := integral_average A μ hGpos hR hf hb
  simp_rw [A.add_act, add_comm s] at hleft
  rw [hleft, hright, ← mul_sub]
  change ‖(2 * R)⁻¹ * ((∫ t in Icc (-R) R, g (t+s)) - ∫ t in Icc (-R) R, g t)‖ ≤ _
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_comp_add_right]
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * R))]
  calc
    _ ≤ (2 * R)⁻¹ * (2 * M * |s|) :=
      mul_le_mul_of_nonneg_left (integral_shift_sub_le hg hgb (-R) R s)
        (inv_nonneg.mpr (by linarith))
    _ = _ := by field_simp

/-- Every fixed horizontal translation has vanishing bounded-test defect as
the averaging radii tend to infinity, even when the good events vary. -/
theorem tendsto_average_translation_defect (A : HorizontalAction Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : ℕ → Set Ω) (hGpos : ∀ n, μ (G n) ≠ 0)
    (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRlim : Tendsto R atTop atTop)
    (s : ℝ) {f : Ω → ℝ} (hf : Measurable f) (hB : Bornology.IsBounded (range f)) :
    Tendsto (fun n => (∫ ω, f (A.act s ω) ∂A.average μ (G n) (R n)) -
      ∫ ω, f ω ∂A.average μ (G n) (R n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB
  have hb (ω : Ω) : ‖f ω‖ ≤ M := hM _ (mem_range_self _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    integral_average_translate_sub_le A μ (hGpos n) (hR n) s hf hb)
      (hRlim.const_div_atTop (M * |s|))

end HorizontalAction

end
end StationaryFieldAverages
end SineBetaDLR

end
