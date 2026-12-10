module

public import SineBetaDLR.TruncatedField
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace SineBetaDLR

noncomputable section

/-- Pairing with unit mass distributed uniformly on the circle about a
particle at x. -/
def smearedChargeTest (ε : ℝ) (φ : Plane → ℝ) (x : ℝ) : ℝ :=
  planeCircleAverage ε (fun X => φ (X + onAxis x))

/-- The cutoff field has the same background and circle-smeared particles. -/
def SmearedDivergenceCompatible (ε : ℝ) (γ : Configuration) (F : Plane → Plane) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    (∫ X, fderiv ℝ φ X (F X)) =
      2 * Real.pi * ((∫ x, smearedChargeTest ε φ x ∂γ.measure) - ∫ x, φ (onAxis x))

theorem smearedChargeTest_eq_integral (ε : ℝ) {φ : Plane → ℝ} (hφ : Measurable φ)
    (x : ℝ) : smearedChargeTest ε φ x =
      ∫ X, φ (X + onAxis x) ∂truncationCircleMeasure ε := by
  exact (integral_truncationCircleMeasure ε _ (hφ.comp (measurable_id.add_const _))).symm

theorem measurable_smearedChargeTest (ε : ℝ) {φ : Plane → ℝ} (hφ : Measurable φ) :
    Measurable (smearedChargeTest ε φ) := by
  have hM : Measurable (fun p : ℝ × Plane => φ (p.2 + onAxis p.1)) :=
    hφ.comp (measurable_snd.add (continuous_onAxis.measurable.comp measurable_fst))
  rw [funext (smearedChargeTest_eq_integral ε hφ)]
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := truncationCircleMeasure ε)).measurable

theorem norm_smearedChargeTest_le (ε : ℝ) {φ : Plane → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hB : ∀ X, ‖φ X‖ ≤ M) (x : ℝ) : ‖smearedChargeTest ε φ x‖ ≤ M := by
  rw [smearedChargeTest_eq_integral ε hφ]
  simpa using (norm_integral_le_of_norm_le_const (μ := truncationCircleMeasure ε)
    (ae_of_all _ fun X => hB (X + onAxis x)))

theorem smearedChargeTest_eq_zero_of_outside {φ : Plane → ℝ} {ε R : ℝ}
    (hε : 0 < ε) (hS : ∀ X ∉ Metric.closedBall (0 : Plane) R, φ X = 0)
    {x : ℝ} (hx : x ∉ Icc (-(R+ε)) (R+ε)) :
    smearedChargeTest ε φ x = 0 := by
  have hAbs : R + ε < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
  have hz (θ : ℝ) : φ (planePolar ε θ + onAxis x) = 0 := by
    apply hS
    intro hMem
    have hX : ‖planePolar ε θ + onAxis x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hMem
    have hTri := norm_le_norm_add_norm_sub (planePolar ε θ + onAxis x) (onAxis x)
    rw [norm_onAxis, add_sub_cancel_right, planePolar, norm_smul, norm_planeUnitCircle,
      mul_one, Real.norm_eq_abs, abs_of_pos hε] at hTri
    unfold planePolar at hX
    linarith
  unfold smearedChargeTest planeCircleAverage
  simp only [hz, intervalIntegral.integral_zero, mul_zero]

theorem integrable_smearedChargeTest (γ : Configuration) {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hc : HasCompactSupport φ) :
    Integrable (smearedChargeTest ε φ) γ.measure := by
  obtain ⟨R, _, hS⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  have hs : Function.support (smearedChargeTest ε φ) ⊆ Icc (-(R+ε)) (R+ε) := by
    intro x hx
    by_contra hn
    exact hx (smearedChargeTest_eq_zero_of_outside hε
      (fun _ hy => image_eq_zero_of_notMem_tsupport (fun hz => hy (hS hz))) hn)
  exact (integrableOn_iff_integrable_of_support_subset (μ := γ.measure) hs).mp
    (γ.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) _)

private theorem exists_bound_fderiv_norm {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖fderiv ℝ φ X‖ ≤ C := by
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport φ) from hc).bddAbove_image
    (hφ.continuous_fderiv (by norm_num)).norm.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun X => ?_⟩
  by_cases hx : X ∈ tsupport φ
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, norm_zero]
    exact le_max_left _ _

private theorem integrable_truncationGradient_translate (ε : ℝ) (a : Plane) :
    Integrable (fun X => truncationGradient ε (X-a)) := by
  have h := measurePreserving_sub_right (volume : Measure Plane) a
  have hEmb : MeasurableEmbedding (fun X : Plane => X - a) := by
    have he : MeasurableEmbedding (fun X : Plane => X + -a) :=
      (Homeomorph.addRight (-a)).measurableEmbedding
    simpa only [sub_eq_add_neg] using he
  exact (h.integrable_comp_emb hEmb).mpr (integrable_truncationGradient ε)

/-- The truncation correction applies the one-particle divergence identity
to every particle whose circle can meet the compact support. -/
theorem integral_fderiv_cutoffCorrection (γ : Configuration) {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ X, fderiv ℝ φ X (cutoffCorrection γ ε X)) =
      2 * Real.pi * ((∫ x, φ (onAxis x) ∂γ.measure) -
        ∫ x, smearedChargeTest ε φ x ∂γ.measure) := by
  obtain ⟨R, _, hSupp⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  let S := Icc (-(R+ε)) (R+ε)
  let μ := γ.measure.restrict S
  let f := fun X x => fderiv ℝ φ X (truncationGradient ε (X - onAxis x))
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact ENNReal.natCast_ne_top _)
  have hCont := hd.continuous_fderiv (by norm_num)
  have hEval : Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hM : Measurable (Function.uncurry f) := hEval.measurable.comp
    ((hCont.measurable.comp measurable_fst).prodMk ((measurable_truncationGradient ε).comp
      (measurable_fst.sub (continuous_onAxis.measurable.comp measurable_snd))))
  obtain ⟨C, _, hB⟩ := exists_bound_fderiv_norm hd hc
  have hI (x : ℝ) : Integrable (fun X => f X x) :=
    ((integrable_truncationGradient_translate ε (onAxis x)).norm.const_mul C).mono'
      ((hM.comp measurable_prodMk_right).aestronglyMeasurable)
      (ae_of_all _ fun X => ((fderiv ℝ φ X).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB X) (norm_nonneg _)))
  have hProd : Integrable (Function.uncurry f) ((volume : Measure Plane).prod μ) := by
    apply (integrable_prod_iff' hM.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hI, ?_⟩
    have hm := hM.norm.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure Plane))
    apply (integrable_const (μ := μ) (C * ∫ X, ‖truncationGradient ε X‖)).mono'
      hm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ X, C * ‖truncationGradient ε (X - onAxis x)‖ := by
        apply integral_mono (hI x).norm
          ((integrable_truncationGradient_translate ε (onAxis x)).norm.const_mul C)
        exact fun X => ((fderiv ℝ φ X).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB X) (norm_nonneg _))
      _ = C * ∫ X, ‖truncationGradient ε X‖ := by
        rw [integral_const_mul]
        congr 1
        have h := measurePreserving_sub_right (volume : Measure Plane) (onAxis x)
        have he : MeasurableEmbedding (fun X : Plane => X - onAxis x) := by
          have he' : MeasurableEmbedding (fun X : Plane => X + -onAxis x) :=
            (Homeomorph.addRight (-onAxis x)).measurableEmbedding
          simpa only [sub_eq_add_neg] using he'
        exact h.integral_comp he (fun X => ‖truncationGradient ε X‖)
  have hInner (X : Plane) : fderiv ℝ φ X (cutoffCorrection γ ε X) = ∫ x, f X x ∂μ := by
    by_cases hX : X ∈ tsupport φ
    · have hXnorm : ‖X‖ + ε ≤ R + ε := by
        have hx : ‖X‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hSupp hX
        linarith
      rw [cutoffCorrection_eq_integral_restrict γ hXnorm,
        ← (fderiv ℝ φ X).integral_comp_comm ((integrable_cutoffCorrection_term γ ε X).restrict)]
    · simp [f, fderiv_of_notMem_tsupport (𝕜 := ℝ) hX]
  have hOriginal : (∫ x, φ (onAxis x) ∂μ) = ∫ x, φ (onAxis x) ∂γ.measure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply hx
    have hb : |x| ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_onAxis] using hSupp hmem
    exact abs_le.mp (hb.trans (le_add_of_nonneg_right hε.le))
  have hSmear : (∫ x, smearedChargeTest ε φ x ∂μ) =
      ∫ x, smearedChargeTest ε φ x ∂γ.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ =>
      smearedChargeTest_eq_zero_of_outside hε
        (fun _ hy => image_eq_zero_of_notMem_tsupport (fun hz => hy (hSupp hz)))
  simp_rw [hInner]
  rw [integral_integral_swap hProd]
  have hEvalIntegral (x : ℝ) : (∫ X, f X x) =
      2 * Real.pi * (φ (onAxis x) - smearedChargeTest ε φ x) := by
    rw [smearedChargeTest_eq_integral ε hd.continuous.measurable]
    exact integral_fderiv_shifted_truncationGradient hd hε (onAxis x)
  simp_rw [hEvalIntegral]
  have hIOriginal : Integrable (fun x => φ (onAxis x)) μ := (integrable_chargeTest γ hc).restrict
  have hISmeared : Integrable (smearedChargeTest ε φ) μ := (integrable_smearedChargeTest γ hε hc).restrict
  rw [integral_const_mul, integral_sub hIOriginal hISmeared, hOriginal, hSmear]

theorem DivergenceCompatible.truncated {γ : Configuration} {ε q : ℝ}
    {E : Plane → Plane} (hE : DivergenceCompatible γ E) (hL : LocallyLq q E)
    (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε) :
    SmearedDivergenceCompatible ε γ (truncatedField γ E ε) := by
  intro φ hφ hc
  have hd : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hi := integrable_divergencePairing hq hL hd hc
  have hC := integrable_divergencePairing hq
    (locallyLq_cutoffCorrection γ ε (zero_lt_one.trans_le hq) hq₂) hd hc
  change (∫ X, fderiv ℝ φ X (E X - cutoffCorrection γ ε X)) = _
  simp only [map_sub]
  rw [integral_sub hi hC, hE φ hφ hc, integral_fderiv_cutoffCorrection γ hε hd hc]
  ring

end

end SineBetaDLR

end
