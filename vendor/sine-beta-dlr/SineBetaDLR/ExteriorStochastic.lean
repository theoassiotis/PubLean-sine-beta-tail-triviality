module

public import SineBetaDLR.ExteriorTailBounds
public import SineBetaDLR.ReplacementMoments

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def exteriorDiscrepancyIntegrand (S D : Ω × ℝ → ℝ) (p : Ω × (ℝ × ℝ)) : ℝ :=
  S (p.1, p.2.1) * D (p.1, p.2.2) / (p.2.1 + p.2.2) ^ 2

theorem measurable_exteriorDiscrepancyIntegrand {S D : Ω × ℝ → ℝ}
    (hS : Measurable S) (hD : Measurable D) :
    Measurable (exteriorDiscrepancyIntegrand S D) :=
  ((hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (hD.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).div
    (((measurable_fst.add measurable_snd).comp measurable_snd).pow_const 2)

theorem lintegral_abs_exteriorDiscrepancyIntegrand_le {μ : Measure Ω}
    {S D : Ω × ℝ → ℝ} (hS : Measurable S) (hD : Measurable D)
    {v : ℝ → ℝ} {A s t : ℝ} (hA : 0 ≤ A) (hs : 0 < s) (ht : 0 < t) (hvt : 0 ≤ v t)
    (hSM : (∫⁻ ω, ENNReal.ofReal ((S (ω,s)) ^ 2) ∂μ) ≤ ENNReal.ofReal (A * s))
    (hDM : (∫⁻ ω, ENNReal.ofReal ((D (ω,t)) ^ 2) ∂μ) ≤ ENNReal.ofReal (v t)) :
    (∫⁻ ω, ENNReal.ofReal |exteriorDiscrepancyIntegrand S D (ω,(s,t))| ∂μ) ≤
      ENNReal.ofReal (Real.sqrt A * exteriorVarianceKernel v s t) := by
  have hP : 0 < (s + t) ^ 2 := by positivity
  have hF : Measurable (fun ω => ENNReal.ofReal |S (ω,s) * D (ω,t)|) := by
    simpa only [Real.norm_eq_abs, Function.comp_apply, id_eq, Pi.mul_apply] using
      ((hS.comp (measurable_id.prodMk (measurable_const (a := s)))).mul
      (hD.comp (measurable_id.prodMk (measurable_const (a := t))))).norm.ennreal_ofReal
  have hp (ω : Ω) : ENNReal.ofReal |exteriorDiscrepancyIntegrand S D (ω,(s,t))| =
      (ENNReal.ofReal ((s + t) ^ 2))⁻¹ * ENNReal.ofReal |S (ω,s) * D (ω,t)| := by
    rw [exteriorDiscrepancyIntegrand, abs_div, abs_of_pos hP,
      ENNReal.ofReal_div_of_pos hP, ENNReal.div_eq_inv_mul]
  simp_rw [hp]
  rw [lintegral_const_mul _ hF]
  have hc := lintegral_abs_mul_le_rpow μ (hS.comp (measurable_id.prodMk (measurable_const (a := s))))
    (hD.comp (measurable_id.prodMk (measurable_const (a := t))))
  simp only [Function.comp_apply, id_eq] at hc
  calc
    _ ≤ (ENNReal.ofReal ((s + t) ^ 2))⁻¹ *
        (ENNReal.ofReal (A * s) ^ (1 / 2 : ℝ) * ENNReal.ofReal (v t) ^ (1 / 2 : ℝ)) := by
      gcongr
      exact hc.trans (mul_le_mul' (ENNReal.rpow_le_rpow hSM (by norm_num))
        (ENNReal.rpow_le_rpow hDM (by norm_num)))
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) (mul_nonneg hA hs.le) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) hvt (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← Real.sqrt_mul (mul_nonneg hA hs.le),
        show A * s * v t = A * (s * v t) by ring,
        Real.sqrt_mul hA, ← ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_div_of_pos hP, mul_div_assoc]
      rfl

/-- Tonelli and Cauchy--Schwarz in the boundary estimate (44). -/
theorem lintegral_exteriorDiscrepancy_le {μ : Measure Ω} [SFinite μ]
    {S D : Ω × ℝ → ℝ} (hS : Measurable S) (hD : Measurable D)
    {v : ℝ → ℝ} (hv : Measurable v) {A C L : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 < t → 0 ≤ v t ∧ v t ≤ C * t)
    (hSM : ∀ s ∈ Ioo 0 L,
      (∫⁻ ω, ENNReal.ofReal ((S (ω,s)) ^ 2) ∂μ) ≤ ENNReal.ofReal (A * s))
    (hDM : ∀ t > 0,
      (∫⁻ ω, ENNReal.ofReal ((D (ω,t)) ^ 2) ∂μ) ≤ ENNReal.ofReal (v t)) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |exteriorDiscrepancyIntegrand S D (ω,p)|
      ∂exteriorTailMeasure L ∂μ) ≤
      ENNReal.ofReal (Real.sqrt A * exteriorVarianceTailIntegral v L) := by
  let T := exteriorTailMeasure L
  let _ : SFinite T := by dsimp [T, exteriorTailMeasure]; infer_instance
  let F := exteriorDiscrepancyIntegrand S D
  have hF := measurable_exteriorDiscrepancyIntegrand hS hD
  have hTail := integrable_exteriorVarianceKernel hv hC (fun t ht => (hV t ht).2) L
  have hInt : Integrable (fun p : ℝ × ℝ => Real.sqrt A * exteriorVarianceKernel v p.1 p.2) T :=
    hTail.const_mul _
  change (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |F (ω,p)| ∂T ∂μ) ≤ _
  have hAbs : Measurable (fun p : Ω × (ℝ × ℝ) => ENNReal.ofReal |F p|) := by
    simpa only [Real.norm_eq_abs] using hF.norm.ennreal_ofReal
  rw [lintegral_lintegral_swap hAbs.aemeasurable]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (Real.sqrt A * exteriorVarianceKernel v p.1 p.2) ∂T := by
      apply lintegral_mono_ae
      filter_upwards [ae_mem_exteriorTailMeasure L] with p hp
      exact lintegral_abs_exteriorDiscrepancyIntegrand_le hS hD hA hp.1.1 hp.2
        (hV p.2 hp.2).1 (hSM p.1 hp.1) (hDM p.2 hp.2)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt
        (ae_of_all _ (fun p => mul_nonneg (Real.sqrt_nonneg _) (exteriorVarianceKernel_nonneg _ _ _))),
        integral_const_mul, exteriorVarianceTailIntegral_eq_product hv hC (fun t ht => (hV t ht).2)]

/-- The boundary tail is absolutely integrable on the joint product. This
also gives absolute convergence for almost every configuration pair. -/
theorem integrable_exteriorDiscrepancyIntegrand {μ : Measure Ω} [SFinite μ]
    {S D : Ω × ℝ → ℝ} (hS : Measurable S) (hD : Measurable D)
    {v : ℝ → ℝ} (hv : Measurable v) {A C L : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 < t → 0 ≤ v t ∧ v t ≤ C * t)
    (hSM : ∀ s ∈ Ioo 0 L,
      (∫⁻ ω, ENNReal.ofReal ((S (ω,s)) ^ 2) ∂μ) ≤ ENNReal.ofReal (A * s))
    (hDM : ∀ t > 0,
      (∫⁻ ω, ENNReal.ofReal ((D (ω,t)) ^ 2) ∂μ) ≤ ENNReal.ofReal (v t)) :
    Integrable (exteriorDiscrepancyIntegrand S D) (μ.prod (exteriorTailMeasure L)) := by
  let T := exteriorTailMeasure L
  let _ : SFinite T := by dsimp [T, exteriorTailMeasure]; infer_instance
  let F := exteriorDiscrepancyIntegrand S D
  have hF := measurable_exteriorDiscrepancyIntegrand hS hD
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hF.enorm.aemeasurable]
  simp only [← ofReal_norm, Real.norm_eq_abs]
  exact (lintegral_exteriorDiscrepancy_le hS hD hv hA hC hV hSM hDM).trans_lt
    ENNReal.ofReal_lt_top

/-- The expected absolute value is bounded by the scalar majorant used in
(49), retaining the actual second moment `v` of the exterior count. -/
theorem integral_abs_exteriorDiscrepancy_le {μ : Measure Ω} [SFinite μ]
    {S D : Ω × ℝ → ℝ} (hS : Measurable S) (hD : Measurable D)
    {v : ℝ → ℝ} (hv : Measurable v) {A C L : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 < t → 0 ≤ v t ∧ v t ≤ C * t)
    (hSM : ∀ s ∈ Ioo 0 L,
      (∫⁻ ω, ENNReal.ofReal ((S (ω,s)) ^ 2) ∂μ) ≤ ENNReal.ofReal (A * s))
    (hDM : ∀ t > 0,
      (∫⁻ ω, ENNReal.ofReal ((D (ω,t)) ^ 2) ∂μ) ≤ ENNReal.ofReal (v t)) :
    (∫ ω, |∫ p, exteriorDiscrepancyIntegrand S D (ω,p) ∂exteriorTailMeasure L| ∂μ) ≤
      Real.sqrt A * exteriorVarianceTailIntegral v L := by
  let T := exteriorTailMeasure L
  let _ : SFinite T := by dsimp [T, exteriorTailMeasure]; infer_instance
  let F := exteriorDiscrepancyIntegrand S D
  have hm := measurable_exteriorDiscrepancyIntegrand hS hD
  have hF := integrable_exteriorDiscrepancyIntegrand hS hD hv hA hC hV hSM hDM
  have hNonneg : 0 ≤ Real.sqrt A * exteriorVarianceTailIntegral v L :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ =>
      integral_nonneg fun _ => exteriorVarianceKernel_nonneg _ _ _)
  have hAbs := hF.norm
  have hRhs : (∫ ω, ∫ p, ‖F (ω,p)‖ ∂T ∂μ) ≤
      Real.sqrt A * exteriorVarianceTailIntegral v L := by
    apply (ENNReal.ofReal_le_ofReal_iff hNonneg).mp
    rw [← integral_prod _ hAbs, ofReal_integral_eq_lintegral_ofReal hAbs
      (ae_of_all _ fun _ => norm_nonneg _), lintegral_prod _ hm.norm.ennreal_ofReal.aemeasurable]
    simp only [Real.norm_eq_abs]
    exact lintegral_exteriorDiscrepancy_le hS hD hv hA hC hV hSM hDM
  simp_rw [← Real.norm_eq_abs]
  apply le_trans _ hRhs
  apply integral_mono_ae hF.integral_prod_left.norm hF.integral_norm_prod_left
  exact ae_of_all _ fun ω => norm_integral_le_integral_norm _

end
end SineBetaDLR
end
