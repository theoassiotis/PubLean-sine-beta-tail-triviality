module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SineBetaDLR
noncomputable section

/-- The positive scalar majorant in Sections 6.2--6.3. -/
def exteriorTailKernel (s t : ℝ) : ℝ := Real.sqrt (s * t)/(s + t)^2

theorem exteriorTailKernel_nonneg (s t : ℝ) : 0 ≤ exteriorTailKernel s t := by
  exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem measurable_exteriorTailKernel : Measurable (fun p : ℝ × ℝ => exteriorTailKernel p.1 p.2) := by
  exact (Real.continuous_sqrt.measurable.comp (measurable_fst.mul measurable_snd)).div
    ((measurable_fst.add measurable_snd).pow_const 2)

private theorem exteriorTailKernel_one_le {t : ℝ} (ht : 0 < t) :
    exteriorTailKernel 1 t ≤ (1 + t)^(-(3 / 2 : ℝ)) := by
  have hp : 0 < 1 + t := by linarith
  rw [exteriorTailKernel, one_mul]
  calc
    _ ≤ Real.sqrt (1 + t)/(1 + t)^2 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (sq_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hp]
      norm_num

private theorem integrable_tailEnvelope :
    IntegrableOn (fun t : ℝ => (1 + t)^(-(3 / 2 : ℝ))) (Ioi 0) := by
  simpa only [add_comm] using
    (integrableOn_add_rpow_Ioi_of_lt (a := -(3 / 2 : ℝ)) (m := 1) (c := 0)
      (by norm_num) (by norm_num))

private theorem integral_tailEnvelope :
    (∫ t in Ioi (0 : ℝ), (1 + t)^(-(3 / 2 : ℝ))) = 2 := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ => -2 * (1 + u)^(-(1 / 2 : ℝ)))
      ((1 + t)^(-(3 / 2 : ℝ))) t := by
    intro t ht
    have hp : 1 + t ≠ 0 := by linarith [ht.out]
    convert (((hasDerivAt_id t).const_add 1).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hp)).const_mul (-2)
      using 1
    · ext u
      simp only [id_eq]
    · norm_num
      ring
  have ht0 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have ht : Tendsto (fun u : ℝ => -2 * (1 + u)^(-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    convert (ht0.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul (-2) using 1 <;> simp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd integrable_tailEnvelope ht]
  norm_num

theorem integrableOn_exteriorTailKernel_one : IntegrableOn (exteriorTailKernel 1) (Ioi 0) := by
  apply integrable_tailEnvelope.mono'
    (measurable_exteriorTailKernel.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖exteriorTailKernel 1 t‖ ≤ (1 + t)^(-(3 / 2 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (exteriorTailKernel_nonneg 1 t)]
  exact exteriorTailKernel_one_le ht

theorem integral_exteriorTailKernel_one_le :
    (∫ t in Ioi (0 : ℝ), exteriorTailKernel 1 t) ≤ 2 := by
  rw [← integral_tailEnvelope]
  apply integral_mono_ae integrableOn_exteriorTailKernel_one integrable_tailEnvelope
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact exteriorTailKernel_one_le ht

/-- The change of scale behind the uniform bound. -/
theorem exteriorTailKernel_scale {s : ℝ} (hs : 0 < s) (t : ℝ) :
    exteriorTailKernel s (s * t) = exteriorTailKernel 1 t / s := by
  have he : s*(s * t) = s ^ 2*t := by ring
  rw [exteriorTailKernel, he, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_of_pos hs,
    exteriorTailKernel, one_mul]
  field_simp [hs.ne']

theorem integrableOn_exteriorTailKernel {s : ℝ} (hs : 0 < s) :
    IntegrableOn (exteriorTailKernel s) (Ioi 0) := by
  have hc : IntegrableOn (fun t => exteriorTailKernel s (s * t)) (Ioi 0) := by
    simp_rw [exteriorTailKernel_scale hs]
    exact integrableOn_exteriorTailKernel_one.div_const s
  simpa only [mul_zero] using
    (integrableOn_Ioi_comp_mul_left_iff (exteriorTailKernel s) 0 hs).mp hc

theorem integral_exteriorTailKernel_scale {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), exteriorTailKernel s t) = ∫ t in Ioi (0 : ℝ), exteriorTailKernel 1 t := by
  have he := integral_comp_mul_left_Ioi' (exteriorTailKernel s) 0 hs
  simp only [mul_zero, smul_eq_mul] at he
  simp_rw [exteriorTailKernel_scale hs] at he
  rw [integral_div] at he
  field_simp [hs.ne'] at he
  exact he.symm

/-- The scalar integral is bounded independently of its positive parameter. -/
theorem integral_exteriorTailKernel_bounds {s : ℝ} (hs : 0 < s) :
    0 ≤ (∫ t in Ioi (0 : ℝ), exteriorTailKernel s t) ∧
      (∫ t in Ioi (0 : ℝ), exteriorTailKernel s t) ≤ 2 := by
  refine ⟨integral_nonneg (fun t => exteriorTailKernel_nonneg s t), ?_⟩
  rw [integral_exteriorTailKernel_scale hs]
  exact integral_exteriorTailKernel_one_le

/-- Lebesgue measure on the scalar tail rectangle. -/
def exteriorTailMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioi 0))

theorem ae_mem_exteriorTailMeasure (L : ℝ) :
    ∀ᵐ p ∂exteriorTailMeasure L, p.1 ∈ Ioo 0 L ∧ p.2 ∈ Ioi 0 := by
  rw [exteriorTailMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)

/-- The double majorant in (44) is integrable. -/
theorem integrable_exteriorTailKernel (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => exteriorTailKernel p.1 p.2) (exteriorTailMeasure L) := by
  apply (integrable_prod_iff measurable_exteriorTailKernel.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integrableOn_exteriorTailKernel hs.1
  · have hm := measurable_exteriorTailKernel.stronglyMeasurable.norm.integral_prod_right'
      (ν := volume.restrict (Ioi 0))
    apply (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have he : (fun t : ℝ => ‖exteriorTailKernel s t‖) = exteriorTailKernel s := by
      ext t
      rw [Real.norm_eq_abs, abs_of_nonneg (exteriorTailKernel_nonneg s t)]
    rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_exteriorTailKernel_bounds hs.1).1]
    exact (integral_exteriorTailKernel_bounds hs.1).2

theorem integral_exteriorTailKernel_rectangle_le {L : ℝ} (hL : 0 ≤ L) :
    (∫ p, exteriorTailKernel p.1 p.2 ∂exteriorTailMeasure L) ≤ 2 * L := by
  rw [exteriorTailMeasure, integral_prod _ (integrable_exteriorTailKernel L)]
  calc
    _ ≤ ∫ s in Ioo (0 : ℝ) L, (2 : ℝ) := by
      apply integral_mono_ae (integrable_exteriorTailKernel L).integral_prod_left (integrable_const 2)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (integral_exteriorTailKernel_bounds hs.1).2
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hL]
      simp only [sub_zero, smul_eq_mul]
      ring

/-- Replace the linear count majorant `t` by an abstract discrepancy function. -/
def exteriorVarianceKernel (v : ℝ → ℝ) (s t : ℝ) : ℝ := Real.sqrt (s*v t)/(s + t)^2

theorem measurable_exteriorVarianceKernel {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (fun p : ℝ × ℝ => exteriorVarianceKernel v p.1 p.2) := by
  exact (Real.continuous_sqrt.measurable.comp (measurable_fst.mul (hv.comp measurable_snd))).div
    ((measurable_fst.add measurable_snd).pow_const 2)

theorem exteriorVarianceKernel_nonneg (v : ℝ → ℝ) (s t : ℝ) :
    0 ≤ exteriorVarianceKernel v s t := div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem exteriorVarianceKernel_le {v : ℝ → ℝ} {C s t : ℝ} (hC : 0 ≤ C)
    (hs : 0 ≤ s) (_ht : 0 ≤ t) (hvt : v t ≤ C * t) :
    exteriorVarianceKernel v s t ≤ Real.sqrt C * exteriorTailKernel s t := by
  rw [exteriorVarianceKernel, exteriorTailKernel, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ Real.sqrt (s * (C * t)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvt hs)
    _ = _ := by
      rw [show s * (C * t) = C*(s * t) by ring, Real.sqrt_mul hC]

theorem integrableOn_exteriorVarianceKernel {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    {s : ℝ} (hs : 0 < s) : IntegrableOn (exteriorVarianceKernel v s) (Ioi 0) := by
  have hm : Measurable (exteriorVarianceKernel v s) :=
    (measurable_exteriorVarianceKernel hv).comp (measurable_const.prodMk measurable_id)
  apply ((integrableOn_exteriorTailKernel hs).const_mul (Real.sqrt C)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (exteriorVarianceKernel_nonneg v s t)]
  exact exteriorVarianceKernel_le hC hs.le ht.le (hV t ht)

theorem integral_exteriorVarianceKernel_bounds {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    {s : ℝ} (hs : 0 < s) :
    0 ≤ (∫ t in Ioi (0 : ℝ), exteriorVarianceKernel v s t) ∧
      (∫ t in Ioi (0 : ℝ), exteriorVarianceKernel v s t) ≤ 2 * Real.sqrt C := by
  refine ⟨integral_nonneg (fun t => exteriorVarianceKernel_nonneg v s t), ?_⟩
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.sqrt C * exteriorTailKernel s t := by
      apply integral_mono_ae (integrableOn_exteriorVarianceKernel hv hC hV hs)
        ((integrableOn_exteriorTailKernel hs).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact exteriorVarianceKernel_le hC hs.le ht.le (hV t ht)
    _ = Real.sqrt C * ∫ t in Ioi (0 : ℝ), exteriorTailKernel s t := integral_const_mul _ _
    _ ≤ Real.sqrt C * 2 := mul_le_mul_of_nonneg_left
      (integral_exteriorTailKernel_bounds hs).2 (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem integrable_exteriorVarianceKernel {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => exteriorVarianceKernel v p.1 p.2) (exteriorTailMeasure L) := by
  apply ((integrable_exteriorTailKernel L).const_mul (Real.sqrt C)).mono'
    (measurable_exteriorVarianceKernel hv).aestronglyMeasurable
  filter_upwards [ae_mem_exteriorTailMeasure L] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (exteriorVarianceKernel_nonneg v p.1 p.2)]
  exact exteriorVarianceKernel_le hC hp.1.1.le hp.2.le (hV p.2 hp.2)

/-- The abstract double integral has an `O(L)` bound under a linear majorant. -/
theorem integral_exteriorVarianceKernel_le {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫ p, exteriorVarianceKernel v p.1 p.2 ∂exteriorTailMeasure L) ≤ 2 * Real.sqrt C * L := by
  calc
    _ ≤ ∫ p, Real.sqrt C * exteriorTailKernel p.1 p.2 ∂exteriorTailMeasure L := by
      apply integral_mono_ae (integrable_exteriorVarianceKernel hv hC hV L)
        ((integrable_exteriorTailKernel L).const_mul _)
      filter_upwards [ae_mem_exteriorTailMeasure L] with p hp
      exact exteriorVarianceKernel_le hC hp.1.1.le hp.2.le (hV p.2 hp.2)
    _ = Real.sqrt C * ∫ p, exteriorTailKernel p.1 p.2 ∂exteriorTailMeasure L := integral_const_mul _ _
    _ ≤ Real.sqrt C * (2 * L) :=
      mul_le_mul_of_nonneg_left (integral_exteriorTailKernel_rectangle_le hL) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The kernel obtained from `s=L * u`, `t=L * r` after division by `L`. -/
def exteriorScaledVarianceKernel (v : ℝ → ℝ) (L u r : ℝ) : ℝ :=
  Real.sqrt (u*(v (L * r) / L))/(u + r)^2

theorem measurable_exteriorScaledVarianceKernel {v : ℝ → ℝ} (hv : Measurable v) (L : ℝ) :
    Measurable (fun p : ℝ × ℝ => exteriorScaledVarianceKernel v L p.1 p.2) := by
  exact (Real.continuous_sqrt.measurable.comp
    (measurable_fst.mul ((hv.comp (measurable_snd.const_mul L)).div_const L))).div
    ((measurable_fst.add measurable_snd).pow_const 2)

theorem exteriorScaledVarianceKernel_nonneg (v : ℝ → ℝ) (L u r : ℝ) :
    0 ≤ exteriorScaledVarianceKernel v L u r := div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem exteriorVarianceKernel_scale (v : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (u r : ℝ) :
    exteriorVarianceKernel v (L * u) (L * r) = exteriorScaledVarianceKernel v L u r / L := by
  have he : (L * u)*v (L * r) = L ^ 2*(u*(v (L * r) / L)) := by field_simp
  rw [exteriorVarianceKernel, he, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq_eq_abs,
    abs_of_pos hL, exteriorScaledVarianceKernel]
  field_simp [hL.ne']

theorem exteriorScaledVarianceKernel_le {v : ℝ → ℝ} {C L u r : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t) (hL : 0 < L) (hu : 0 ≤ u) (hr : 0 < r) :
    exteriorScaledVarianceKernel v L u r ≤ Real.sqrt C * exteriorTailKernel u r := by
  have he : v (L * r) / L ≤ C * r := by
    apply (div_le_iff₀ hL).mpr
    nlinarith [hV (L * r) (mul_pos hL hr)]
  exact exteriorVarianceKernel_le (v := fun t => v (L*t) / L) hC hu hr.le he

theorem integrable_exteriorScaledVarianceKernel {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    {L : ℝ} (hL : 0 < L) :
    Integrable (fun p : ℝ × ℝ => exteriorScaledVarianceKernel v L p.1 p.2) (exteriorTailMeasure 1) := by
  apply ((integrable_exteriorTailKernel 1).const_mul (Real.sqrt C)).mono'
    (measurable_exteriorScaledVarianceKernel hv L).aestronglyMeasurable
  filter_upwards [ae_mem_exteriorTailMeasure 1] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (exteriorScaledVarianceKernel_nonneg v L p.1 p.2)]
  exact exteriorScaledVarianceKernel_le hC hV hL hp.1.1.le hp.2

private theorem exteriorScaledVarianceKernel_tendsto_zero {v : ℝ → ℝ}
    (hsub : Tendsto (fun t : ℝ => v t / t) atTop (𝓝 0)) {u r : ℝ} (hr : 0 < r) :
    Tendsto (fun L : ℝ => exteriorScaledVarianceKernel v L u r) atTop (𝓝 0) := by
  have ht := hsub.comp (tendsto_id.atTop_mul_const hr)
  have hw : Tendsto (fun L : ℝ => v (L * r) / L) atTop (𝓝 0) := by
    have hm := ht.const_mul r
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    change r*(v (L * r)/(L * r)) = v (L * r) / L
    field_simp [hL.ne', hr.ne']
  have hs := (Real.continuous_sqrt.tendsto (u*(0 : ℝ))).comp (hw.const_mul u)
  simpa only [exteriorScaledVarianceKernel, Function.comp_apply, mul_zero, Real.sqrt_zero, zero_div] using
    hs.div_const ((u + r)^2)

/-- Dominated convergence for the scaled version of the tail integral in
(49). The integrable majorant is uniform in `L`. -/
theorem integral_exteriorScaledVarianceKernel_tendsto_zero {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    (hsub : Tendsto (fun t : ℝ => v t / t) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => ∫ p, exteriorScaledVarianceKernel v L p.1 p.2 ∂exteriorTailMeasure 1)
      atTop (𝓝 0) := by
  have hBound : ∀ᶠ L : ℝ in atTop, ∀ᵐ p ∂exteriorTailMeasure 1,
      ‖exteriorScaledVarianceKernel v L p.1 p.2‖ ≤ Real.sqrt C * exteriorTailKernel p.1 p.2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    filter_upwards [ae_mem_exteriorTailMeasure 1] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (exteriorScaledVarianceKernel_nonneg v L p.1 p.2)]
    exact exteriorScaledVarianceKernel_le (u := p.1) (r := p.2) hC hV hL hp.1.1.le hp.2
  have hLimit : ∀ᵐ p ∂exteriorTailMeasure 1,
      Tendsto (fun L : ℝ => exteriorScaledVarianceKernel v L p.1 p.2) atTop (𝓝 0) := by
    filter_upwards [ae_mem_exteriorTailMeasure 1] with p hp
    exact exteriorScaledVarianceKernel_tendsto_zero (u := p.1) (r := p.2) hsub hp.2
  have he := tendsto_integral_filter_of_dominated_convergence
    (μ := exteriorTailMeasure 1)
    (F := fun L p => exteriorScaledVarianceKernel v L p.1 p.2)
    (f := fun _ => (0 : ℝ)) (fun p => Real.sqrt C * exteriorTailKernel p.1 p.2)
    (Eventually.of_forall (fun L => (measurable_exteriorScaledVarianceKernel hv L).aestronglyMeasurable))
    hBound ((integrable_exteriorTailKernel 1).const_mul (Real.sqrt C)) hLimit
  simpa only [integral_zero] using he

/-- The original iterated scalar tail integral. -/
def exteriorVarianceTailIntegral (v : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ s in Ioo 0 L, ∫ t in Ioi 0, exteriorVarianceKernel v s t

theorem exteriorVarianceTailIntegral_eq_product {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t) (L : ℝ) :
    exteriorVarianceTailIntegral v L =
      ∫ p, exteriorVarianceKernel v p.1 p.2 ∂exteriorTailMeasure L := by
  exact (integral_prod _ (integrable_exteriorVarianceKernel hv hC hV L)).symm

theorem exteriorVarianceTailIntegral_le {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ exteriorVarianceTailIntegral v L ∧ exteriorVarianceTailIntegral v L ≤ 2 * Real.sqrt C * L := by
  refine ⟨integral_nonneg (fun s => integral_nonneg (fun t => exteriorVarianceKernel_nonneg v s t)), ?_⟩
  rw [exteriorVarianceTailIntegral_eq_product hv hC hV]
  exact integral_exteriorVarianceKernel_le hv hC hV hL

private theorem exteriorVarianceTailIntegral_inner_scale (v : ℝ → ℝ) {L : ℝ}
    (hL : 0 < L) (u : ℝ) :
    (∫ t in Ioi (0 : ℝ), exteriorVarianceKernel v (L * u) t) =
      ∫ r in Ioi (0 : ℝ), exteriorScaledVarianceKernel v L u r := by
  have he := integral_comp_mul_left_Ioi' (exteriorVarianceKernel v (L * u)) 0 hL
  simp only [mul_zero, smul_eq_mul] at he
  simp_rw [exteriorVarianceKernel_scale v hL] at he
  rw [integral_div] at he
  field_simp [hL.ne'] at he
  exact he.symm

/-- The double change of scale used in (49), including its Jacobian factors. -/
theorem exteriorVarianceTailIntegral_div_eq_scaled {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    {L : ℝ} (hL : 0 < L) :
    exteriorVarianceTailIntegral v L / L =
      ∫ p, exteriorScaledVarianceKernel v L p.1 p.2 ∂exteriorTailMeasure 1 := by
  let f : ℝ → ℝ := fun s => ∫ t in Ioi (0 : ℝ), exteriorVarianceKernel v s t
  have hc : (∫ s in Ioo (0 : ℝ) L, f s) = L * ∫ u in Ioo (0 : ℝ) 1, f (L * u) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have he := intervalIntegral.mul_integral_comp_mul_left (f := f) (a := 0) (b := 1) L
    simpa only [mul_zero, mul_one] using he.symm
  calc
    _ = (L * ∫ u in Ioo (0 : ℝ) 1, f (L * u)) / L := by
      rw [exteriorVarianceTailIntegral]
      exact congrArg (fun z : ℝ => z / L) hc
    _ = ∫ u in Ioo (0 : ℝ) 1, f (L * u) := by field_simp
    _ = ∫ u in Ioo (0 : ℝ) 1, ∫ r in Ioi (0 : ℝ), exteriorScaledVarianceKernel v L u r := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      exact exteriorVarianceTailIntegral_inner_scale v hL u
    _ = _ := (integral_prod _ (integrable_exteriorScaledVarianceKernel hv hC hV hL)).symm

/-- Equation (49)'s scalar tail majorant is sublinear. -/
theorem exteriorVarianceTailIntegral_sublinear {v : ℝ → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ t : ℝ, 0 < t → v t ≤ C * t)
    (hsub : Tendsto (fun t : ℝ => v t / t) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => exteriorVarianceTailIntegral v L / L) atTop (𝓝 0) := by
  apply (integral_exteriorScaledVarianceKernel_tendsto_zero hv hC hV hsub).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (exteriorVarianceTailIntegral_div_eq_scaled hv hC hV hL).symm

end
end SineBetaDLR
end
