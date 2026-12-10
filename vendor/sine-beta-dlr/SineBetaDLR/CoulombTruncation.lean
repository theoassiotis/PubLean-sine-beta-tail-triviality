module

public import SineBetaDLR.ElectricEnergy
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

@[simp] theorem truncationGradient_zero (ε : ℝ) : truncationGradient ε 0 = 0 := by
  simp [truncationGradient]

theorem measurable_truncationGradient (ε : ℝ) : Measurable (truncationGradient ε) := by
  unfold truncationGradient
  apply Measurable.ite (measurableSet_lt measurable_norm measurable_const) _ measurable_const
  exact ((measurable_norm.pow_const 2).inv.neg).smul measurable_id

theorem norm_truncationGradient (ε : ℝ) (X : Plane) :
    ‖truncationGradient ε X‖ = if ‖X‖ < ε then ‖X‖⁻¹ else 0 := by
  unfold truncationGradient
  split_ifs with hX
  · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    by_cases hx : ‖X‖ = 0
    · simp [hx]
    · field_simp
  · simp

theorem support_truncationGradient_subset (ε : ℝ) :
    Function.support (truncationGradient ε) ⊆ Metric.ball 0 ε := by
  intro X hX
  by_contra hnot
  have hn : ¬‖X‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hnot
  exact hX (by simp [truncationGradient, hn])

/-- The planar Coulomb truncation gradient is globally in L^p for every
`0 < p < 2`; the origin assignment and the boundary circle do not contribute. -/
theorem integrable_norm_truncationGradient_rpow (ε : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    Integrable (fun X : Plane => ‖truncationGradient ε X‖ ^ p) volume := by
  have hm : Measurable (fun X : Plane => ‖truncationGradient ε X‖ ^ p) :=
    (measurable_truncationGradient ε).norm.pow_const p
  have hd : 1 ≤ Module.finrank ℝ Plane := by simp [Plane]
  have hpdim : p < Module.finrank ℝ Plane := by simpa [Plane] using hp2
  have hOn : IntegrableOn (fun X : Plane => ‖truncationGradient ε X‖ ^ p) (Metric.ball 0 ε) volume := by
    apply integrableOn_ball_of_norm_le_rpow hd hpdim (C := 1) _ hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with X hX
    have hx : ‖X‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hX
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      norm_truncationGradient, ite_eq_left hx, one_mul, Real.rpow_neg_eq_inv_rpow]
  apply (integrableOn_iff_integrable_of_support_subset (s := Metric.ball 0 ε) ?_).mp hOn
  intro X hX
  apply support_truncationGradient_subset ε
  intro hzero
  apply hX
  simp [hzero, Real.zero_rpow hp.ne']

theorem memLp_truncationGradient (ε : ℝ) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    MemLp (truncationGradient ε) (ENNReal.ofReal p) volume := by
  apply (integrable_norm_rpow_iff (measurable_truncationGradient ε).aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp.le] using integrable_norm_truncationGradient_rpow ε hp hp2

theorem integrable_truncationGradient (ε : ℝ) : Integrable (truncationGradient ε) volume := by
  have h := memLp_truncationGradient ε (p := 1) (by norm_num) (by norm_num)
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using h

                                                                         
def planeUnitCircle (θ : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr (Real.cos θ + Real.sin θ * Complex.I)

def planePolar (r θ : ℝ) : Plane := r • planeUnitCircle θ

@[simp] theorem norm_planeUnitCircle (θ : ℝ) : ‖planeUnitCircle θ‖ = 1 := by
  rw [planeUnitCircle, LinearIsometryEquiv.norm_map]
  rw [Complex.norm_def]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add, Complex.normSq_apply]
  simp_rw [← pow_two]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp] theorem norm_planePolar (r θ : ℝ) : ‖planePolar r θ‖ = |r| := by
  simp [planePolar, norm_smul, Real.norm_eq_abs]

theorem continuous_planeUnitCircle : Continuous planeUnitCircle := by
  unfold planeUnitCircle
  fun_prop

theorem continuous_planePolar : Continuous (fun p : ℝ × ℝ => planePolar p.1 p.2) :=
  continuous_fst.smul (continuous_planeUnitCircle.comp continuous_snd)

/-- Polar integration transports through the orthonormal complex/plane adapter,
so the Lebesgue normalization is exactly the one in Definition 2.5. -/
theorem integral_plane_polar (f : Plane → ℝ) :
    (∫ X, f X) = ∫ p in polarCoord.target, p.1 * f (planePolar p.1 p.2) := by
  have hmp := Complex.orthonormalBasisOneI.measurePreserving_repr
  rw [← hmp.integral_comp Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding]
  rw [← Complex.integral_comp_polarCoord_symm]
  congr 1
  ext p
  rw [Complex.polarCoord_symm_apply]
  change p.1 * f (Complex.orthonormalBasisOneI.repr
    ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I))) = _
  rw [show ((p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) =
    p.1 • (Real.cos p.2 + Real.sin p.2 * Complex.I) by simp [mul_add] ]
  rw [map_smul]
  rfl


private def planeRadialDerivative (φ : Plane → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ (planePolar p.1 p.2) (planeUnitCircle p.2)

private theorem continuous_planeRadialDerivative {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (planeRadialDerivative φ) :=
  ((hφ.continuous_fderiv one_ne_zero).comp continuous_planePolar).clm_apply
    (continuous_planeUnitCircle.comp continuous_snd)

private theorem hasDerivAt_plane_radial {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (r θ : ℝ) :
    HasDerivAt (fun s => φ (planePolar s θ)) (planeRadialDerivative φ (r,θ)) r := by
  have hp : HasDerivAt (fun s : ℝ => s • planeUnitCircle θ) (planeUnitCircle θ) r := by
    simpa using (hasDerivAt_id r).smul_const (planeUnitCircle θ)
  exact ((hφ.differentiable one_ne_zero (planePolar r θ)).hasFDerivAt).comp_hasDerivAt r hp

private theorem integral_plane_radial_derivative {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    (∫ r in (0 : ℝ)..ε, planeRadialDerivative φ (r,θ)) = φ (planePolar ε θ) - φ 0 := by
  have hc : Continuous (fun r => φ (planePolar r θ)) :=
    hφ.continuous.comp (continuous_id.smul continuous_const)
  have hd : Continuous (fun r => planeRadialDerivative φ (r,θ)) :=
    (continuous_planeRadialDerivative hφ).comp (continuous_id.prodMk continuous_const)
  simpa only [planePolar, zero_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.le hc.continuousOn
      (fun r _ => hasDerivAt_plane_radial hφ r θ) (hd.intervalIntegrable 0 ε)

private theorem polar_truncation_pairing {φ : Plane → ℝ} {ε r θ : ℝ} (hr : 0 < r) :
    r * fderiv ℝ φ (planePolar r θ) (truncationGradient ε (planePolar r θ)) =
      if r < ε then -planeRadialDerivative φ (r,θ) else 0 := by
  unfold truncationGradient
  rw [norm_planePolar, abs_of_pos hr]
  by_cases hre : r < ε
  · rw [ite_eq_left hre, ite_eq_left hre]
    simp only [planePolar, map_smul, smul_eq_mul, planeRadialDerivative]
    field_simp
  · simp [hre]

private theorem polar_integral_cutoff (ε : ℝ) (F : ℝ × ℝ → ℝ) :
    (∫ p in polarCoord.target, if p.1 < ε then F p else 0) =
      ∫ p in Ioo (0 : ℝ) ε ×ˢ Ioo (-Real.pi) Real.pi, F p := by
  let A : Set (ℝ × ℝ) := {p | p.1 < ε}
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_const
  change (∫ p in polarCoord.target, A.indicator F p) = _
  rw [integral_indicator hA, Measure.restrict_restrict hA]
  have hset : A ∩ polarCoord.target = Ioo (0 : ℝ) ε ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [A, polarCoord_target, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioi, mem_Ioo]
    tauto
  rw [hset]

                                                                         
                                                  
def planeCircleAverage (ε : ℝ) (φ : Plane → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, φ (planePolar ε θ)

/-- The exact radial distribution identity: the truncation gradient carries
`2π(δ₀ − uniform-circle_ε)` in its negative divergence. The proof only needs C¹
regularity, since the field is supported in the radius-`ε` ball. -/
theorem integral_fderiv_truncationGradient {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ X, fderiv ℝ φ X (truncationGradient ε X)) =
      2 * Real.pi * (φ 0 - planeCircleAverage ε φ) := by
  have hD := continuous_planeRadialDerivative hφ
  have hOn : IntegrableOn (fun p => -planeRadialDerivative φ p)
      (Ioo (0 : ℝ) ε ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    apply (hD.neg.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hI : Integrable (fun p => -planeRadialDerivative φ p)
      ((volume.restrict (Ioo (0 : ℝ) ε)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hOn
  rw [integral_plane_polar]
  have hpol : (∫ p in polarCoord.target,
      p.1 * fderiv ℝ φ (planePolar p.1 p.2) (truncationGradient ε (planePolar p.1 p.2))) =
      ∫ p in polarCoord.target, if p.1 < ε then -planeRadialDerivative φ p else 0 := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    exact polar_truncation_pairing hp.1
  rw [hpol, polar_integral_cutoff, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod _ hI, integral_integral_swap hI]
  have hinner (θ : ℝ) : (∫ r in Ioo (0 : ℝ) ε, -planeRadialDerivative φ (r,θ)) =
      φ 0 - φ (planePolar ε θ) := by
    rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) ε =ᵐ[volume] Ioc 0 ε),
      ← intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_neg,
      integral_plane_radial_derivative hφ hε θ]
    ring
  simp_rw [hinner]
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (-Real.pi) Real.pi =ᵐ[volume] Ioc (-Real.pi) Real.pi),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hcircle : IntervalIntegrable (fun θ => φ (planePolar ε θ)) volume (-Real.pi) Real.pi :=
    (hφ.continuous.comp ((continuous_const (y := ε)).smul continuous_planeUnitCircle)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hcircle, intervalIntegral.integral_const]
  unfold planeCircleAverage
  simp only [smul_eq_mul]
  field_simp
  ring


/-- The distribution pairing is an ordinary absolutely integrable Bochner
integral, even without compact support of the C¹ test. -/
theorem integrable_fderiv_truncationGradient {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ε : ℝ} (_hε : 0 < ε) :
    Integrable (fun X => fderiv ℝ φ X (truncationGradient ε X)) volume := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (((isCompact_closedBall (0 : Plane) ε).image (hφ.continuous_fderiv one_ne_zero)).isBounded)
  have heval : Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : Measurable (fun X => fderiv ℝ φ X (truncationGradient ε X)) :=
    heval.measurable.comp ((hφ.continuous_fderiv one_ne_zero).measurable.prodMk
      (measurable_truncationGradient ε))
  apply ((integrable_truncationGradient ε).norm.const_mul C).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro X
  by_cases hx : ‖X‖ < ε
  · have hnorm : ‖fderiv ℝ φ X‖ ≤ C := hC _ ⟨X, by simpa using hx.le, rfl⟩
    exact ((fderiv ℝ φ X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · simp [truncationGradient, hx]

                                                                          
def truncationCircleMeasure (ε : ℝ) : Measure Plane :=
  ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc (-Real.pi) Real.pi)).map
    (fun θ => planePolar ε θ)

instance truncationCircleMeasure_probability (ε : ℝ) : IsProbabilityMeasure (truncationCircleMeasure ε) := by
  have hm : Measurable (fun θ => planePolar ε θ) :=
    ((continuous_const (y := ε)).smul continuous_planeUnitCircle).measurable
  constructor
  rw [truncationCircleMeasure, Measure.map_apply hm MeasurableSet.univ]
  simp only [preimage_univ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    Real.volume_Ioc]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

theorem integral_truncationCircleMeasure (ε : ℝ) (φ : Plane → ℝ) (hφ : Measurable φ) :
    (∫ X, φ X ∂truncationCircleMeasure ε) = planeCircleAverage ε φ := by
  have hm : Measurable (fun θ => planePolar ε θ) :=
    ((continuous_const (y := ε)).smul continuous_planeUnitCircle).measurable
  rw [truncationCircleMeasure, integral_map hm.aemeasurable]
  · rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
    rfl
  · exact hφ.aestronglyMeasurable


theorem measurable_truncationPotential (ε : ℝ) : Measurable (truncationPotential ε) := by
  unfold truncationPotential
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  exact (Real.measurable_log.comp (measurable_const.div measurable_norm)).max measurable_const

theorem truncationPotential_nonneg (ε : ℝ) (X : Plane) : 0 ≤ truncationPotential ε X := by
  unfold truncationPotential
  split_ifs
  · rfl
  · exact le_max_right _ _

private theorem truncationPotential_eq_log {ε : ℝ} (hε : 0 < ε) {X : Plane}
    (hX : X ≠ 0) (hx : ‖X‖ ≤ ε) :
    truncationPotential ε X = Real.log ε - (1 / 2) * Real.log (‖X‖ ^ 2) := by
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX
  rw [truncationPotential, ite_eq_right hX, max_eq_left
    (Real.log_nonneg ((one_le_div hn).mpr hx)), Real.log_div hε.ne' hn.ne', Real.log_pow]
  ring

theorem truncationPotential_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {X : Plane} (hx : ε ≤ ‖X‖) :
    truncationPotential ε X = 0 := by
  by_cases hX : X = 0
  · simp [truncationPotential, hX]
  have hn := norm_pos_iff.mpr hX
  rw [truncationPotential, ite_eq_right hX, max_eq_right
    (Real.log_nonpos (div_nonneg hε.le hn.le) ((div_le_one hn).mpr hx))]

theorem truncationPotential_le_norm_gradient {ε : ℝ} (hε : 0 < ε) (X : Plane) :
    truncationPotential ε X ≤ ε * ‖truncationGradient ε X‖ := by
  by_cases hX : X = 0
  · simp [truncationPotential, hX]
  have hn := norm_pos_iff.mpr hX
  by_cases hx : ‖X‖ < ε
  · rw [truncationPotential, ite_eq_right hX, max_eq_left
      (Real.log_nonneg ((one_le_div hn).mpr hx.le)), norm_truncationGradient, ite_eq_left hx]
    simpa only [div_eq_mul_inv] using (Real.log_le_self (div_pos hε hn).le)
  · rw [truncationPotential_eq_zero_of_le hε (not_lt.mp hx), norm_truncationGradient, ite_eq_right hx]
    simp

theorem integrable_truncationPotential {ε : ℝ} (hε : 0 < ε) :
    Integrable (truncationPotential ε) volume := by
  apply ((integrable_truncationGradient ε).norm.const_mul ε).mono'
    (measurable_truncationPotential ε).aestronglyMeasurable
  apply ae_of_all
  intro X
  rw [Real.norm_eq_abs, abs_of_nonneg (truncationPotential_nonneg ε X)]
  exact truncationPotential_le_norm_gradient hε X

private theorem hasFDerivAt_truncationPotential_inside {ε : ℝ} (hε : 0 < ε) {X : Plane}
    (hX : X ≠ 0) (hx : ‖X‖ < ε) :
    HasFDerivAt (truncationPotential ε) (innerSL ℝ (truncationGradient ε X)) X := by
  have hn := norm_pos_iff.mpr hX
  have hl := (hasStrictFDerivAt_norm_sq X).hasFDerivAt.log (pow_ne_zero 2 hn.ne')
  have hd := (hl.const_mul (1 / 2 : ℝ)).const_sub (Real.log ε)
  have he : HasFDerivAt (truncationPotential ε)
      (-((1 / 2 : ℝ) • ((‖X‖ ^ 2)⁻¹ • (2 • innerSL ℝ X)))) X := by
    apply hd.congr_of_eventuallyEq
    have hlocal : ∀ᶠ Y : Plane in 𝓝 X, ‖Y‖ ∈ Ioo 0 ε :=
      (isOpen_Ioo.preimage continuous_norm).mem_nhds ⟨hn, hx⟩
    filter_upwards [hlocal] with Y hY
    exact truncationPotential_eq_log hε (norm_pos_iff.mp hY.1) hY.2.le
  convert he using 1
  ext V
  simp only [neg_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, truncationGradient, ite_eq_left hx,
    real_inner_smul_left]
  ring

theorem hasFDerivAt_truncationPotential {ε : ℝ} (hε : 0 < ε) {X : Plane}
    (hX : X ≠ 0) (hx : ‖X‖ ≠ ε) :
    HasFDerivAt (truncationPotential ε) (innerSL ℝ (truncationGradient ε X)) X := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · exact hasFDerivAt_truncationPotential_inside hε hX hx
  · have hg : truncationGradient ε X = 0 := by simp [truncationGradient, not_lt.mpr hx.le]
    rw [hg, map_zero]
    apply (hasFDerivAt_const (0 : ℝ) X).congr_of_eventuallyEq
    have he : ∀ᶠ Y : Plane in 𝓝 X, ε < ‖Y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx
    filter_upwards [he] with Y hY
    exact truncationPotential_eq_zero_of_le hε hY.le

                                                                             
                                                              
theorem ae_hasFDerivAt_truncationPotential {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ X : Plane ∂volume,
      HasFDerivAt (truncationPotential ε) (innerSL ℝ (truncationGradient ε X)) X := by
  have hzero : ∀ᵐ X : Plane ∂volume, X ≠ 0 := by simp [ae_iff, measure_singleton]
  have hsphere : ∀ᵐ X : Plane ∂volume, ‖X‖ ≠ ε := by
    change volume {X : Plane | ¬‖X‖ ≠ ε} = 0
    have hset : {X : Plane | ¬‖X‖ ≠ ε} = Metric.sphere (0 : Plane) ε := by
      ext X
      simp only [mem_ofPred_eq, not_not, Metric.mem_sphere, dist_zero_right]
    rw [hset]
    exact Measure.addHaar_sphere volume (0 : Plane) ε
  filter_upwards [hzero, hsphere] with X hX hx
  exact hasFDerivAt_truncationPotential hε hX hx


/-- The smearing measure is carried by the exact radius-`|ε|` circle. -/
theorem ae_truncationCircleMeasure_norm (ε : ℝ) :
    ∀ᵐ X ∂truncationCircleMeasure ε, ‖X‖ = |ε| := by
  have hm : Measurable (fun θ => planePolar ε θ) :=
    ((continuous_const (y := ε)).smul continuous_planeUnitCircle).measurable
  change truncationCircleMeasure ε {X : Plane | ¬‖X‖ = |ε|} = 0
  have hset : MeasurableSet {X : Plane | ¬‖X‖ = |ε|} :=
    (measurableSet_eq_fun measurable_norm measurable_const).compl
  rw [truncationCircleMeasure, Measure.map_apply hm hset]
  have he : (fun θ => planePolar ε θ) ⁻¹' {X : Plane | ¬‖X‖ = |ε|} = ∅ := by
    ext θ
    simp only [mem_preimage, mem_ofPred_eq, norm_planePolar, not_true_eq_false, mem_empty_iff_false]
  rw [he]
  exact measure_empty


private def smoothPositivePart (τ t : ℝ) : ℝ := t * Real.smoothTransition (t / τ)

private def positivePartSlope (s : ℝ) : ℝ :=
  Real.smoothTransition s + s * deriv Real.smoothTransition s

private theorem smoothTransition_deriv_zero {s : ℝ} (hs : s < 0 ∨ 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  rcases hs with hs | hs
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact Real.smoothTransition.zero_of_nonpos ht.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact Real.smoothTransition.one_of_one_le ht.le

private theorem positivePartSlope_zero {s : ℝ} (hs : s < 0) : positivePartSlope s = 0 := by
  simp [positivePartSlope, Real.smoothTransition.zero_of_nonpos hs.le,
    smoothTransition_deriv_zero (Or.inl hs)]

private theorem positivePartSlope_one {s : ℝ} (hs : 1 < s) : positivePartSlope s = 1 := by
  simp [positivePartSlope, Real.smoothTransition.one_of_one_le hs.le,
    smoothTransition_deriv_zero (Or.inr hs)]

private theorem exists_positivePartSlope_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s, ‖positivePartSlope s‖ ≤ M := by
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous positivePartSlope := Real.smoothTransition.continuous.add
    (continuous_id.mul ((contDiff_infty_iff_deriv.mp hχ).2.continuous))
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isCompact_Icc.image hc).isBounded
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro s
  by_cases hs0 : s < 0
  · rw [positivePartSlope_zero hs0, norm_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  · by_cases hs1 : 1 < s
    · rw [positivePartSlope_one hs1, norm_one]
      exact le_max_left _ _
    · exact (hB _ ⟨s, ⟨not_lt.mp hs0, not_lt.mp hs1⟩, rfl⟩).trans (le_max_right _ _)

private theorem contDiff_smoothPositivePart (τ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (smoothPositivePart τ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const τ))

private theorem hasDerivAt_smoothPositivePart {τ : ℝ} (_hτ : 0 < τ) (t : ℝ) :
    HasDerivAt (smoothPositivePart τ) (positivePartSlope (t / τ)) t := by
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := ((contDiff_infty_iff_deriv.mp hχ).1 (t / τ)).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const τ)
  convert (hasDerivAt_id t).mul hc using 1
  · rfl
  · dsimp [positivePartSlope]
    ring

private theorem smoothPositivePart_bounds {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    0 ≤ smoothPositivePart τ t ∧ smoothPositivePart τ t ≤ max t 0 := by
  by_cases ht : t ≤ 0
  · have he : Real.smoothTransition (t / τ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hτ.le)
    simp [smoothPositivePart, he, max_eq_right ht]
  · have htp : 0 ≤ t := (not_le.mp ht).le
    refine ⟨mul_nonneg htp (Real.smoothTransition.nonneg _), ?_⟩
    rw [max_eq_left htp]
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) htp).trans_eq (mul_one t)

private def regularizedLogRadius (ε τ : ℝ) (X : Plane) : ℝ :=
  Real.log ε - (1 / 2) * Real.log (‖X‖ ^ 2 + τ)

private def regularizedPotential (ε τ : ℝ) (X : Plane) : ℝ :=
  smoothPositivePart τ (regularizedLogRadius ε τ X)

private theorem contDiff_regularizedPotential (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (regularizedPotential ε τ) := by
  have hn : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun X : Plane => ‖X‖ ^ 2 + τ) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  have hl := hn.log (fun X => (add_pos_of_nonneg_of_pos (sq_nonneg ‖X‖) hτ).ne')
  exact (contDiff_smoothPositivePart τ).comp (contDiff_const.sub (contDiff_const.mul hl))

private theorem fderiv_regularizedPotential (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) (X v : Plane) :
    fderiv ℝ (regularizedPotential ε τ) X v =
      -positivePartSlope (regularizedLogRadius ε τ X / τ) * (‖X‖ ^ 2 + τ)⁻¹ * inner ℝ X v := by
  have hl := ((hasStrictFDerivAt_norm_sq X).hasFDerivAt.add_const τ).log
    (add_pos_of_nonneg_of_pos (sq_nonneg ‖X‖) hτ).ne'
  have ha := (hl.const_mul (1 / 2 : ℝ)).const_sub (Real.log ε)
  have hd := (hasDerivAt_smoothPositivePart hτ (regularizedLogRadius ε τ X)).comp_hasFDerivAt X ha
  have he := congrArg (fun L : Plane →L[ℝ] ℝ => L v) hd.fderiv
  change fderiv ℝ (regularizedPotential ε τ) X v = _ at he
  rw [he]
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private theorem regularizedPotential_bounds {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    {X : Plane} (hX : X ≠ 0) :
    0 ≤ regularizedPotential ε τ X ∧ regularizedPotential ε τ X ≤ truncationPotential ε X := by
  have hn := norm_pos_iff.mpr hX
  refine ⟨(smoothPositivePart_bounds hτ _).1, ?_⟩
  apply (smoothPositivePart_bounds hτ _).2.trans
  rw [truncationPotential, ite_eq_right hX]
  apply max_le_max_right
  have hl := Real.log_le_log (sq_pos_of_pos hn) (show ‖X‖ ^ 2 ≤ ‖X‖ ^ 2 + τ by linarith)
  rw [Real.log_pow] at hl
  rw [Real.log_div hε.ne' hn.ne']
  dsimp [regularizedLogRadius]
  norm_num at hl ⊢
  linarith

private theorem norm_fderiv_regularizedPotential_le {M ε τ : ℝ} (hτ : 0 < τ)
    (hM : ∀ s, ‖positivePartSlope s‖ ≤ M) {X : Plane} (hX : X ≠ 0) (v : Plane) :
    ‖fderiv ℝ (regularizedPotential ε τ) X v‖ ≤ M * ‖v‖ * ‖X‖⁻¹ := by
  have hn := norm_pos_iff.mpr hX
  have hMp : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hden : 0 < ‖X‖ ^ 2 + τ := add_pos_of_nonneg_of_pos (sq_nonneg _) hτ
  have hr : ‖X‖ / (‖X‖ ^ 2 + τ) ≤ ‖X‖⁻¹ := by
    calc
      _ ≤ ‖X‖ / ‖X‖ ^ 2 := div_le_div_of_nonneg_left hn.le (sq_pos_of_pos hn) (by linarith)
      _ = _ := by field_simp
  rw [fderiv_regularizedPotential ε hτ X v, norm_mul, norm_mul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
  calc
    _ ≤ M * (‖X‖ ^ 2 + τ)⁻¹ * (‖X‖ * ‖v‖) := by
      gcongr
      · exact hM _
      · exact norm_inner_le_norm _ _
    _ = (M * ‖v‖) * (‖X‖ / (‖X‖ ^ 2 + τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)


private theorem regularizedLogRadius_zero {ε : ℝ} (hε : 0 < ε) {X : Plane} (hX : X ≠ 0) :
    regularizedLogRadius ε 0 X = Real.log (ε / ‖X‖) := by
  unfold regularizedLogRadius
  rw [add_zero, Real.log_pow, Real.log_div hε.ne' (norm_pos_iff.mpr hX).ne']
  norm_num
  ring

private theorem tendsto_regularizedLogRadius (ε : ℝ) {X : Plane} (hX : X ≠ 0) :
    Tendsto (fun τ : ℝ => regularizedLogRadius ε τ X) (𝓝[>] 0)
      (𝓝 (regularizedLogRadius ε 0 X)) := by
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hden : Tendsto (fun τ : ℝ => ‖X‖ ^ 2 + τ) (𝓝[>] 0) (𝓝 (‖X‖ ^ 2)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hi)
  have hl := ((Real.continuousAt_log (sq_pos_of_pos (norm_pos_iff.mpr hX)).ne').tendsto).comp hden
  simpa only [regularizedLogRadius, add_zero, Function.comp_apply] using
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hl)

private theorem eventually_regularizedLogRadius_gt_width {ε : ℝ} (hε : 0 < ε)
    {X : Plane} (hX : X ≠ 0) (hx : ‖X‖ < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < regularizedLogRadius ε τ X := by
  have hn := norm_pos_iff.mpr hX
  have ha : 0 < regularizedLogRadius ε 0 X := by
    rw [regularizedLogRadius_zero hε hX]
    exact Real.log_pos ((one_lt_div hn).mpr hx)
  have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := ((tendsto_regularizedLogRadius ε hX).sub hi).eventually
    (Ioi_mem_nhds (by simpa only [sub_zero] using ha))
  filter_upwards [ht] with τ hτ
  linarith

private theorem eventually_regularizedLogRadius_neg {ε : ℝ} (hε : 0 < ε)
    {X : Plane} (hx : ε < ‖X‖) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), regularizedLogRadius ε τ X < 0 := by
  have hn : 0 < ‖X‖ := hε.trans hx
  have hX := norm_pos_iff.mp hn
  have ha : regularizedLogRadius ε 0 X < 0 := by
    rw [regularizedLogRadius_zero hε hX]
    exact Real.log_neg (div_pos hε hn) ((div_lt_one hn).mpr hx)
  exact (tendsto_regularizedLogRadius ε hX).eventually (Iio_mem_nhds ha)

private theorem tendsto_regularizedPotential {ε : ℝ} (hε : 0 < ε)
    {X : Plane} (hX : X ≠ 0) (hx : ‖X‖ ≠ ε) :
    Tendsto (fun τ => regularizedPotential ε τ X) (𝓝[>] (0 : ℝ)) (𝓝 (truncationPotential ε X)) := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · have he : (fun τ => regularizedPotential ε τ X) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun τ => regularizedLogRadius ε τ X) := by
      filter_upwards [eventually_regularizedLogRadius_gt_width hε hX hx,
        self_mem_nhdsWithin] with τ hτ hpos
      have hτp : 0 < τ := hpos
      unfold regularizedPotential smoothPositivePart
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hτp).mpr hτ.le), mul_one]
    have ht := tendsto_regularizedLogRadius ε hX
    have hval : regularizedLogRadius ε 0 X = truncationPotential ε X := by
      rw [regularizedLogRadius_zero hε hX, truncationPotential, ite_eq_right hX,
        max_eq_left (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hX)).mpr hx.le))]
    rw [hval] at ht
    exact ht.congr' he.symm
  · rw [truncationPotential_eq_zero_of_le hε hx.le]
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_regularizedLogRadius_neg hε hx, self_mem_nhdsWithin] with τ hτ hpos
    have hτp : 0 < τ := hpos
    unfold regularizedPotential smoothPositivePart
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hτ.le hτp.le), mul_zero]

private theorem tendsto_fderiv_regularizedPotential {ε : ℝ} (hε : 0 < ε)
    {X : Plane} (hX : X ≠ 0) (hx : ‖X‖ ≠ ε) (v : Plane) :
    Tendsto (fun τ => fderiv ℝ (regularizedPotential ε τ) X v) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (truncationGradient ε X) v)) := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · have he : (fun τ => fderiv ℝ (regularizedPotential ε τ) X v) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun τ => -(‖X‖ ^ 2 + τ)⁻¹ * inner ℝ X v) := by
      filter_upwards [eventually_regularizedLogRadius_gt_width hε hX hx,
        self_mem_nhdsWithin] with τ hτ hpos
      have hτp : 0 < τ := hpos
      rw [fderiv_regularizedPotential ε hτp X v,
        positivePartSlope_one ((one_lt_div hτp).mpr hτ)]
      ring
    have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hden : Tendsto (fun τ : ℝ => ‖X‖ ^ 2 + τ) (𝓝[>] 0) (𝓝 (‖X‖ ^ 2)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hi)
    have ht := ((hden.inv₀ (sq_pos_of_pos (norm_pos_iff.mpr hX)).ne').neg).mul_const (inner ℝ X v)
    rw [truncationGradient, ite_eq_left hx, real_inner_smul_left]
    exact ht.congr' he.symm
  · have hg : truncationGradient ε X = 0 := by simp [truncationGradient, not_lt.mpr hx.le]
    rw [hg, inner_zero_left]
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_regularizedLogRadius_neg hε hx, self_mem_nhdsWithin] with τ hτ hpos
    have hτp : 0 < τ := hpos
    rw [fderiv_regularizedPotential ε hτp X v,
      positivePartSlope_zero (div_neg_of_neg_of_pos hτ hτp)]
    ring


private theorem regularizedPotential_IBP {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (ε : ℝ) {τ : ℝ} (hτ : 0 < τ) (v : Plane) :
    (∫ X, regularizedPotential ε τ X * fderiv ℝ φ X v) =
      -(∫ X, fderiv ℝ (regularizedPotential ε τ) X v * φ X) := by
  have hf := contDiff_regularizedPotential ε hτ
  have hdf : Continuous (fun X => fderiv ℝ (regularizedPotential ε τ) X v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ : Continuous (fun X => fderiv ℝ φ X v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hdf.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul hdφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun X _ => hf.differentiable (by simp) X
  · exact fun X _ => hφ.differentiable one_ne_zero X

private theorem ae_truncation_regular_point {ε : ℝ} (_hε : 0 < ε) :
    ∀ᵐ X : Plane ∂volume, X ≠ 0 ∧ ‖X‖ ≠ ε := by
  have h0 : ∀ᵐ X : Plane ∂volume, X ≠ 0 := by simp [ae_iff, measure_singleton]
  have hs : ∀ᵐ X : Plane ∂volume, ‖X‖ ≠ ε := by
    change volume {X : Plane | ¬‖X‖ ≠ ε} = 0
    have hset : {X : Plane | ¬‖X‖ ≠ ε} = Metric.sphere (0 : Plane) ε := by
      ext X
      simp only [mem_ofPred_eq, not_not, Metric.mem_sphere, dist_zero_right]
    rw [hset]
    exact Measure.addHaar_sphere volume (0 : Plane) ε
  exact h0.and hs

private theorem tendsto_regularizedPotential_test {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Plane) :
    Tendsto (fun τ => ∫ X, regularizedPotential ε τ X * fderiv ℝ φ X v)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ X, truncationPotential ε X * fderiv ℝ φ X v)) := by
  obtain ⟨A, hA⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  have hdφ : Continuous (fun X => fderiv ℝ φ X v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply tendsto_integral_filter_of_dominated_convergence (fun X => (A * ‖v‖) * truncationPotential ε X)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτp : 0 < τ := hτ
    exact ((contDiff_regularizedPotential ε hτp).continuous.mul hdφ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτp : 0 < τ := hτ
    filter_upwards [ae_truncation_regular_point hε] with X hX
    have hF := regularizedPotential_bounds hε hτp hX.1
    have hder : ‖fderiv ℝ φ X v‖ ≤ A * ‖v‖ :=
      ((fderiv ℝ φ X).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hA X) (norm_nonneg _))
    rw [norm_mul, Real.norm_of_nonneg hF.1]
    calc
      _ ≤ truncationPotential ε X * (A * ‖v‖) :=
        mul_le_mul hF.2 hder (norm_nonneg _) (truncationPotential_nonneg ε X)
      _ = _ := by ring
  · exact (integrable_truncationPotential hε).const_mul _
  · filter_upwards [ae_truncation_regular_point hε] with X hX
    exact (tendsto_regularizedPotential hε hX.1 hX.2).mul_const _

private theorem tendsto_regularizedGradient_test {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Plane) :
    Tendsto (fun τ => ∫ X, fderiv ℝ (regularizedPotential ε τ) X v * φ X)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ X, inner ℝ (truncationGradient ε X) v * φ X)) := by
  obtain ⟨M, hM, hSlope⟩ := exists_positivePartSlope_bound
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨R, hR, hSupport⟩ := hc.isBounded.exists_pos_norm_lt
  have hMp : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans hM
  have hAp : 0 ≤ A := (norm_nonneg (φ 0)).trans (hA 0)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun X => (M * ‖v‖ * A) * ‖truncationGradient R X‖)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτp : 0 < τ := hτ
    have hd : Continuous (fun X => fderiv ℝ (regularizedPotential ε τ) X v) :=
      ((contDiff_regularizedPotential ε hτp).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hd.mul hφ.continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτp : 0 < τ := hτ
    filter_upwards [ae_truncation_regular_point hε] with X hX
    by_cases hx : X ∈ tsupport φ
    · have hxR : ‖X‖ < R := hSupport X hx
      rw [norm_truncationGradient, ite_eq_left hxR, norm_mul]
      calc
        _ ≤ (M * ‖v‖ * ‖X‖⁻¹) * A :=
          mul_le_mul (norm_fderiv_regularizedPotential_le hτp hSlope hX.1 v)
            (hA X) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
      positivity
  · exact (integrable_truncationGradient R).norm.const_mul _
  · filter_upwards [ae_truncation_regular_point hε] with X hX
    exact (tendsto_fderiv_regularizedPotential hε hX.1 hX.2 v).mul_const _

/-- The prescribed Coulomb truncation field is the weak gradient of the exact
scalar potential: integration by parts holds for every compactly supported C¹
test, despite the logarithmic point singularity and the boundary kink. -/
theorem truncationPotential_weak_gradient {ε : ℝ} (hε : 0 < ε)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : Plane) :
    (∫ X, truncationPotential ε X * fderiv ℝ φ X v) =
      -(∫ X, inner ℝ (truncationGradient ε X) v * φ X) := by
  have hleft := tendsto_regularizedPotential_test hε hφ hc v
  have hright := (tendsto_regularizedGradient_test hε hφ hc v).neg
  have he : (fun τ => -(∫ X, fderiv ℝ (regularizedPotential ε τ) X v * φ X)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun τ => ∫ X, regularizedPotential ε τ X * fderiv ℝ φ X v) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (regularizedPotential_IBP hφ hc ε hτ v).symm
  exact tendsto_nhds_unique hleft (hright.congr' he)


/-- The circle probability measure version of the radial distribution identity. -/
theorem integral_fderiv_truncationGradient_circleMeasure {φ : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) :
    (∫ X, fderiv ℝ φ X (truncationGradient ε X)) =
      2 * Real.pi * (φ 0 - ∫ X, φ X ∂truncationCircleMeasure ε) := by
  rw [integral_truncationCircleMeasure ε φ hφ.continuous.measurable]
  exact integral_fderiv_truncationGradient hφ hε

/-- The translated charge-minus-circle identity at an arbitrary planar centre. -/
theorem integral_fderiv_shifted_truncationGradient {φ : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) (A : Plane) :
    (∫ X, fderiv ℝ φ X (truncationGradient ε (X - A))) =
      2 * Real.pi * (φ A - ∫ Y, φ (Y + A) ∂truncationCircleMeasure ε) := by
  have hψ : ContDiff ℝ 1 (fun Y => φ (Y + A)) := hφ.comp (contDiff_id.add contDiff_const)
  have he := integral_fderiv_truncationGradient_circleMeasure hψ hε
  simp only [fderiv_comp_add_right, zero_add] at he
  rw [← (measurePreserving_add_right (volume : Measure Plane) A).integral_comp
    (Homeomorph.addRight A).measurableEmbedding]
  simpa only [add_sub_cancel_right] using he

/-- Exact L¹ mass of the truncation field, with the planar Lebesgue and circle
normalizations used in the distribution identity. -/
theorem integral_norm_truncationGradient {ε : ℝ} (hε : 0 < ε) :
    (∫ X : Plane, ‖truncationGradient ε X‖) = 2 * Real.pi * ε := by
  rw [integral_plane_polar]
  have he : (∫ p in polarCoord.target, p.1 * ‖truncationGradient ε (planePolar p.1 p.2)‖) =
      ∫ p in polarCoord.target, if p.1 < ε then (1 : ℝ) else 0 := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    change p.1 * ‖truncationGradient ε (planePolar p.1 p.2)‖ = if p.1 < ε then 1 else 0
    rw [norm_truncationGradient, norm_planePolar, abs_of_pos hp.1]
    by_cases hr : p.1 < ε
    · rw [ite_eq_left hr, ite_eq_left hr, mul_inv_cancel₀ hp.1.ne']
    · simp [hr]
  rw [he, polar_integral_cutoff, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

end
end SineBetaDLR
end
