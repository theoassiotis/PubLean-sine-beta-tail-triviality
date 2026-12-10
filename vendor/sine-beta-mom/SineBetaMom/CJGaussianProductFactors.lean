module

public import SineBetaMom.CJGaussianCoupling
public import SineBetaMom.CJGaussianProductLogNormal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The finite and geometric Gaussian means at real tilt `δ`. -/
noncomputable def cjGaussianBetaPrimeVerticalMean (δ s : ℝ) : ℝ :=
  (1 + δ * cjGaussianProductWidth s)⁻¹

noncomputable def cjGaussianBrownianVerticalMean (δ s : ℝ) : ℝ :=
  Real.exp (-δ * cjGaussianProductWidth s)

/-- Unit-mean vertical factors on the scalar beta-prime/Gaussian coupling. -/
noncomputable def cjGaussianBetaPrimeVerticalFactor (δ s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 + δ * cjGaussianProductWidth s) * (1 + Real.sqrt (cjGaussianProductWidth s) * z.1)

noncomputable def cjGaussianBrownianVerticalFactor (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  cjGaussianLogNormal (Real.sqrt (cjGaussianProductWidth s)) z.2

theorem measurable_cjGaussianBetaPrimeVerticalFactor (δ s : ℝ) :
    Measurable (cjGaussianBetaPrimeVerticalFactor δ s) := by
  unfold cjGaussianBetaPrimeVerticalFactor
  fun_prop

theorem measurable_cjGaussianBrownianVerticalFactor (s : ℝ) :
    Measurable (cjGaussianBrownianVerticalFactor s) :=
  (measurable_cjGaussianLogNormal _).comp measurable_snd

theorem measurePreserving_cjGaussianBetaPrimeCoupling_fst {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) (cjGaussianBetaPrimeCoupling δ s)
      (cjGaussianBetaPrimeLaw s δ) :=
  ⟨measurable_fst, (cjGaussianBetaPrimeCoupling_marginals hδ hs).1⟩

theorem measurePreserving_cjGaussianBetaPrimeCoupling_snd {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) :
    MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) (cjGaussianBetaPrimeCoupling δ s)
      (gaussianReal 0 1) :=
  ⟨measurable_snd, (cjGaussianBetaPrimeCoupling_marginals hδ hs).2⟩

private theorem integral_cjGaussianBetaPrimeCoupling_fst_fun {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f z.1 ∂cjGaussianBetaPrimeCoupling δ s) = ∫ x, f x ∂cjGaussianBetaPrimeLaw s δ := by
  rw [← (cjGaussianBetaPrimeCoupling_marginals hδ hs).1,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem integral_cjGaussianBetaPrimeCoupling_snd_fun {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 0 < s) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f z.2 ∂cjGaussianBetaPrimeCoupling δ s) = ∫ x, f x ∂gaussianReal 0 1 := by
  rw [← (cjGaussianBetaPrimeCoupling_marginals hδ hs).2,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

theorem memLp_cjGaussianBetaPrimeCoupling_fst {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 4 < s) :
    MemLp Prod.fst 2 (cjGaussianBetaPrimeCoupling δ s) := by
  apply (measurePreserving_cjGaussianBetaPrimeCoupling_fst hδ (by linarith)).hasLaw.memLp
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_cjGaussianBetaPrime_pow hs hδ (by norm_num))

theorem memLp_cjGaussianBetaPrimeCoupling_snd {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    MemLp Prod.snd 2 (cjGaussianBetaPrimeCoupling δ s) :=
  (measurePreserving_cjGaussianBetaPrimeCoupling_snd hδ hs).hasLaw.memLp (memLp_id_gaussianReal 2)

theorem memLp_cjGaussianBetaPrimeVerticalFactor {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 4 < s) :
    MemLp (cjGaussianBetaPrimeVerticalFactor δ s) 2 (cjGaussianBetaPrimeCoupling δ s) := by
  let := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (show 0 < s by linarith)
  exact ((memLp_const (1 : ℝ)).add
    ((memLp_cjGaussianBetaPrimeCoupling_fst hδ hs).const_mul (Real.sqrt (cjGaussianProductWidth s)))).const_mul _

theorem memLp_cjGaussianBrownianVerticalFactor {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    MemLp (cjGaussianBrownianVerticalFactor s) 2 (cjGaussianBetaPrimeCoupling δ s) :=
  (measurePreserving_cjGaussianBetaPrimeCoupling_snd hδ hs).hasLaw.memLp_comp
    (memLp_cjGaussianLogNormal _)

theorem integral_cjGaussianBetaPrimeVerticalFactor {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 4 < s) :
    (∫ z, cjGaussianBetaPrimeVerticalFactor δ s z ∂cjGaussianBetaPrimeCoupling δ s) = 1 := by
  have hs₀ : 0 < s := by linarith
  let := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ hs₀
  have hf := (memLp_cjGaussianBetaPrimeCoupling_fst hδ hs).integrable (by norm_num)
  simp only [cjGaussianBetaPrimeVerticalFactor, integral_const_mul]
  rw [integral_add (integrable_const 1) (hf.const_mul _), integral_const_mul,
    integral_cjGaussianBetaPrimeCoupling_fst_fun hδ hs₀ (fun x => x) measurable_id,
    integral_cjGaussianBetaPrime_id hs hδ]
  have hS : Real.sqrt (cjGaussianProductWidth s) * Real.sqrt (s/2) = 1 := by
    rw [← Real.sqrt_mul (cjGaussianProductWidth_pos hs₀).le,
      show cjGaussianProductWidth s * (s/2) = 1 by
        unfold cjGaussianProductWidth; field_simp, Real.sqrt_one]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, ← mul_assoc, hS]
  unfold cjGaussianProductWidth
  field_simp [show s + 2*δ ≠ 0 by linarith]
  ring

theorem integral_cjGaussianBrownianVerticalFactor {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫ z, cjGaussianBrownianVerticalFactor s z ∂cjGaussianBetaPrimeCoupling δ s) = 1 := by
  change (∫ z, cjGaussianLogNormal (Real.sqrt (cjGaussianProductWidth s)) z.2
    ∂cjGaussianBetaPrimeCoupling δ s) = 1
  rw [integral_cjGaussianBetaPrimeCoupling_snd_fun hδ hs _ (measurable_cjGaussianLogNormal _),
    integral_cjGaussianLogNormal]

theorem integral_cjGaussianBrownianVerticalFactor_center_sq {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∫ z, (cjGaussianBrownianVerticalFactor s z - 1)^2 ∂cjGaussianBetaPrimeCoupling δ s) =
      Real.exp (cjGaussianProductWidth s) - 1 := by
  let t := Real.sqrt (cjGaussianProductWidth s)
  change (∫ z, (cjGaussianLogNormal t z.2 - 1)^2 ∂cjGaussianBetaPrimeCoupling δ s) = _
  rw [integral_cjGaussianBetaPrimeCoupling_snd_fun hδ hs (fun x => (cjGaussianLogNormal t x - 1)^2)
      (((measurable_cjGaussianLogNormal t).sub_const 1).pow_const 2),
    integral_cjGaussianLogNormal_center_sq, Real.sq_sqrt (cjGaussianProductWidth_pos hs).le]

theorem cjGaussianBetaPrimeVerticalMean_mul_factor {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s)
    (z : ℝ × ℝ) :
    cjGaussianBetaPrimeVerticalMean δ s * cjGaussianBetaPrimeVerticalFactor δ s z =
      1 + Real.sqrt (cjGaussianProductWidth s) * z.1 := by
  simp only [cjGaussianBetaPrimeVerticalMean, cjGaussianBetaPrimeVerticalFactor, ← mul_assoc]
  rw [inv_mul_cancel₀ (by have := cjGaussianProductWidth_pos hs; positivity), one_mul]

theorem cjGaussianBrownianVerticalMean_mul_factor (δ : ℝ) {s : ℝ} (hs : 0 < s)
    (z : ℝ × ℝ) :
    cjGaussianBrownianVerticalMean δ s * cjGaussianBrownianVerticalFactor s z =
      Real.exp (Real.sqrt (cjGaussianProductWidth s) * z.2 - (δ+1/2) * cjGaussianProductWidth s) := by
  rw [cjGaussianBrownianVerticalMean, cjGaussianBrownianVerticalFactor, cjGaussianLogNormal,
    ← Real.exp_add, Real.sq_sqrt (cjGaussianProductWidth_pos hs).le]
  congr 1
  ring

theorem cjGaussianBetaPrimeVerticalMean_mem_Icc {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    cjGaussianBetaPrimeVerticalMean δ s ∈ Icc (0 : ℝ) 1 := by
  have hx := mul_nonneg hδ (cjGaussianProductWidth_pos hs).le
  exact ⟨by unfold cjGaussianBetaPrimeVerticalMean; positivity,
    inv_le_one_of_one_le₀ (by linarith)⟩

theorem cjGaussianBrownianVerticalMean_mem_Icc {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    cjGaussianBrownianVerticalMean δ s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hδ) (cjGaussianProductWidth_pos hs).le)⟩

/-- The two raw means differ by a second-order clock term. -/
theorem abs_cjGaussianVerticalMean_sub_le {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 < s) :
    |cjGaussianBetaPrimeVerticalMean δ s - cjGaussianBrownianVerticalMean δ s| ≤
      δ^2 * cjGaussianProductWidth s ^ 2 := by
  let x := δ * cjGaussianProductWidth s
  have hx : 0 ≤ x := mul_nonneg hδ (cjGaussianProductWidth_pos hs).le
  have hExp := Real.add_one_le_exp x
  have hExpNeg := Real.add_one_le_exp (-x)
  have hOrder : Real.exp (-x) ≤ (1+x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith)
  rw [cjGaussianBetaPrimeVerticalMean, cjGaussianBrownianVerticalMean, neg_mul]
  change |(1+x)⁻¹ - Real.exp (-x)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hOrder), ← mul_pow]
  change (1+x)⁻¹ - Real.exp (-x) ≤ x^2
  calc
    _ ≤ (1+x)⁻¹ - (1-x) := by linarith
    _ = x^2 / (1+x) := by field_simp; ring
    _ ≤ x^2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hx (sq_nonneg x)]

theorem tendsto_integral_cjGaussianBetaPrimeCoupling_fst_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s => ∫ z, z.1 ^ (2:ℕ) ∂cjGaussianBetaPrimeCoupling δ s) atTop (𝓝 1) := by
  apply (tendsto_integral_cjGaussianBetaPrime_sq hδ).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (integral_cjGaussianBetaPrimeCoupling_fst_fun hδ hs (fun x => x^2) (by fun_prop)).symm

theorem tendsto_integral_cjGaussianBetaPrimeCoupling_sq_sub {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s => ∫ z, (z.1-z.2) ^ (2:ℕ) ∂cjGaussianBetaPrimeCoupling δ s) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_cjGaussianBetaPrimeCoupling_sq_sub hδ)
  simp only [ENNReal.toReal_zero] at h
  apply h.congr
  intro s
  have hInt := integral_toReal
    (μ := cjGaussianBetaPrimeCoupling δ s)
    (f := fun z : ℝ × ℝ => ENNReal.ofReal ((z.1-z.2) ^ (2:ℕ)))
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _)] using hInt.symm

end SineBetaMom

end
