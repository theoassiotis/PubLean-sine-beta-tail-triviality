module

public import SineBetaMom.CJGaussianProductFactors

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SineBetaMom

private theorem betaPrime_center_div_sqrt {δ s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    (cjGaussianBetaPrimeVerticalFactor δ s z - 1)/Real.sqrt (cjGaussianProductWidth s) =
      (1 + δ * cjGaussianProductWidth s) * z.1 + δ * Real.sqrt (cjGaussianProductWidth s) := by
  have h := cjGaussianProductWidth_pos hs
  apply (div_eq_iff (Real.sqrt_pos.mpr h).ne').mpr
  rw [cjGaussianBetaPrimeVerticalFactor]
  calc
    _ = (1 + δ * cjGaussianProductWidth s) * z.1 * Real.sqrt (cjGaussianProductWidth s) +
        δ * cjGaussianProductWidth s := by ring
    _ = _ := by
      linear_combination -δ * Real.sq_sqrt h.le

private theorem integral_affine_sq_le_of_probability {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {X : E → ℝ} (hX : MemLp X 2 μ) (c a : ℝ) :
    (∫ z, (c * X z + a)^2 ∂μ) ≤ 2*c^2*(∫ z, (X z)^2 ∂μ) + 2*a^2 := by
  have hAff : MemLp (fun z => c * X z + a) 2 μ :=
    (hX.const_mul c).add (memLp_const a)
  have hInt : Integrable (fun z => 2*c^2*(X z)^2) μ := hX.integrable_sq.const_mul _
  have hI := integral_mono hAff.integrable_sq (hInt.add (integrable_const (2*a^2)))
    (fun z => show (c * X z + a)^2 ≤ 2*c^2*(X z)^2 + 2*a^2 by nlinarith [sq_nonneg (c*X z-a)])
  have hEq : (∫ z, (2*c^2*(X z)^2 + 2*a^2) ∂μ) =
      2*c^2*(∫ z, (X z)^2 ∂μ) + 2*a^2 := by
    rw [integral_add hInt (integrable_const _), integral_const_mul]
    simp
  exact hI.trans_eq hEq

private theorem tendsto_betaPrimeVerticalLinearError {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s => ∫ z, ((cjGaussianBetaPrimeVerticalFactor δ s z - 1) /
      Real.sqrt (cjGaussianProductWidth s) - z.1)^2 ∂cjGaussianBetaPrimeCoupling δ s) atTop (𝓝 0) := by
  have hR : Tendsto (fun s => 2 * (δ * cjGaussianProductWidth s)^2 *
      (∫ z, z.1 ^ (2:ℕ) ∂cjGaussianBetaPrimeCoupling δ s) +
        2 * (δ * Real.sqrt (cjGaussianProductWidth s))^2) atTop (𝓝 0) := by
    have hc : Tendsto (fun s => Real.sqrt (cjGaussianProductWidth s)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_cjGaussianProductWidth
      rw [Real.sqrt_zero] at h
      exact h
    have h₁ := (((tendsto_cjGaussianProductWidth.const_mul δ).pow 2).const_mul 2).mul
      (tendsto_integral_cjGaussianBetaPrimeCoupling_fst_sq hδ)
    have h₂ := ((hc.const_mul δ).pow 2).const_mul 2
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] using h₁.add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Eventually.of_forall fun _ => integral_nonneg fun z => sq_nonneg _)
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with s hs
  let := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (show 0 < s by linarith)
  simp_rw [betaPrime_center_div_sqrt (show 0 < s by linarith), show ∀ z : ℝ × ℝ,
    (1 + δ * cjGaussianProductWidth s) * z.1 + δ * Real.sqrt (cjGaussianProductWidth s) - z.1 =
      (δ * cjGaussianProductWidth s) * z.1 + δ * Real.sqrt (cjGaussianProductWidth s)
    from fun z => by ring]
  exact integral_affine_sq_le_of_probability (memLp_cjGaussianBetaPrimeCoupling_fst hδ hs) _ _

private theorem tendsto_brownianVerticalLinearError {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun s => ∫ z, ((cjGaussianBrownianVerticalFactor s z - 1) /
      Real.sqrt (cjGaussianProductWidth s) - z.2)^2 ∂cjGaussianBetaPrimeCoupling δ s) atTop (𝓝 0) := by
  have h := tendsto_cjGaussianLogNormal_variance_per_clock.sub_const (1 : ℝ)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  let t := Real.sqrt (cjGaussianProductWidth s)
  have ht := (Real.sqrt_pos.mpr (cjGaussianProductWidth_pos hs)).ne'
  change (Real.exp (cjGaussianProductWidth s)-1) / cjGaussianProductWidth s - 1 =
    ∫ z, ((cjGaussianLogNormal t z.2 - 1)/t - z.2)^2 ∂cjGaussianBetaPrimeCoupling δ s
  rw [integral_cjGaussianBetaPrimeCoupling_snd_fun hδ hs
    (fun x => ((cjGaussianLogNormal t x - 1)/t - x)^2) (by
      have := measurable_cjGaussianLogNormal t
      fun_prop),
    integral_cjGaussianLogNormal_linear_error t ht, Real.sq_sqrt (cjGaussianProductWidth_pos hs).le]

/-- The coordinate square-error of the two unit-mean vertical factors,
divided by the clock width. -/
noncomputable def cjGaussianVerticalFactorError (δ s : ℝ) : ℝ :=
  (∫ z, (cjGaussianBetaPrimeVerticalFactor δ s z - cjGaussianBrownianVerticalFactor s z)^2
      ∂cjGaussianBetaPrimeCoupling δ s) / cjGaussianProductWidth s

theorem cjGaussianVerticalFactorError_nonneg {δ s : ℝ} (hs : 0 < s) :
    0 ≤ cjGaussianVerticalFactorError δ s :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (cjGaussianProductWidth_pos hs).le

theorem tendsto_cjGaussianVerticalFactorError {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (cjGaussianVerticalFactorError δ) atTop (𝓝 0) := by
  have hLim := (((tendsto_betaPrimeVerticalLinearError hδ).add
    (tendsto_integral_cjGaussianBetaPrimeCoupling_sq_sub hδ)).add
    (tendsto_brownianVerticalLinearError hδ)).const_mul (3 : ℝ)
  simp only [add_zero, mul_zero] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact cjGaussianVerticalFactorError_nonneg hs
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with s hs
  have hs₀ : 0 < s := by linarith
  let μ := cjGaussianBetaPrimeCoupling δ s
  let : IsProbabilityMeasure μ := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ hs₀
  let t := Real.sqrt (cjGaussianProductWidth s)
  have ht : t^2 = cjGaussianProductWidth s := Real.sq_sqrt (cjGaussianProductWidth_pos hs₀).le
  let a := cjGaussianBetaPrimeVerticalFactor δ s
  let b := cjGaussianBrownianVerticalFactor s
  let A (z : ℝ × ℝ) := (a z - 1)/t - z.1
  let B (z : ℝ × ℝ) := z.1 - z.2
  let C (z : ℝ × ℝ) := (b z - 1)/t - z.2
  have ha := memLp_cjGaussianBetaPrimeVerticalFactor hδ hs
  have hb := memLp_cjGaussianBrownianVerticalFactor hδ hs₀
  have hP := memLp_cjGaussianBetaPrimeCoupling_fst hδ hs
  have hG := memLp_cjGaussianBetaPrimeCoupling_snd hδ hs₀
  have hA : MemLp A 2 μ := by
    simp only [A, div_eq_mul_inv]
    exact (((ha.sub (memLp_const 1)).mul_const _).sub hP)
  have hB : MemLp B 2 μ := hP.sub hG
  have hC : MemLp C 2 μ := by
    simp only [C, div_eq_mul_inv]
    exact (((hb.sub (memLp_const 1)).mul_const _).sub hG)
  have hDiff : MemLp (fun z => (a z - b z)/t) 2 μ := by
    simp only [div_eq_mul_inv]
    exact (ha.sub hb).mul_const _
  have hSum : Integrable (fun z => A z ^ 2 + B z ^ 2) μ := hA.integrable_sq.add hB.integrable_sq
  have hBound : (∫ z, ((a z - b z)/t)^2 ∂μ) ≤
      (∫ z, 3*(A z ^ 2 + B z ^ 2 + C z ^ 2) ∂μ) :=
    integral_mono hDiff.integrable_sq ((hSum.add hC.integrable_sq).const_mul 3) (fun z => by
      rw [show (a z - b z)/t = A z + B z - C z by dsimp [A,B,C]; ring]
      nlinarith [sq_nonneg (A z - B z), sq_nonneg (A z + C z), sq_nonneg (B z + C z)])
  have hR : (∫ z, 3*(A z ^ 2 + B z ^ 2 + C z ^ 2) ∂μ) =
      3*((∫ z, A z ^ 2 ∂μ) + (∫ z, B z ^ 2 ∂μ) + (∫ z, C z ^ 2 ∂μ)) := by
    rw [integral_const_mul, integral_add hSum hC.integrable_sq, integral_add hA.integrable_sq hB.integrable_sq]
  have hL : (∫ z, ((a z - b z)/t)^2 ∂μ) = cjGaussianVerticalFactorError δ s := by
    simp_rw [div_pow]
    rw [integral_div, ht]
    rfl
  rw [hL, hR] at hBound
  exact hBound

/-- A fixed variance bound per unit clock for all sufficiently large shapes.
The error estimate above uses the same exact scalar coupling. -/
theorem eventually_cjGaussianVerticalFactor_variance_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ s in atTop,
      (∫ z, (cjGaussianBetaPrimeVerticalFactor δ s z - 1)^2 ∂cjGaussianBetaPrimeCoupling δ s) ≤
          18 * cjGaussianProductWidth s ∧
        (∫ z, (cjGaussianBrownianVerticalFactor s z - 1)^2 ∂cjGaussianBetaPrimeCoupling δ s) ≤
          18 * cjGaussianProductWidth s := by
  have hS := tendsto_integral_cjGaussianBetaPrimeCoupling_fst_sq hδ
  have hw := tendsto_cjGaussianProductWidth
  have hw₁ : ∀ᶠ s in atTop, δ * cjGaussianProductWidth s < 1 := by
    have h := hw.const_mul δ
    rw [mul_zero] at h
    exact h.eventually_lt_const zero_lt_one
  have hw₂ : ∀ᶠ s in atTop, δ^2 * cjGaussianProductWidth s < 1 := by
    have h := hw.const_mul (δ^2)
    rw [mul_zero] at h
    exact h.eventually_lt_const zero_lt_one
  filter_upwards [eventually_gt_atTop (4 : ℝ), hS.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    hw₁, hw₂, tendsto_cjGaussianLogNormal_variance_per_clock.eventually_lt_const
    (show (1 : ℝ) < 18 by norm_num)] with s hs hS' hw₁' hw₂' hB
  have hs₀ : 0 < s := by linarith
  have hd := cjGaussianProductWidth_pos hs₀
  let := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ hs₀
  constructor
  · apply (div_le_iff₀ hd).mp
    have hEq : (∫ z, ((cjGaussianBetaPrimeVerticalFactor δ s z - 1) /
        Real.sqrt (cjGaussianProductWidth s))^2 ∂cjGaussianBetaPrimeCoupling δ s) =
          (∫ z, (cjGaussianBetaPrimeVerticalFactor δ s z - 1)^2 ∂cjGaussianBetaPrimeCoupling δ s) /
            cjGaussianProductWidth s := by
      simp_rw [div_pow, Real.sq_sqrt hd.le, integral_div]
    rw [← hEq]
    simp_rw [betaPrime_center_div_sqrt hs₀]
    have h := integral_affine_sq_le_of_probability
      (memLp_cjGaussianBetaPrimeCoupling_fst hδ hs) (1 + δ*cjGaussianProductWidth s)
      (δ * Real.sqrt (cjGaussianProductWidth s))
    rw [mul_pow, Real.sq_sqrt hd.le] at h
    have h₁ : (1 + δ*cjGaussianProductWidth s)^2 ≤ 4 := by
      have hx := mul_nonneg hδ hd.le
      nlinarith [mul_nonneg (show 0 ≤ 1 - δ*cjGaussianProductWidth s by linarith)
        (show 0 ≤ 3 + δ*cjGaussianProductWidth s by linarith)]
    have h₂ : 2*(1 + δ*cjGaussianProductWidth s)^2 *
        (∫ z, z.1 ^ (2:ℕ) ∂cjGaussianBetaPrimeCoupling δ s) ≤ 16 := by
      calc
        _ ≤ (2:ℝ)*4*2 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hS'.le
            (integral_nonneg fun z : ℝ × ℝ => sq_nonneg z.1) (by norm_num)
        _ = _ := by norm_num
    exact h.trans (by linarith)
  · rw [integral_cjGaussianBrownianVerticalFactor_center_sq hδ hs₀]
    exact (div_le_iff₀ hd).mp hB.le

end SineBetaMom

end
