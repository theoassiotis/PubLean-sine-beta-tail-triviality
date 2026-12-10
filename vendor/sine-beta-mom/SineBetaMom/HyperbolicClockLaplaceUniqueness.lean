module

public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

private theorem iio_zero_subset_interior_integrableExpSet {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    Iio (0 : ℝ) ⊆ interior (integrableExpSet id μ) := by
  intro a ha
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (isOpen_Iio.mem_nhds ha) ?_
  intro r hr
  change Integrable (fun x : ℝ => Real.exp (r*x)) μ
  apply Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_id.const_mul r)).aestronglyMeasurable 1
  filter_upwards [hμ] with x hx
  change ‖Real.exp (r*x)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hr) hx)

private theorem eqOn_complexMGF_of_nonneg_laplace_eq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ r : ℝ, 0 ≤ r → (∫ x, Real.exp (-r*x) ∂μ) = ∫ x, Real.exp (-r*x) ∂ν) :
    EqOn (complexMGF id μ) (complexMGF id ν) {z : ℂ | z.re < 0} := by
  have hμA : AnalyticOnNhd ℂ (complexMGF id μ) {z : ℂ | z.re < 0} :=
    analyticOnNhd_complexMGF.mono
      (fun _ hz => iio_zero_subset_interior_integrableExpSet hμ hz)
  have hνA : AnalyticOnNhd ℂ (complexMGF id ν) {z : ℂ | z.re < 0} :=
    analyticOnNhd_complexMGF.mono
      (fun _ hz => iio_zero_subset_interior_integrableExpSet hν hz)
  have hD : IsPreconnected {z : ℂ | z.re < 0} :=
    ((convex_Iio (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hμA hνA hD
    (z₀ := ((-1 : ℝ) : ℂ)) (by norm_num)
  rw [frequently_iff_seq_forall]
  let r (n : ℕ) : ℝ := -1 - 1/(n+1:ℝ)
  have hr (n : ℕ) : r n < -1 := sub_lt_self _ (by positivity)
  have hR : Tendsto r atTop (𝓝 (-1 : ℝ)) := by
    have hLim : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun n : ℕ => -1 - 1/(n+1:ℝ)) atTop (𝓝 (-1 : ℝ))
    simpa only [sub_zero] using tendsto_const_nhds.sub hLim
  refine ⟨fun n => (r n : ℂ),?_,fun n => ?_⟩
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.comp hR, Eventually.of_forall fun n => ?_⟩
    exact fun hEq => (hr n).ne (Complex.ofReal_injective hEq)
  · have h0 : 0 ≤ -r n := by linarith [hr n]
    simp only [complexMGF_ofReal, mgf, id_eq]
    exact congrArg Complex.ofReal (by simpa only [neg_neg] using h (-r n) h0)

private theorem tendsto_complexMGF_from_left {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) :
    Tendsto (fun n : ℕ => complexMGF id μ ((t : ℂ) * Complex.I - ((1/(n+1:ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (complexMGF id μ ((t : ℂ) * Complex.I))) := by
  let z (n : ℕ) := (t : ℂ) * Complex.I - ((1/(n+1:ℝ) : ℝ) : ℂ)
  have hz (n : ℕ) : (z n).re < 0 := by
    simp only [z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, neg_lt_zero]
    positivity
  have hSmall : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hLim : Tendsto z atTop (𝓝 ((t : ℂ) * Complex.I)) := by
    have hConst : Tendsto (fun _ : ℕ => (t : ℂ) * Complex.I) atTop (𝓝 ((t : ℂ) * Complex.I)) :=
      tendsto_const_nhds
    have h := hConst.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hSmall)
    simpa only [z, Function.comp_def, Complex.ofReal_zero, sub_zero] using h
  change Tendsto (fun n => complexMGF id μ (z n)) atTop (𝓝 _)
  unfold complexMGF
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards [hμ] with x hx
    simpa only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, id_eq] using
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (hz n).le hx)
  · exact Eventually.of_forall fun x =>
      Complex.continuous_exp.continuousAt.tendsto.comp (hLim.mul_const (x : ℂ))

/-- The Laplace transform separates finite measures supported on the nonnegative
half-line. Values for nonnegative rates suffice. -/
theorem measure_eq_of_nonneg_laplace_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ r : ℝ, 0 ≤ r → (∫ x, Real.exp (-r*x) ∂μ) = ∫ x, Real.exp (-r*x) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFun
  ext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  have hμL := tendsto_complexMGF_from_left hμ t
  have hνL := tendsto_complexMGF_from_left hν t
  apply tendsto_nhds_unique hμL
  refine hνL.congr fun n => (eqOn_complexMGF_of_nonneg_laplace_eq hμ hν h ?_).symm
  simp only [mem_ofPred_eq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, neg_lt_zero]
  positivity

end SineBetaMom

end
