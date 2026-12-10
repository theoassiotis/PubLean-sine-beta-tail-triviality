module

public import SineBetaMom.SzegoTransfer
public import SineBetaMom.VerblunskyMoments
public import SineBetaMom.CircleTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The joint power of the factors added in one Szegő step. -/
noncomputable def szegoCoefficientPower {p : ℕ} (r : Fin p → ℝ) (u : Fin p → ℂ) (z : ℂ) : ℝ :=
  ∏ i, ‖1 - z * u i‖ ^ r i

noncomputable def phaseAmplitude {p : ℕ} (r : Fin p → ℝ) (u : Fin p → ℂ) : ℂ :=
  ∑ i, (r i : ℂ) * u i

private noncomputable def coefficientAnalyticProduct {p : ℕ} (r : Fin p → ℝ)
    (u : Fin p → ℂ) (z : ℂ) : ℂ :=
  ∏ i, (1 - z * u i) ^ (((r i / 2) : ℝ) : ℂ)

private theorem coefficientPower_eq_norm_sq {p : ℕ} (r : Fin p → ℝ) (u : Fin p → ℂ) (z : ℂ) :
    szegoCoefficientPower r u z = ‖coefficientAnalyticProduct r u z‖^2 := by
  simp only [szegoCoefficientPower, coefficientAnalyticProduct, norm_prod, Complex.norm_cpow_real,
    ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  norm_num

private theorem norm_one_sub_mul_le_two {u z : ℂ} (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖1 - z*u‖ ≤ 2 := by
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖z*u‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_one, norm_mul]
      have h := mul_le_mul hz hu (norm_nonneg _) zero_le_one
      linarith

theorem szegoCoefficientPower_le {p : ℕ} {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i)
    {u : Fin p → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    szegoCoefficientPower r u z ≤ ∏ i, (2 : ℝ) ^ r i := by
  exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_mul_le_two (hu i) hz) (hr i))

private theorem analyticOnNhd_coefficientProduct {p : ℕ} (r : Fin p → ℝ) {u : Fin p → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    AnalyticOnNhd ℂ (coefficientAnalyticProduct r u) (Metric.ball 0 1) := by
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa using hz
  have ha (i : Fin p) : AnalyticAt ℂ (fun w : ℂ => (1 - w*u i) ^ (((r i/2) : ℝ) : ℂ)) z := by
    apply ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const))).cpow analyticAt_const
    have hzu : ‖-(z * u i)‖ < 1 := by
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hu i)).trans_lt hnorm
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one hzu
  have hs (s : Finset (Fin p)) :
      AnalyticAt ℂ (fun w : ℂ => ∏ i ∈ s, (1 - w * u i) ^ (((r i/2) : ℝ) : ℂ)) z := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | insert i s hi h =>
      have he : (fun w : ℂ => ∏ k ∈ insert i s, (1 - w*u k) ^ (((r k/2) : ℝ) : ℂ)) =
          (fun w : ℂ => (1 - w*u i) ^ (((r i/2) : ℝ) : ℂ)) *
          (fun w : ℂ => ∏ k ∈ s, (1 - w*u k) ^ (((r k/2) : ℝ) : ℂ)) := by
        funext w
        simp only [Finset.prod_insert hi, Pi.mul_apply]
      rw [he]
      exact (ha i).mul h
  exact hs Finset.univ

private theorem coefficientProduct_deriv_zero {p : ℕ} (r : Fin p → ℝ) (u : Fin p → ℂ) :
    deriv (coefficientAnalyticProduct r u) 0 = - phaseAmplitude r u / 2 := by
  have hd (i : Fin p) : HasDerivAt
      (fun w : ℂ => (1 - w * u i) ^ (((r i / 2) : ℝ) : ℂ))
      (-((r i / 2 : ℝ) : ℂ) * u i) 0 := by
    have h : HasDerivAt (fun w : ℂ => 1 - w * u i) (-(u i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (u i)).const_sub 1
    have h1 : (1 - (0 : ℂ) * u i) ∈ Complex.slitPlane := by simp
    simpa [mul_neg, neg_mul] using h.cpow_const (c := ((r i / 2 : ℝ) : ℂ)) h1
  have he := (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin p)))
    (fun i _ => hd i)).deriv
  simp only [zero_mul, sub_zero, Complex.one_cpow, Finset.prod_const_one, one_smul] at he
  change deriv (coefficientAnalyticProduct r u) 0 = _
  unfold coefficientAnalyticProduct
  rw [he, phaseAmplitude, neg_div, Finset.sum_div]
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private theorem integral_uniformAngle_eq_circleAverage (f : ℂ → ℝ) (ρ : ℝ) :
    (∫ θ, f ((ρ : ℂ) * unitPoint θ) ∂uniformAngle) = Real.circleAverage f 0 ρ := by
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 ρ θ)) (-Real.pi)]
  rw [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [uniformAngle, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal h.le,
    angleVolume, angleInterval, restrict_Ico_eq_restrict_Ioc]
  simp only [circleMap, zero_add, unitPoint, mul_comm Complex.I]

private theorem coefficient_circleAverage_le {p : ℕ} {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i)
    {u : Fin p → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (szegoCoefficientPower r u) 0 ρ ≤
      1 + ρ^2 * ‖phaseAmplitude r u‖^2 / 4 +
        (4 * ∏ i, (2 : ℝ) ^ (r i / 2))^2 * ρ^4 := by
  let M := ∏ i, (2 : ℝ) ^ (r i / 2)
  have hB (z : ℂ) (hz : z ∈ Metric.ball 0 1) : ‖coefficientAnalyticProduct r u z‖ ≤ M := by
    have hnorm : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa using hz).le
    simp only [coefficientAnalyticProduct, norm_prod, Complex.norm_cpow_real]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_one_sub_mul_le_two (hu i) hnorm)
        (div_nonneg (hr i) two_pos.le))
  have h := circleAverage_norm_sq_le_quartic (analyticOnNhd_coefficientProduct r hu) hB hρ hρ1
  have h0 : coefficientAnalyticProduct r u 0 = 1 := by simp [coefficientAnalyticProduct]
  rw [h0, norm_one, one_pow, coefficientProduct_deriv_zero, norm_div, norm_neg] at h
  have he : (fun z => ‖coefficientAnalyticProduct r u z‖ ^ 2) = szegoCoefficientPower r u :=
    funext fun z => (coefficientPower_eq_norm_sq r u z).symm
  rw [he] at h
  convert h using 1
  norm_num [Complex.norm_of_nonneg, Complex.norm_ofNat]
  ring

/-- The sharp second-order term of the one-step joint moment in §3.2.
Angular orthogonality is taken before the radial beta integral. -/
theorem verblunsky_coefficientPower_le {p : ℕ} (β : ℝ) (hβ : 0 < β)
    (r : Fin p → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (u : Fin p → ℂ), (∀ i, ‖u i‖ ≤ 1) →
      (∫ z, szegoCoefficientPower r u z ∂verblunskyLaw β j) ≤
        1 + ‖phaseAmplitude r u‖^2 / (2 * β * ((j : ℝ) + 1)) + K / ((j : ℝ)+1)^2 := by
  let T := (4 * ∏ i, (2 : ℝ) ^ (r i / 2))^2
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨8 * T / β^2, by positivity, fun j u hu => ?_⟩
  let a := β * ((j : ℝ)+1) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let μ := betaMeasure 1 a
  let := isProbabilityMeasureBeta (α := 1) zero_lt_one ha
  let rad (q : ℝ × ℝ) := (Real.sqrt q.1 : ℂ) * unitPoint q.2
  let f := szegoCoefficientPower r u
  have hf : Continuous f := by
    apply continuous_finsetProd
    intro i _
    exact (continuous_const.sub (continuous_id.mul continuous_const)).norm.rpow_const
      (fun _ => Or.inr (hr i))
  have hrad : Measurable rad := (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp continuous_fst)).measurable.mul
      (continuous_unitPoint.measurable.comp measurable_snd)
  have hSupp : ∀ᵐ q ∂μ.prod uniformAngle, 0 < q.1 ∧ q.1 < 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo)).2
      ((ae_betaMeasure_mem_Ioo 1 a).mono (fun _ h => ae_of_all _ fun _ => h))
  have hfi : Integrable (f ∘ rad) (μ.prod uniformAngle) := by
    refine Integrable.of_bound (hf.measurable.comp hrad).aestronglyMeasurable (∏ i, (2 : ℝ)^r i) ?_
    filter_upwards [hSupp] with q hq
    have hqr : ‖rad q‖ ≤ 1 := by
      dsimp [rad]
      rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq.2.le
    change ‖f (rad q)‖ ≤ _
    have hfn : 0 ≤ f (rad q) := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg hfn]
    exact szegoCoefficientPower_le hr hu hqr
  have hi : Integrable (fun x : ℝ => x) μ := by
    refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [ae_betaMeasure_mem_Ioo 1 a] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1.le] using hx.2.le
  have hi2 : Integrable (fun x : ℝ => x^2) μ := by
    refine Integrable.of_bound (continuous_id.pow 2).measurable.aestronglyMeasurable 1 ?_
    filter_upwards [ae_betaMeasure_mem_Ioo 1 a] with x hx
    change ‖x^2‖ ≤ _
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)] using pow_le_pow_left₀ hx.1.le hx.2.le 2
  let A := ‖phaseAmplitude r u‖^2 / 4
  have hM2 : (∫ x : ℝ, x ∂μ) = (1+a)⁻¹ := by
    rw [← (verblunskyLaw_hasLaw_norm_sq β j).integral_eq]
    exact integral_verblunsky_norm_sq β hβ j
  have hM4 : (∫ x : ℝ, x^2 ∂μ) = 2 / ((1+a)*(2+a)) := by
    have hm : Measurable (fun x : ℝ => x^2) := (continuous_id.pow 2).measurable
    rw [← (verblunskyLaw_hasLaw_norm_sq β j).integral_comp hm.aestronglyMeasurable]
    simpa only [Function.comp_def, ← pow_mul] using integral_verblunsky_norm_four β hβ j
  have hInt : (∫ z, f z ∂verblunskyLaw β j) ≤ 1 + A * (1+a)⁻¹ + T * (2 / ((1+a)*(2+a))) := by
    change (∫ z, f z ∂(μ.prod uniformAngle).map rad) ≤ _
    rw [integral_map hrad.aemeasurable hf.aestronglyMeasurable]
    change (∫ q, (f ∘ rad) q ∂μ.prod uniformAngle) ≤ _
    rw [integral_prod _ hfi]
    calc
      _ ≤ ∫ x, (1 + A*x + T*x^2) ∂μ := by
        apply integral_mono_ae hfi.integral_prod_left ((integrable_const _).add (hi.const_mul A) |>.add (hi2.const_mul T))
        filter_upwards [ae_betaMeasure_mem_Ioo 1 a] with x hx
        change (∫ θ, f ((Real.sqrt x : ℂ)*unitPoint θ) ∂uniformAngle) ≤ _
        rw [integral_uniformAngle_eq_circleAverage]
        have hR : Real.sqrt x < 1 := by
          simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx.1.le hx.2
        have h := coefficient_circleAverage_le hr hu (Real.sqrt_nonneg _) hR
        rw [show Real.sqrt x ^ 4 = x^2 by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hx.1.le],
          Real.sq_sqrt hx.1.le] at h
        convert h using 1
        dsimp [T, A]
        ring
      _ = _ := by
        let f₁ (_ : ℝ) := (1 : ℝ)
        let f₂ (x : ℝ) := A*x
        let f₃ (x : ℝ) := T*x^2
        have h₁ : Integrable f₁ μ := integrable_const _
        have h₂ : Integrable f₂ μ := hi.const_mul A
        have h₃ : Integrable f₃ μ := hi2.const_mul T
        calc
          _ = (∫ x, (f₁+f₂) x ∂μ) + (∫ x, f₃ x ∂μ) := integral_add (h₁.add h₂) h₃
          _ = ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + (∫ x, f₃ x ∂μ) := by
            exact congrArg (fun b => b + ∫ x, f₃ x ∂μ) (integral_add h₁ h₂)
          _ = _ := by
            dsimp [f₁, f₂, f₃]
            rw [integral_const_mul, integral_const_mul, hM2, hM4]
            simp
  have hsmall : (1+a)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith)
  have hlarge : 2 / ((1+a)*(2+a)) ≤ 2 / a^2 := by
    apply div_le_div_of_nonneg_left zero_le_two (by positivity)
    rw [pow_two]
    gcongr <;> linarith
  calc
    _ ≤ 1 + A * a⁻¹ + T * (2 / a^2) := hInt.trans (by gcongr)
    _ = _ := by
      dsimp [A, a]
      field_simp
      ring

end SineBetaMom

end
