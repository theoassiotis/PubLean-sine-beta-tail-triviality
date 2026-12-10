module

public import SineBetaDLR.ExteriorCompensated
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Set
open scoped Classical BigOperators

namespace SineBetaDLR
noncomputable section

/-- Lebesgue compensation on the full symmetric cutoff. -/
def cutoffBackground (R x : ℝ) : ℝ :=
  ∫ z in Icc (-R) R, logKernel (x - z)

/-- Every logarithmic interaction row is integrable across a finite interval,
including an interval containing its singular point. -/
theorem intervalIntegrable_logKernel_sub (x a b : ℝ) :
    IntervalIntegrable (fun y => logKernel (x-y)) volume a b := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := x-a) (b := x-b)).comp_sub_left x
  convert h.neg using 1
  · ext y
    simp [logKernel, Real.log_abs]
  · ring
  · ring

/-- Closed-interval Lebesgue integrability of a logarithmic interaction row. -/
theorem integrableOn_logKernel_sub_Icc (x a b : ℝ) :
    IntegrableOn (fun y => logKernel (x-y)) (Icc a b) := by
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (intervalIntegrable_logKernel_sub x a b)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    exact integrableOn_empty

/-- Decomposition of the full Lebesgue compensation into its two exterior
pieces and the interior interval potential. -/
theorem cutoffBackground_eq_exterior_add_intervalPotential {L R : ℝ}
    (hL : 0 < L) (hLR : L ≤ R) (x : ℝ) :
    cutoffBackground R x =
      (∫ y in Icc (-R) 0, logKernel (x-y)) +
      (∫ y in Icc L R, logKernel (x-y)) + intervalPotential L x := by
  have hR : 0 ≤ R := hL.le.trans hLR
  rw [cutoffBackground, intervalPotential, box, ite_eq_left hL]
  simp_rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ 0),
    ← intervalIntegral.integral_of_le hLR,
    ← intervalIntegral.integral_of_le hL.le]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_logKernel_sub x (-R) 0)
    (intervalIntegrable_logKernel_sub x 0 L)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_logKernel_sub x (-R) L)
    (intervalIntegrable_logKernel_sub x L R)
  linarith

/-- The full cutoff potential, including values outside the cutoff. -/
theorem cutoffBackground_eq {R : ℝ} (hR : 0 < R) (x : ℝ) :
    cutoffBackground R x =
      2 * R - (R + x) * Real.log (R + x) - (R - x) * Real.log (R - x) := by
  rw [cutoffBackground, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  simp_rw [logKernel, Real.log_abs]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left Real.log x, integral_log]
  rw [show x - R = -(R-x) by ring, Real.log_neg_eq_log,
    show x - -R = R+x by ring]
  ring

/-- Continuity survives the logarithmic singularity after Lebesgue integration. -/
theorem continuous_cutoffBackground {R : ℝ} (hR : 0 < R) :
    Continuous (cutoffBackground R) := by
  rw [show cutoffBackground R = (fun x =>
      2 * R - (R+x) * Real.log (R+x) - (R-x) * Real.log (R-x)) from
    funext (cutoffBackground_eq hR)]
  exact (continuous_const.sub (Real.continuous_mul_log.comp
    (continuous_const.add continuous_id))).sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

private theorem hasDerivAt_cutoffBackground {R x : ℝ} (hR : 0 < R)
    (hx₁ : 0 < R+x) (hx₂ : 0 < R-x) :
    HasDerivAt (cutoffBackground R)
      (Real.log (R-x) - Real.log (R+x)) x := by
  have h₁ := (Real.hasDerivAt_mul_log hx₁.ne').comp x
    ((hasDerivAt_id x).const_add R)
  have h₂ := (Real.hasDerivAt_mul_log hx₂.ne').comp x
    ((hasDerivAt_id x).const_sub R)
  convert ((hasDerivAt_const x (2*R)).sub h₁).sub h₂ using 1
  · ext y
    exact cutoffBackground_eq hR y
  · simp only [mul_one, mul_neg]
    ring

private theorem cutoffBackground_derivative_bound {L R x : ℝ}
    (hL : 0 < L) (hR : 2*L ≤ R) (hx : x ∈ Icc 0 L) :
    |Real.log (R-x) - Real.log (R+x)| ≤ 4*L/R := by
  have hR₀ : 0 < R := by linarith
  have hm : 0 < R-x := by linarith [hx.1, hx.2]
  have hp : 0 < R+x := by linarith [hx.1]
  have hlog : Real.log (R-x) ≤ Real.log (R+x) :=
    Real.log_le_log hm (by linarith [hx.1])
  rw [abs_of_nonpos (sub_nonpos.mpr hlog), neg_sub]
  have h := Real.log_le_sub_one_of_pos (div_pos hp hm)
  rw [Real.log_div hp.ne' hm.ne'] at h
  have hratio : (R+x)/(R-x)-1 ≤ 4*L/R := by
    rw [show (R+x)/(R-x)-1 = (2*x)/(R-x) by field_simp; ring]
    apply (div_le_div_iff₀ hm hR₀).2
    nlinarith [mul_nonneg (by linarith [hx.2] : 0 ≤ L-x) (by linarith : 0 ≤ 4*L+2*R),
      mul_nonneg hL.le (by linarith : 0 ≤ R-2*L)]
  exact h.trans hratio

/-- The cutoff background becomes constant uniformly on the interior interval. -/
theorem cutoffBackground_centered_bound {L R x : ℝ}
    (hL : 0 < L) (hR : 2*L ≤ R) (hx : x ∈ Icc 0 L) :
    |cutoffBackground R x - cutoffBackground R 0| ≤ (4*L/R)*L := by
  have hR₀ : 0 < R := by linarith
  have hD : ∀ u ∈ Icc (0 : ℝ) L,
      HasDerivWithinAt (cutoffBackground R)
        (Real.log (R-u) - Real.log (R+u)) (Icc 0 L) u := by
    intro u hu
    exact (hasDerivAt_cutoffBackground hR₀ (by linarith [hu.1])
      (by linarith [hu.1, hu.2])).hasDerivWithinAt
  have hB : ∀ u ∈ Ico (0 : ℝ) L,
      ‖Real.log (R-u) - Real.log (R+u)‖ ≤ 4*L/R := by
    intro u hu
    simpa only [Real.norm_eq_abs] using
      cutoffBackground_derivative_bound hL hR (Ico_subset_Icc_self hu)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hD hB x hx
  simp only [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))

/-- Interior counting integral of the centered full-cutoff background. -/
def centeredCutoffBackgroundIntegral (L R : ℝ) (η : Configuration) : ℝ :=
  ∫ x in box L, (cutoffBackground R x - cutoffBackground R 0) ∂η.measure

/-- Measurability needed to average the finite-cutoff compensation. -/
theorem measurable_centeredCutoffBackgroundIntegral {L R : ℝ}
    (hL : 0 < L) (hR : 0 < R) :
    Measurable (centeredCutoffBackgroundIntegral L R) :=
  measurable_integral_restrict (intervalWindow L hL).measurable
    ((continuous_cutoffBackground hR).sub continuous_const).measurable

/-- A deterministic count bound for one interior configuration. -/
theorem centeredCutoffBackgroundIntegral_abs_le {L R : ℝ} {N : ℕ}
    (hL : 0 < L) (hR : 2*L ≤ R) {η : Configuration}
    (hη : η ∈ Configuration.fibre (box L) N) :
    |centeredCutoffBackgroundIntegral L R η| ≤ (N : ℝ) * ((4*L/R)*L) := by
  have hηm : η.measure.restrict (box L) = η.measure :=
    Measure.restrict_eq_self_of_ae_mem hη.1
  rw [centeredCutoffBackgroundIntegral, hηm]
  obtain ⟨x, hx⟩ := Configuration.exists_tuple_of_mem_fibre
    (intervalWindow L hL).measurable hη
  rw [← hx, Configuration.integral_ofTuple]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
      cutoffBackground_centered_bound hL hR
        (by simpa only [intervalWindow, box, ite_eq_left hL] using (x i).property))

/-- Centering subtracts exactly the common count times the value at zero. -/
theorem centeredCutoffBackgroundIntegral_eq_sub {L R : ℝ} {N : ℕ}
    (hL : 0 < L) {η : Configuration}
    (hη : η ∈ Configuration.fibre (box L) N) :
    centeredCutoffBackgroundIntegral L R η =
      (∫ x in box L, cutoffBackground R x ∂η.measure) -
        (N : ℝ) * cutoffBackground R 0 := by
  have hηm : η.measure.restrict (box L) = η.measure :=
    Measure.restrict_eq_self_of_ae_mem hη.1
  rw [centeredCutoffBackgroundIntegral, hηm]
  obtain ⟨x, hx⟩ := Configuration.exists_tuple_of_mem_fibre
    (intervalWindow L hL).measurable hη
  rw [← hx]
  simp only [Configuration.integral_ofTuple, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Equal counts remove the centering constant from the compensation difference. -/
theorem centeredCutoffBackgroundIntegral_sub_eq {L R : ℝ} {N : ℕ}
    (hL : 0 < L) {X Y : Configuration}
    (hX : X ∈ Configuration.fibre (box L) N)
    (hY : Y ∈ Configuration.fibre (box L) N) :
    centeredCutoffBackgroundIntegral L R Y - centeredCutoffBackgroundIntegral L R X =
      (∫ x in box L, cutoffBackground R x ∂Y.measure) -
        ∫ x in box L, cutoffBackground R x ∂X.measure := by
  rw [centeredCutoffBackgroundIntegral_eq_sub hL hY,
    centeredCutoffBackgroundIntegral_eq_sub hL hX]
  ring

/-- Matched interior counts cancel the constant part of the full background.
This is the compensation estimate following (47). -/
theorem centeredCutoffBackgroundIntegral_sub_abs_le {L R : ℝ} {N : ℕ}
    (hL : 0 < L) (hR : 2*L ≤ R) {X Y : Configuration}
    (hX : X ∈ Configuration.fibre (box L) N)
    (hY : Y ∈ Configuration.fibre (box L) N) :
    |centeredCutoffBackgroundIntegral L R Y -
      centeredCutoffBackgroundIntegral L R X| ≤ 8*(N : ℝ)*L^2/R := by
  have hXb := centeredCutoffBackgroundIntegral_abs_le hL hR hX
  have hYb := centeredCutoffBackgroundIntegral_abs_le hL hR hY
  calc
    _ ≤ |centeredCutoffBackgroundIntegral L R Y| +
        |centeredCutoffBackgroundIntegral L R X| := abs_sub _ _
    _ ≤ (N : ℝ)*((4*L/R)*L) + (N : ℝ)*((4*L/R)*L) := add_le_add hYb hXb
    _ = _ := by ring

/-- The same vanishing bound for the literal full-cutoff compensation difference. -/
theorem cutoffBackgroundIntegral_sub_abs_le {L R : ℝ} {N : ℕ}
    (hL : 0 < L) (hR : 2*L ≤ R) {X Y : Configuration}
    (hX : X ∈ Configuration.fibre (box L) N)
    (hY : Y ∈ Configuration.fibre (box L) N) :
    |(∫ x in box L, cutoffBackground R x ∂Y.measure) -
      ∫ x in box L, cutoffBackground R x ∂X.measure| ≤ 8*(N : ℝ)*L^2/R := by
  rw [← centeredCutoffBackgroundIntegral_sub_eq hL hX hY]
  exact centeredCutoffBackgroundIntegral_sub_abs_le hL hR hX hY

end
end SineBetaDLR
end
