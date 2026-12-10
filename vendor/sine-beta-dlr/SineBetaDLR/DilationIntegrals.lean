module

public import SineBetaDLR.DilationStatement
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR
noncomputable section

@[simp] theorem box_zero : box 0 = ∅ := by simp [box]

@[simp] theorem intervalPotential_of_nonpos {L : ℝ} (hL : L ≤ 0) (u : ℝ) :
    intervalPotential L u = 0 := by
  simp [intervalPotential, box, not_lt.mpr hL]

@[simp] theorem backgroundEnergy_of_nonpos {L : ℝ} (hL : L ≤ 0) :
    backgroundEnergy L = 0 := by
  simp [backgroundEnergy, box, not_lt.mpr hL]

/-- The interval potential in equation (20), including the endpoint values. -/
theorem intervalPotential_eq {L : ℝ} (hL : 0 < L) (u : ℝ) :
    intervalPotential L u =
      L - u * Real.log u - (L - u) * Real.log (L - u) := by
  rw [intervalPotential, box, ite_eq_left hL, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le]
  simp_rw [logKernel, Real.log_abs]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left Real.log u, integral_log]
  rw [sub_zero, show u - L = -(L - u) by ring, Real.log_neg_eq_log]
  ring

/-- The continuous logarithmic primitive needed for the background integral. -/
theorem integral_mul_log {L : ℝ} (hL : 0 ≤ L) :
    (∫ u in (0 : ℝ)..L, u * Real.log u) =
      L ^ 2 / 2 * Real.log L - L ^ 2 / 4 := by
  have hc : Continuous (fun x : ℝ => x * (x * Real.log x) / 2 - x ^ 2 / 4) :=
    ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub
      ((continuous_id.pow 2).div_const 4)
  have hd : ∀ x ∈ Ioo (0 : ℝ) L,
      HasDerivAt (fun x : ℝ => x * (x * Real.log x) / 2 - x ^ 2 / 4)
        (x * Real.log x) x := by
    intro x hx
    convert (((hasDerivAt_id x).mul (Real.hasDerivAt_mul_log (ne_of_gt hx.1))).div_const 2).sub
      (((hasDerivAt_id x).pow 2).div_const 4) using 1
    · ext y
      simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp only [id_eq]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hc.continuousOn hd
    (Real.continuous_mul_log.intervalIntegrable 0 L)]
  simp only [Real.log_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
  ring


/-- Equation (21): the energy of Lebesgue background on the interval. -/
theorem backgroundEnergy_eq {L : ℝ} (hL : 0 < L) :
    backgroundEnergy L = L ^ 2 * ((3 / 2 : ℝ) - Real.log L) := by
  rw [backgroundEnergy, box, ite_eq_left hL, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le]
  simp_rw [intervalPotential_eq hL]
  have hm : IntervalIntegrable (fun u : ℝ => u * Real.log u) volume 0 L :=
    Real.continuous_mul_log.intervalIntegrable 0 L
  have hs : IntervalIntegrable (fun u : ℝ => (L-u) * Real.log (L-u)) volume 0 L :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hm) hs,
    intervalIntegral.integral_sub intervalIntegrable_const hm,
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x * Real.log x) L]
  simp only [sub_self, sub_zero, smul_eq_mul]
  rw [integral_mul_log hL.le]
  ring

/-- Multiplication of the continuous logarithmic primitive, also at zero. -/
theorem mul_log_mul {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (a * x) * Real.log (a * x) = a * (x * Real.log x + x * Real.log a) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_mul ha.ne' hx]
    ring

/-- Scaling of equation (20), including both endpoints of the interval. -/
theorem intervalPotential_mul {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (u : ℝ) :
    intervalPotential (a * L) (a * u) =
      a * (intervalPotential L u - L * Real.log a) := by
  rw [intervalPotential_eq (mul_pos ha hL), intervalPotential_eq hL,
    show a * L - a * u = a * (L - u) by ring,
    mul_log_mul ha u, mul_log_mul ha (L-u)]
  ring


/-- The oriented logarithmic-ratio integral behind equation (25). -/
theorem integral_log_ratio {L x : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hxL : x ≤ L) :
    (∫ s in x..L, Real.log ((L - s) / s)) =
      intervalPotential L L - intervalPotential L x := by
  have hc : IntervalIntegrable (fun s : ℝ => Real.log (L-s)) volume x L := by
    simpa only [sub_zero, sub_sub_cancel] using
      ((intervalIntegral.intervalIntegrable_log' :
        IntervalIntegrable Real.log volume 0 (L-x)).comp_sub_left L).symm
  calc
    (∫ s in x..L, Real.log ((L-s)/s)) =
        ∫ s in x..L, Real.log (L-s) - Real.log s := by
      apply intervalIntegral.integral_congr_Ioo_of_le hxL
      intro s hs
      exact Real.log_div (ne_of_gt (sub_pos.mpr hs.2)) (ne_of_gt (hx.trans_lt hs.1))
    _ = intervalPotential L L - intervalPotential L x := by
      rw [intervalIntegral.integral_sub hc intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_comp_sub_left Real.log L, integral_log, integral_log,
        intervalPotential_eq hL, intervalPotential_eq hL]
      simp only [sub_self, Real.log_zero, mul_zero, sub_zero]
      ring

end
end SineBetaDLR
end
