module

public import SineBetaMom.HyperbolicClockLaplaceODE
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

theorem continuous_hyperbolicClockLaplaceD3 {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    Continuous (hyperbolicClockLaplaceD3 c rate) := by
  let := isProbabilityMeasure_gammaMeasure hc zero_lt_one
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto (fun y => ∫ g,
    hyperbolicClockLaplaceKernelD3 (hyperbolicClockLaplaceScale rate y) g ∂gammaMeasure c 1)
    (𝓝 x) (𝓝 (∫ g, hyperbolicClockLaplaceKernelD3 (hyperbolicClockLaplaceScale rate x) g
      ∂gammaMeasure c 1))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (104 : ℝ))
  · exact Eventually.of_forall fun _ => (measurable_hyperbolicClockLaplaceKernelD3 _).aestronglyMeasurable
  · exact Eventually.of_forall fun y => (ae_pos_gammaMeasure_rate_one c).mono fun _ hg =>
      abs_hyperbolicClockLaplaceKernelD3_le
        (div_nonneg (mul_nonneg hr (Real.exp_pos _).le) (by norm_num)) hg.le
  · exact integrable_const _
  · apply Eventually.of_forall
    intro g
    apply Continuous.continuousAt
    unfold hyperbolicClockLaplaceKernelD3 hyperbolicClockLaplaceKernel hyperbolicClockLaplaceScale
    fun_prop

private theorem hyperbolicClockLaplace_deriv_eq {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    deriv (hyperbolicClockLaplace c rate) = hyperbolicClockLaplaceD1 c rate :=
  funext fun x => (hasDerivAt_hyperbolicClockLaplace hc hr x).deriv

private theorem hyperbolicClockLaplaceD1_deriv_eq {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    deriv (hyperbolicClockLaplaceD1 c rate) = hyperbolicClockLaplaceD2 c rate :=
  funext fun x => (hasDerivAt_hyperbolicClockLaplaceD1 hc hr x).deriv

private theorem hyperbolicClockLaplaceD2_deriv_eq {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    deriv (hyperbolicClockLaplaceD2 c rate) = hyperbolicClockLaplaceD3 c rate :=
  funext fun x => (hasDerivAt_hyperbolicClockLaplaceD2 hc hr x).deriv

theorem contDiff_hyperbolicClockLaplace {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    ContDiff ℝ 3 (hyperbolicClockLaplace c rate) := by
  have hD2 : ContDiff ℝ 1 (hyperbolicClockLaplaceD2 c rate) := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun x => (hasDerivAt_hyperbolicClockLaplaceD2 hc hr x).differentiableAt,
      (hyperbolicClockLaplaceD2_deriv_eq hc hr).symm ▸ continuous_hyperbolicClockLaplaceD3 hc hr⟩
  have hD1 : ContDiff ℝ 2 (hyperbolicClockLaplaceD1 c rate) := by
    change ContDiff ℝ (1+1) (hyperbolicClockLaplaceD1 c rate)
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun x => (hasDerivAt_hyperbolicClockLaplaceD1 hc hr x).differentiableAt, by simp, ?_⟩
    rwa [hyperbolicClockLaplaceD1_deriv_eq hc hr]
  change ContDiff ℝ (2+1) (hyperbolicClockLaplace c rate)
  refine contDiff_succ_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_hyperbolicClockLaplace hc hr x).differentiableAt, by simp, ?_⟩
  rwa [hyperbolicClockLaplace_deriv_eq hc hr]

private theorem hyperbolicClockLaplace_iteratedDeriv_three {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate) :
    iteratedDeriv 3 (hyperbolicClockLaplace c rate) = hyperbolicClockLaplaceD3 c rate := by
  simp only [iteratedDeriv_succ (n := 2), iteratedDeriv_succ (n := 1), iteratedDeriv_one,
    hyperbolicClockLaplace_deriv_eq hc hr, hyperbolicClockLaplaceD1_deriv_eq hc hr,
    hyperbolicClockLaplaceD2_deriv_eq hc hr]

/-- A uniform cubic error in the quadratic Taylor approximation, valid for
either sign of the Brownian log-height increment. -/
theorem abs_hyperbolicClockLaplace_quadratic_error_le {c rate : ℝ} (hc : 0 < c) (hr : 0 ≤ rate)
    (x y : ℝ) :
    |hyperbolicClockLaplace c rate y - (hyperbolicClockLaplace c rate x +
      hyperbolicClockLaplaceD1 c rate x * (y-x) +
      (1/2) * hyperbolicClockLaplaceD2 c rate x * (y-x)^2)| ≤ (104/6) * |y-x|^3 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  let f := hyperbolicClockLaplace c rate
  have hf : ContDiff ℝ 3 f := contDiff_hyperbolicClockLaplace hc hr
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxy hf.contDiffOn
  have hU := uniqueDiffOn_uIcc hxy
  have hWithinOne : iteratedDerivWithin 1 f (uIcc x y) x = hyperbolicClockLaplaceD1 c rate x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hf.of_le (by norm_num :
      (1 : WithTop ℕ∞) ≤ 3)).contDiffAt) left_mem_uIcc, iteratedDeriv_one,
      hyperbolicClockLaplace_deriv_eq hc hr]
  have hWithinTwo : iteratedDerivWithin 2 f (uIcc x y) x = hyperbolicClockLaplaceD2 c rate x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hf.of_le (by norm_num :
      (2 : WithTop ℕ∞) ≤ 3)).contDiffAt) left_mem_uIcc]
    change iteratedDeriv (1 + 1) (hyperbolicClockLaplace c rate) x = _
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hyperbolicClockLaplace_deriv_eq hc hr,
      hyperbolicClockLaplaceD1_deriv_eq hc hr]
  have hTaylor : taylorWithinEval f 2 (uIcc x y) x y =
      f x + hyperbolicClockLaplaceD1 c rate x * (y-x) +
        (1/2) * hyperbolicClockLaplaceD2 c rate x * (y-x)^2 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    simp only [Nat.reduceAdd, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
      zero_add, pow_one, smul_eq_mul, hWithinOne, hWithinTwo]
    ring
  change |f y - _| ≤ _
  rw [← hTaylor, hz]
  change |iteratedDeriv 3 (hyperbolicClockLaplace c rate) z * (y-x)^3 / 6| ≤ _
  rw [hyperbolicClockLaplace_iteratedDeriv_three hc hr]
  rw [abs_div, abs_mul, abs_pow]
  norm_num
  calc
    _ ≤ (104 : ℝ) * |y-x|^3 / 6 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_hyperbolicClockLaplaceD3_le hc hr z) (by positivity)) (by norm_num)
    _ = _ := by ring

end SineBetaMom

end
