module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

private theorem logGamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log (Real.Gamma x) + Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

private theorem logGamma_increment_bounds {x d : ℝ} (hx : 1 < x) (hd : 0 < d) :
    d * Real.log (x - 1) ≤ Real.log (Real.Gamma (x + d)) - Real.log (Real.Gamma x) ∧
    Real.log (Real.Gamma (x + d)) - Real.log (Real.Gamma x) ≤ d * Real.log (x + d) := by
  have hx₀ : 0 < x - 1 := by linarith
  have hxd : 0 < x + d := by linarith
  have hm := (convexOn_iff_slope_mono_adjacent.mp Real.convexOn_log_Gamma).2
  have hlo := hm (x := x - 1) (y := x) (z := x + d)
    hx₀ hxd (by linarith) (by linarith)
  have hhi := hm (x := x) (y := x + d) (z := x + d + 1)
    (by linarith : 0 < x) (by linarith : 0 < x + d + 1) (by linarith) (by linarith)
  simp only [Function.comp_apply] at hlo hhi
  rw [show x - (x - 1) = 1 by ring, show x + d - x = d by ring, div_one] at hlo
  rw [show x + d - x = d by ring, show x + d + 1 - (x + d) = 1 by ring, div_one] at hhi
  have hstep : Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) = Real.log (x - 1) := by
    have hs := logGamma_add_one hx₀
    rw [sub_add_cancel] at hs
    linarith
  rw [hstep] at hlo
  rw [logGamma_add_one hxd] at hhi
  have hhi' : (Real.log (Real.Gamma (x + d)) - Real.log (Real.Gamma x)) / d ≤
      Real.log (x + d) := by linarith
  constructor
  · exact mul_comm (Real.log (x - 1)) d ▸ (le_div_iff₀ hd).1 hlo
  · exact mul_comm (Real.log (x + d)) d ▸ (div_le_iff₀ hd).1 hhi'

private theorem tendsto_logGamma_ratio_of_lt {a b : ℝ} (hba : b < a) :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma (x + b))
      - (a - b) * Real.log x) atTop (𝓝 0) := by
  have hLo := (Real.tendsto_log_comp_add_sub_log (b - 1)).const_mul (a - b)
  have hHi := (Real.tendsto_log_comp_add_sub_log a).const_mul (a - b)
  rw [mul_zero] at hLo hHi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 - b)] with x hx
    have h := (logGamma_increment_bounds (x := x + b) (d := a - b)
      (by linarith) (sub_pos.2 hba)).1
    rw [show x + b - 1 = x + (b - 1) by ring, show x + b + (a - b) = x + a by ring] at h
    rw [mul_sub]
    linarith
  · filter_upwards [eventually_gt_atTop (1 - b)] with x hx
    have h := (logGamma_increment_bounds (x := x + b) (d := a - b)
      (by linarith) (sub_pos.2 hba)).2
    rw [show x + b + (a - b) = x + a by ring] at h
    rw [mul_sub]
    linarith

private theorem tendsto_logGamma_ratio (a b : ℝ) :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma (x + a)) - Real.log (Real.Gamma (x + b))
      - (a - b) * Real.log x) atTop (𝓝 0) := by
  rcases lt_trichotomy b a with h | rfl | h
  · exact tendsto_logGamma_ratio_of_lt h
  · simp
  · have hneg := (tendsto_logGamma_ratio_of_lt h).neg
    rw [neg_zero] at hneg
    apply hneg.congr
    intro x
    ring

/-- Gamma-ratio asymptotic along positive real bases, with arbitrary fixed shifts. -/
theorem tendsto_gamma_ratio_real (a b : ℝ) :
    Tendsto (fun x : ℝ => (Real.Gamma (x + a) / Real.Gamma (x + b)) / x ^ (a - b))
      atTop (𝓝 1) := by
  refine (Real.tendsto_exp_nhds_zero_nhds_one.comp (tendsto_logGamma_ratio a b)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-a), eventually_gt_atTop (-b)]
    with x hx hxa hxb
  have ha : 0 < Real.Gamma (x + a) := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 < Real.Gamma (x + b) := Real.Gamma_pos_of_pos (by linarith)
  simp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb, Real.rpow_def_of_pos hx,
    mul_comm (Real.log x)]

end SineBetaMom

end
