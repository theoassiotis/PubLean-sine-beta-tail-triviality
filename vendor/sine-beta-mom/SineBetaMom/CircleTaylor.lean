module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Metric Set
open scoped Real ComplexConjugate

namespace SineBetaMom

private theorem norm_sq_add_eq (a b : ℂ) :
    ‖a+b‖^2 = ‖a‖^2 + 2 * (conj a * b).re + ‖b‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Orthogonality of the constant Taylor term to the remaining series on a
circle. Divided differences express the analytic remainder at the origin. -/
theorem circleAverage_norm_sq_dslope {f : ℂ → ℂ} {ρ R : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 ρ =
      ‖f 0‖ ^ 2 + ρ^2 * Real.circleAverage (fun z => ‖dslope f 0 z‖^2) 0 ρ := by
  have hsub : Metric.closedBall (0 : ℂ) |ρ| ⊆ Metric.ball 0 R := by
    rw [abs_of_nonneg hρ]
    exact Metric.closedBall_subset_ball hρR
  have hFa : AnalyticOnNhd ℂ f (Metric.closedBall 0 |ρ|) := hf.mono hsub
  have hF : ContinuousOn f (Metric.closedBall 0 |ρ|) := hFa.continuousOn
  have hG := (hFa.dslope 0).continuousOn
  let L : ℂ →L[ℝ] ℝ := (2 : ℝ) • (Complex.reCLM.comp
    (ContinuousLinearMap.mul ℝ ℂ (conj (f 0))))
  let f0 (z : ℂ) := f z - f 0
  let g (z : ℂ) := ‖dslope f 0 z‖^2
  have hF0 : ContinuousOn f0 (Metric.closedBall 0 |ρ|) := hF.sub continuousOn_const
  have hGc : ContinuousOn g (Metric.closedBall 0 |ρ|) := hG.norm.pow 2
  have hFi : CircleIntegrable f 0 ρ := (hF.mono sphere_subset_closedBall).circleIntegrable'
  have hF0i : CircleIntegrable f0 0 ρ := (hF0.mono sphere_subset_closedBall).circleIntegrable'
  have hGi : CircleIntegrable g 0 ρ := (hGc.mono sphere_subset_closedBall).circleIntegrable'
  have hLi : CircleIntegrable (L ∘ f0) 0 ρ :=
    ((L.continuous.comp_continuousOn hF0).mono sphere_subset_closedBall).circleIntegrable'
  have hGscaled : CircleIntegrable ((ρ^2 : ℝ) • g) 0 ρ :=
    ((hGc.const_smul (ρ^2)).mono sphere_subset_closedBall).circleIntegrable'
  have hmean : Real.circleAverage f 0 ρ = f 0 :=
    (hFa.differentiableOn.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleAverage
  have hL0 : Real.circleAverage (L ∘ f0) 0 ρ = 0 := by
    rw [L.circleAverage_comp_comm hF0i]
    change L (Real.circleAverage (fun z => f z - f 0) 0 ρ) = 0
    rw [Real.circleAverage_fun_sub hFi (circleIntegrable_const _ _ _),
      Real.circleAverage_const, hmean, sub_self, map_zero]
  have hEq : EqOn (fun z => ‖f z‖^2)
      ((fun _ => ‖f 0‖^2) + (L ∘ f0) + (ρ^2 : ℝ) • g) (Metric.sphere 0 |ρ|) := by
    intro z hz
    have hzρ : ‖z‖ = ρ := by simpa [mem_sphere_iff_norm, abs_of_nonneg hρ] using hz
    have hd : f z - f 0 = z * dslope f 0 z := by
      simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope f 0 z).symm
    have hex : f z = f 0 + (f z - f 0) := by ring
    have htail : ‖f z - f 0‖^2 = ρ^2 * g z := by rw [hd, norm_mul, mul_pow, hzρ]
    calc
      ‖f z‖^2 = ‖f 0 + (f z - f 0)‖^2 := congrArg (fun z : ℂ => ‖z‖^2) hex
      _ = _ := by rw [norm_sq_add_eq, htail]; rfl
  rw [Real.circleAverage_congr_sphere hEq,
    Real.circleAverage_add ((circleIntegrable_const _ _ _).add hLi) hGscaled,
    Real.circleAverage_add (circleIntegrable_const _ _ _) hLi, Real.circleAverage_const,
    hL0, add_zero, Real.circleAverage_smul, smul_eq_mul]

/-- A uniform bound for the second divided difference of a bounded analytic
function on the open unit disk. -/
theorem norm_dslope_dslope_le {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) : ‖dslope (dslope f 0) 0 z‖ ≤ 4*M := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := mem_ball_self one_pos
  have hm : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) (2*M)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hM w hw, hM 0 h0])
  have h1 (w : ℂ) (hw : w ∈ Metric.ball 0 1) : ‖dslope f 0 w‖ ≤ 2*M := by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hm hw
  have h2 : MapsTo (dslope f 0) (Metric.ball 0 1) (Metric.closedBall (dslope f 0 0) (4*M)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [h1 w hw, h1 0 h0])
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (hf.dslope 0).differentiableOn h2 hz

/-- The first two terms of the mean square Taylor expansion, with a uniform
fourth-order error on the open unit disk. -/
theorem circleAverage_norm_sq_le_quartic {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z => ‖f z‖^2) 0 ρ ≤
      ‖f 0‖^2 + ρ^2 * ‖deriv f 0‖^2 + (4*M)^2 * ρ^4 := by
  rw [circleAverage_norm_sq_dslope hf hρ hρ1,
    circleAverage_norm_sq_dslope (hf.dslope 0) hρ hρ1, dslope_same]
  have hSphere : Metric.sphere (0 : ℂ) |ρ| ⊆ Metric.ball 0 1 := by
    rw [abs_of_nonneg hρ]
    exact sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ1)
  have hci := (((hf.dslope 0).dslope 0).continuousOn.norm.pow 2).mono hSphere
  have hB := Real.circleAverage_mono_on_of_le_circle hci.circleIntegrable' (a := (4*M)^2)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (norm_dslope_dslope_le hf hM (hSphere hw)) 2)
  calc
    _ ≤ ‖f 0‖^2 + ρ^2 * (‖deriv f 0‖^2 + ρ^2 * (4*M)^2) := by gcongr; exact hB
    _ = _ := by ring

end SineBetaMom

end
