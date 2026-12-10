module

public import SineBetaMom.GammaShiftMainTerm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem binetKernel_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ binetKernel t := by
  let g (x : ℝ) := (x-2)*Real.exp x+x+2
  have hD (x : ℝ) : HasDerivAt g ((x-1)*Real.exp x+1) x := by
    have h := (((hasDerivAt_id x).sub_const 2).mul (Real.hasDerivAt_exp x)).add
      (hasDerivAt_id x) |>.add_const 2
    exact h.congr_deriv (by dsimp; ring)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hD x).continuousAt.continuousWithinAt
    · exact fun x _ => (hD x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hD x).deriv]
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      nlinarith only [h]
  have hg : 0 ≤ g t := by
    have h := hmono (self_mem_Ici (a := (0:ℝ))) ht.le ht.le
    simpa [g] using h
  have hp : 0 < Real.exp t-1 := by have := Real.add_one_le_exp t; linarith
  have he : binetKernel t = g t/(2*t^2*(Real.exp t-1)) := by
    unfold binetKernel
    dsimp [g]
    field_simp [ht.ne', hp.ne']
    ring
  rw [he]
  positivity

private noncomputable def binetCorrection (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), binetKernel t * Real.exp (-x*t)

private theorem integrableOn_binetCorrection {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => binetKernel t * Real.exp (-x*t)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).const_mul 3).mono'
    (by unfold binetKernel; fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_binetKernel_le ht) (Real.exp_pos _).le

theorem integrableOn_binetKernel_exp_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun t => binetKernel t * (Real.exp (-y*t)-Real.exp (-x*t))) (Ioi 0) := by
  simp only [mul_sub]
  exact (integrableOn_binetCorrection hy).sub (integrableOn_binetCorrection hx)

private theorem convexOn_binetCorrection : ConvexOn ℝ (Ioi 0) binetCorrection := by
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : 0 < a*x+b*y := by
    by_cases h : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
    · have ha' : a = 0 := le_antisymm (le_of_not_gt h) ha
      rw [ha', zero_add] at hab
      simpa [ha', hab] using hy
  simp only [smul_eq_mul, binetCorrection]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrableOn_binetCorrection hx).const_mul a)
      ((integrableOn_binetCorrection hy).const_mul b)]
  refine setIntegral_mono_on (integrableOn_binetCorrection hxy)
    (((integrableOn_binetCorrection hx).const_mul a).add
      ((integrableOn_binetCorrection hy).const_mul b)) measurableSet_Ioi fun t ht => ?_
  have h := convexOn_exp.2 (x := -x*t) (y := -y*t) trivial trivial ha hb hab
  simp only [smul_eq_mul] at h
  rw [show -(a*x+b*y)*t = a*(-x*t)+b*(-y*t) by ring]
  calc
    _ ≤ binetKernel t * (a*Real.exp (-x*t)+b*Real.exp (-y*t)) :=
      mul_le_mul_of_nonneg_left h (binetKernel_nonneg ht)
    _ = _ := by ring

private theorem binetKernel_mul_one_sub_exp {t : ℝ} (ht : 0 < t) :
    binetKernel t * (1-Real.exp (-t)) =
      ∫ u in Ioc (0 : ℝ) 1, (1/2-u)*Real.exp (-u*t) := by
  have hp : 0 < Real.exp t-1 := by have := Real.add_one_le_exp t; linarith
  let F (u : ℝ) := Real.exp (-u*t)*((u-1/2)/t+1/t^2)
  have hD (u : ℝ) : HasDerivAt F ((1/2-u)*Real.exp (-u*t)) u := by
    have h := (((hasDerivAt_id u).neg.mul_const t).exp).mul
      ((((hasDerivAt_id u).sub_const (1/2)).div_const t).add_const (1/t^2))
    exact h.congr_deriv (by dsimp; field_simp [ht.ne']; ring)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (by
      apply Continuous.intervalIntegrable
      fun_prop)]
  unfold binetKernel
  dsimp [F]
  simp only [neg_zero, zero_mul, Real.exp_zero, neg_mul, one_mul]
  rw [Real.exp_neg]
  field_simp [ht.ne', hp.ne', (Real.exp_pos t).ne']
  ring

private theorem binetCorrection_sub_succ {x : ℝ} (hx : 0 < x) :
    binetCorrection x - binetCorrection (x+1) =
      (x+1/2)*(Real.log (x+1)-Real.log x)-1 := by
  let f (t u : ℝ) := (1/2-u)*Real.exp (-(x+u)*t)
  have hfM : Measurable (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hF : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mul_prod
      (integrable_const (1:ℝ) (μ := ν))).mono' hfM.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hfM.norm (by fun_prop))).mpr
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    change ‖(1/2-u)*Real.exp (-(x+u)*t)‖ ≤ Real.exp (-x*t)*1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one]
    have hu' : |1/2-u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have ht' : Real.exp (-(x+u)*t) ≤ Real.exp (-x*t) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hu.1.le (show 0 ≤ t from ht.le)])
    simpa only [one_mul] using mul_le_mul hu' ht' (Real.exp_pos _).le zero_le_one
  have hSwap : binetCorrection x - binetCorrection (x+1) =
      ∫ u in Ioc (0 : ℝ) 1, (1/2-u)/(x+u) := by
    unfold binetCorrection
    rw [← integral_sub (integrableOn_binetCorrection hx)
      (integrableOn_binetCorrection (by positivity : 0 < x+1))]
    calc
      _ = ∫ t in Ioi (0 : ℝ), ∫ u in Ioc (0 : ℝ) 1, f t u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have he (u : ℝ) : f t u = Real.exp (-x*t)*((1/2-u)*Real.exp (-u*t)) := by
          unfold f
          rw [show -(x+u)*t = -x*t + -u*t by ring, Real.exp_add]
          ring
        simp_rw [he, integral_const_mul, ← binetKernel_mul_one_sub_exp ht]
        rw [show -(x+1)*t = -x*t + -t by ring, Real.exp_add]
        ring
      _ = ∫ u in Ioc (0 : ℝ) 1, ∫ t in Ioi (0 : ℝ), f t u := integral_integral_swap hF
      _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hp : 0 < x+u := add_pos hx hu.1
        unfold f
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hp) 0]
        simp only [mul_zero, Real.exp_zero, div_eq_mul_inv, neg_inv, neg_mul, one_mul, neg_neg]
  rw [hSwap, ← intervalIntegral.integral_of_le zero_le_one]
  let F (u : ℝ) := (x+1/2)*Real.log (x+u)-u
  have hD (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F ((1/2-u)/(x+u)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hp : 0 < x+u := add_pos_of_pos_of_nonneg hx hu.1
    have h := ((((hasDerivAt_id u).const_add x).log hp.ne').const_mul (x+1/2)).sub (hasDerivAt_id u)
    exact h.congr_deriv (by dsimp; field_simp [hp.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD]
  · dsimp [F]
    rw [add_zero]
    ring
  · apply ContinuousOn.intervalIntegrable
    apply (continuous_const.sub continuous_id').continuousOn.div
      (continuous_const.add continuous_id').continuousOn
    rw [uIcc_of_le zero_le_one]
    exact fun u hu => (add_pos_of_pos_of_nonneg hx hu.1).ne'

private theorem convexOn_stirlingMain : ConvexOn ℝ (Ioi 0) stirlingMain := by
  have h₁ := Real.convexOn_mul_log.subset (Ioi_subset_Ici_self : Ioi (0:ℝ) ⊆ Ici 0) (convex_Ioi _)
  have h₂ := ConcaveOn.smul (show 0 ≤ (1:ℝ)/2 by norm_num)
    strictConcaveOn_log_Ioi.concaveOn
  have h₃ := concaveOn_id (convex_Ioi (𝕜 := ℝ) (0:ℝ))
  have h := (h₁.sub h₂).sub h₃
  convert h using 1
  funext x
  simp only [stirlingMain, Pi.sub_apply, smul_eq_mul, id_eq]
  ring

private theorem stirlingMain_add_binetCorrection_succ {x : ℝ} (hx : 0 < x) :
    stirlingMain (x+1) + binetCorrection (x+1) =
      stirlingMain x + binetCorrection x + Real.log x := by
  have h := binetCorrection_sub_succ hx
  unfold stirlingMain
  linear_combination -h

/-- Binet's formula for a difference of real log Gamma values. The additive
normalization disappears. It follows from convexity and the Gamma recurrence. -/
theorem log_gamma_sub_eq_stirlingMain_binet {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (Real.Gamma y) - Real.log (Real.Gamma x) =
      stirlingMain y - stirlingMain x +
        ∫ t in Ioi (0 : ℝ), binetKernel t * (Real.exp (-y*t)-Real.exp (-x*t)) := by
  let F (v : ℝ) := stirlingMain v + binetCorrection v
  let G (v : ℝ) := Real.exp (F v-F 1)
  have hLog : Real.log ∘ G = fun v => F v-F 1 := by ext v; simp [G]
  have hC : ConvexOn ℝ (Ioi 0) (Real.log ∘ G) := by
    rw [hLog]
    simp only [sub_eq_add_neg]
    exact (convexOn_stirlingMain.add convexOn_binetCorrection).add_const (-F 1)
  have hG := Real.eq_Gamma_of_log_convex hC
    (fun {v} hv => by
      unfold G
      rw [show F (v+1) = F v + Real.log v from stirlingMain_add_binetCorrection_succ hv,
        show F v + Real.log v - F 1 = Real.log v + (F v - F 1) by ring,
        Real.exp_add, Real.exp_log hv])
    (fun _ => Real.exp_pos _) (by simp [G])
  rw [← hG (show x ∈ Ioi 0 from hx), ← hG (show y ∈ Ioi 0 from hy)]
  simp only [G, Real.log_exp, F, binetCorrection, mul_sub]
  rw [integral_sub (integrableOn_binetCorrection hy) (integrableOn_binetCorrection hx)]
  ring

end SineBetaMom

end
