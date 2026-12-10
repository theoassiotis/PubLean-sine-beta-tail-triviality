module

public import SineBetaMom.HaarCircleMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private noncomputable def halfPi : ℝ := Real.pi/2

private theorem halfPi_pos : 0 < halfPi := half_pos Real.pi_pos

private noncomputable def cosineKernel (p t x : ℝ) : ℝ :=
  Real.cos x^p*Real.exp (t*x)

private theorem continuous_cosineKernel {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    Continuous (cosineKernel p t) :=
  (Real.continuous_cos.rpow_const fun _ => Or.inr hp).mul (by fun_prop)

noncomputable def cosineLaplace (p t : ℝ) : ℝ :=
  ∫ x in Ioo (-(Real.pi/2)) (Real.pi/2), Real.cos x^p*Real.exp (t*x)

private theorem cosineLaplace_eq_interval (p t : ℝ) :
    cosineLaplace p t = ∫ x : ℝ in -halfPi..halfPi, cosineKernel p t x := by
  rw [intervalIntegral.integral_of_le (by linarith [halfPi_pos] : -halfPi ≤ halfPi),
    integral_Ioc_eq_integral_Ioo]
  rfl

/-- At zero angular exponent the cosine integral is an ordinary beta integral. -/
theorem cosineLaplace_zero {p : ℝ} (hp : 0 ≤ p) :
    cosineLaplace p 0 = beta ((p+1)/2) (1/2) := by
  rw [cosineLaplace_eq_interval]
  have hf := continuous_cosineKernel hp 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ 0)
    (hf.intervalIntegrable 0 _)]
  have hNeg := intervalIntegral.integral_comp_neg (f := cosineKernel p 0) (a := 0) (b := halfPi)
  simp only [cosineKernel, Real.cos_neg, zero_mul, Real.exp_zero, mul_one, neg_zero] at hNeg ⊢
  rw [← hNeg, ← two_mul]
  have hs : (∫ x : ℝ in 0..halfPi, Real.cos x^p) =
      ∫ x : ℝ in 0..halfPi, |Real.sin x|^p := by
    have hSub := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ => |Real.sin x|^p) (a := 0) (b := halfPi) halfPi
    simp only [sub_self, sub_zero] at hSub
    rw [← hSub]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le halfPi_pos.le]
    intro x hx
    change Real.cos x^p = |Real.sin (halfPi-x)|^p
    rw [halfPi, Real.sin_pi_div_two_sub, abs_of_nonneg
      ((Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).le)]
  rw [hs]
  have hBeta := two_mul_integral_sin_rpow (r := p/2) (by positivity)
  rwa [show 2*(p/2)=p by ring, show p/2+1/2 = (p+1)/2 by ring] at hBeta

private theorem cosineLaplace_zero_pos {p : ℝ} (hp : 0 ≤ p) : 0 < cosineLaplace p 0 := by
  rw [cosineLaplace_zero hp]
  exact beta_pos (by positivity) (by norm_num)

/-- Two integrations by parts, combined in a single derivative, give the
recurrence of the angular Laplace integral. -/
theorem cosineLaplace_step {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cosineLaplace (p+2) t =
      ((p+1)*(p+2))/((p+2)^2+t^2)*cosineLaplace p t := by
  let k := p+2
  let F (x : ℝ) := Real.cos x^k
  let F' (x : ℝ) := -k*Real.sin x*Real.cos x^(p+1)
  let F'' (x : ℝ) := k*(p+1)*Real.cos x^p-k^2*Real.cos x^k
  let G (x : ℝ) := Real.exp (t*x)*(F' x-t*F x)
  have hk : 1 ≤ k := by dsimp [k]; linarith
  have hk' : 1 ≤ p+1 := by linarith
  have hD (x : ℝ) : HasDerivAt F (F' x) x := by
    apply ((Real.hasDerivAt_cos x).rpow_const (Or.inr hk)).congr_deriv
    dsimp [F',k]
    rw [show p+2-1=p+1 by ring]
    ring
  have hD' (x : ℝ) (hx : x ∈ Icc (-halfPi) halfPi) :
      HasDerivAt F' (F'' x) x := by
    have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc hx
    have hC₁ : Real.cos x^(p+1) = Real.cos x^p*Real.cos x :=
      Real.rpow_add_one' hc (by linarith)
    have hC₂ : Real.cos x^k = Real.cos x^p*(Real.cos x)^2 := by
      dsimp [k]
      rw [Real.rpow_add_of_nonneg hc hp.le two_pos.le, Real.rpow_two]
    apply (((Real.hasDerivAt_sin x).const_mul (-k)).mul
      ((Real.hasDerivAt_cos x).rpow_const (Or.inr hk'))).congr_deriv
    simp only [F'', show p+1-1=p by ring, hC₁, hC₂]
    linear_combination (k*(p+1)*Real.cos x^p) * Real.sin_sq_add_cos_sq x
  have hG (x : ℝ) (hx : x ∈ uIcc (-halfPi) halfPi) :
      HasDerivAt G (k*(p+1)*cosineKernel p t x-(k^2+t^2)*cosineKernel k t x) x := by
    rw [uIcc_of_le (by linarith [halfPi_pos])] at hx
    have hExp := (((hasDerivAt_id x).const_mul t).exp)
    apply (hExp.mul ((hD' x hx).sub ((hD x).const_mul t))).congr_deriv
    dsimp [F, F', F'', cosineKernel]
    ring
  have hZero : (∫ x : ℝ in -halfPi..halfPi,
      k*(p+1)*cosineKernel p t x-(k^2+t^2)*cosineKernel k t x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((((continuous_cosineKernel hp.le t).const_mul _).sub
        ((continuous_cosineKernel (le_trans zero_le_one hk) t).const_mul _)).intervalIntegrable _ _)]
    simp [G,F,F', halfPi, Real.cos_neg, Real.cos_pi_div_two,
      Real.zero_rpow (show p+1 ≠ 0 by linarith), Real.zero_rpow (show k ≠ 0 by linarith)]
  rw [intervalIntegral.integral_sub
    (((continuous_cosineKernel hp.le t).const_mul _).intervalIntegrable _ _)
    (((continuous_cosineKernel (le_trans zero_le_one hk) t).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← cosineLaplace_eq_interval, ← cosineLaplace_eq_interval] at hZero
  have hPos : 0 < k^2+t^2 := by positivity
  change cosineLaplace k t = _ / (k^2+t^2) * cosineLaplace p t
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hPos.ne').mpr
  linear_combination -hZero

private theorem cosineLaplace_ratio_step {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cosineLaplace p t / cosineLaplace p 0 =
      (1+t^2/((p+2)^2)) * (cosineLaplace (p+2) t / cosineLaplace (p+2) 0) := by
  rw [cosineLaplace_step hp t, cosineLaplace_step hp 0, zero_pow (by decide), add_zero]
  have h0 := cosineLaplace_zero_pos hp.le
  have hDen : 0 < (p+2)^2+t^2 := by positivity
  field_simp [h0.ne',hDen.ne',(by linarith : p+1 ≠ 0),(by linarith : p+2 ≠ 0)]

private theorem integrableOn_cosineKernel {q : ℝ} (hq : 0 ≤ q) (t : ℝ) :
    IntegrableOn (cosineKernel q t) (Ioo (-halfPi) halfPi) :=
  (continuous_cosineKernel hq t).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem integral_cosineKernel_sin_sq {q : ℝ} (hq : 0 < q) :
    (∫ x in Ioo (-halfPi) halfPi, cosineKernel q 0 x*(Real.sin x)^2) =
      cosineLaplace q 0 / (q+2) := by
  have hEq :
      (∫ x in Ioo (-halfPi) halfPi, cosineKernel q 0 x*(Real.sin x)^2) =
        cosineLaplace q 0-cosineLaplace (q+2) 0 := by
    change _ = (∫ x in Ioo (-halfPi) halfPi, cosineKernel q 0 x) -
      (∫ x in Ioo (-halfPi) halfPi, cosineKernel (q+2) 0 x)
    rw [← integral_sub (integrableOn_cosineKernel hq.le 0)
      (integrableOn_cosineKernel (by positivity : 0 ≤ q+2) 0)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [cosineKernel, zero_mul, Real.exp_zero, mul_one]
    have hc := (Real.cos_pos_of_mem_Ioo hx).le
    rw [Real.rpow_add_of_nonneg hc hq.le two_pos.le, Real.rpow_two]
    linear_combination Real.cos x^q * Real.sin_sq_add_cos_sq x
  rw [hEq, cosineLaplace_step hq 0, zero_pow (by decide), add_zero]
  field_simp [(by positivity : 0 < q+2).ne']
  ring

/-- Under the cosine-power probability density, the angular variable
concentrates at zero. This follows from its exact sine-square moment. -/
theorem tendsto_cosineLaplace_ratio (t : ℝ) :
    Tendsto (fun q : ℝ => cosineLaplace q t / cosineLaplace q 0) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hNear : ∀ᶠ x : ℝ in 𝓝 0, |Real.exp (t*x)-1| < ε/2 := by
    have hc : Continuous (fun x : ℝ => |Real.exp (t*x)-1|) := by fun_prop
    have ht := (hc.continuousAt (x := 0)).tendsto
    simp only [mul_zero, Real.exp_zero, sub_self, abs_zero] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨d₀, hd₀, hLoc⟩ := Metric.eventually_nhds_iff.mp hNear
  let d := min d₀ (halfPi/2)
  have hd : 0 < d := lt_min hd₀ (half_pos halfPi_pos)
  have hdlt : d < halfPi := lt_of_le_of_lt (min_le_right _ _) (by linarith [halfPi_pos])
  have hdp : d < Real.pi := hdlt.trans (by unfold halfPi; linarith [Real.pi_pos])
  let K := Real.exp (|t| * halfPi)+1
  let D := K/(Real.sin d)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hs : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd hdp
  have hD : 0 ≤ D := div_nonneg hK (sq_nonneg _)
  have hDom (x : ℝ) (hx : x ∈ Ioo (-halfPi) halfPi) :
      |Real.exp (t*x)-1| ≤ ε/2+D*(Real.sin x)^2 := by
    have hAbs : |x| ≤ halfPi := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
    by_cases hxd : |x| < d
    · have hh := hLoc (y := x) (by
        rw [Real.dist_eq, sub_zero]
        exact hxd.trans_le (min_le_left _ _))
      exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hD (sq_nonneg _)))
    · have hsin : Real.sin d ≤ |Real.sin x| := by
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hAbs.trans (by unfold halfPi; linarith [Real.pi_pos]))]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [halfPi_pos,hd]) hAbs
          (le_of_not_gt hxd)
      have hSinSq : (Real.sin d)^2 ≤ (Real.sin x)^2 :=
        (pow_le_pow_left₀ hs.le hsin 2).trans_eq (sq_abs _)
      have hExp : Real.exp (t*x) ≤ Real.exp (|t| * halfPi) :=
        Real.exp_le_exp.mpr ((le_abs_self (t*x)).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hAbs (abs_nonneg _)))
      have hKD : K = D*(Real.sin d)^2 := by
        dsimp [D]
        field_simp [hs.ne']
      calc
        _ ≤ |Real.exp (t*x)|+|1| := abs_sub ..
        _ ≤ K := by
          rw [abs_of_pos (Real.exp_pos _), abs_one]
          exact add_le_add hExp le_rfl
        _ = D*(Real.sin d)^2 := hKD
        _ ≤ D*(Real.sin x)^2 := mul_le_mul_of_nonneg_left hSinSq hD
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hInv : Tendsto (fun q : ℝ => D/(q+2)) atTop (𝓝 0) := by
    have hShift : Tendsto (fun q : ℝ => q+2) atTop atTop := by
      refine tendsto_atTop.mpr fun R => ?_
      filter_upwards [eventually_ge_atTop (R-2)] with q hq
      linarith
    have h := (tendsto_inv_atTop_zero.comp hShift).const_mul D
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using h
  filter_upwards [eventually_gt_atTop (0:ℝ), hInv.eventually (gt_mem_nhds (half_pos hε))] with q hq hSmall
  have hJ := cosineLaplace_zero_pos hq.le
  let w := cosineKernel q 0
  let u (x : ℝ) := w x*(Real.sin x)^2
  have hu : IntegrableOn u (Ioo (-halfPi) halfPi) := by
    apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
    exact ((continuous_cosineKernel hq.le 0).mul (Real.continuous_sin.pow 2)).integrableOn_Icc
  have hB : IntegrableOn (fun x => ε/2*w x + D*u x) (Ioo (-halfPi) halfPi) :=
    ((integrableOn_cosineKernel hq.le 0).const_mul _).add (hu.const_mul _)
  have hBound : |cosineLaplace q t - cosineLaplace q 0| ≤
      ε/2*cosineLaplace q 0+D*(cosineLaplace q 0/(q+2)) := by
    have h := norm_integral_le_of_norm_le hB (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun x hx => show ‖cosineKernel q t x-w x‖ ≤ ε/2*w x+D*u x by
        have hc := (Real.cos_pos_of_mem_Ioo hx).le
        have hw : 0 ≤ w x := mul_nonneg (Real.rpow_nonneg hc _) (Real.exp_pos _).le
        have hw' : w x = Real.cos x^q := by simp [w,cosineKernel]
        rw [Real.norm_eq_abs, show cosineKernel q t x-w x = w x*(Real.exp (t*x)-1) by
          unfold cosineKernel; rw [hw']; ring, abs_mul, abs_of_nonneg hw]
        calc
          _ ≤ w x*(ε/2+D*(Real.sin x)^2) := mul_le_mul_of_nonneg_left (hDom x hx) hw
          _ = _ := by dsimp [u]; ring))
    rw [integral_add ((integrableOn_cosineKernel hq.le 0).const_mul _)
      (hu.const_mul _), integral_const_mul, integral_const_mul,
      integral_cosineKernel_sin_sq hq] at h
    rw [Real.norm_eq_abs, integral_sub (integrableOn_cosineKernel hq.le t)
      (integrableOn_cosineKernel hq.le 0)] at h
    exact h
  rw [Real.dist_eq]
  have hEq : cosineLaplace q t / cosineLaplace q 0 - 1 =
      (cosineLaplace q t-cosineLaplace q 0)/cosineLaplace q 0 := by
    rw [sub_div, div_self hJ.ne']
  rw [hEq, abs_div, abs_of_pos hJ]
  calc
    _ ≤ (ε/2*cosineLaplace q 0+D*(cosineLaplace q 0/(q+2)))/cosineLaplace q 0 :=
      div_le_div_of_nonneg_right hBound hJ.le
    _ = ε/2+D/(q+2) := by field_simp [hJ.ne',(by positivity : 0 < q+2).ne']
    _ < ε := by linarith

/-- The normalized cosine Laplace transform from the two-step recurrence.
The Gamma factor is identified by its Euler product. -/
theorem cosineLaplace_ratio_eq_coefficientGamma {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cosineLaplace p t / cosineLaplace p 0 =
      (coefficientGammaTransform (1+p/2) 0 t).re := by
  let J (q : ℝ) := cosineLaplace q t / cosineLaplace q 0
  let q (n : ℕ) := p+2*(n:ℝ)
  let F (n : ℕ) := 1+t^2/(q (n+1))^2
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hqStep (n : ℕ) : q (n+1) = q n+2 := by dsimp [q]; push_cast; ring
  have hJ (n : ℕ) : J p = (∏ j ∈ Finset.range n, F j)*J (q n) := by
    induction n with
    | zero => simp [F, q]
    | succ n ih =>
      calc
        J p = (∏ j ∈ Finset.range n, F j)*J (q n) := ih
        _ = (∏ j ∈ Finset.range n, F j)*(F n*J (q (n+1))) := by
          congr 1
          simpa only [F, J, hqStep] using cosineLaplace_ratio_step (hq n) t
        _ = _ := by rw [Finset.prod_range_succ, mul_assoc]
  have hEuler := tendsto_coefficientGammaProduct (a := 1+p/2) (s := 0) (t := t)
    (by linarith) le_rfl
  have hEuler' : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, F j) atTop
      (𝓝 (coefficientGammaTransform (1+p/2) 0 t).re) := by
    apply hEuler.congr
    intro n
    apply Finset.prod_congr rfl
    intro j _
    dsimp [F,q]
    push_cast
    rw [zero_pow (by decide), zero_add, add_zero, ← pow_two,
      show p+2*((j:ℝ)+1) = 2*(1+p/2+j) by ring, mul_pow]
    norm_num
    field_simp [(by positivity : 0 < 1+p/2+(j:ℝ)).ne']
  have hGrowth : Tendsto q atTop atTop := by
    refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [(tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) ((R-p)/2)] with n hn
    dsimp [q]
    linarith
  have hL := hEuler'.mul ((tendsto_cosineLaplace_ratio t).comp hGrowth)
  rw [mul_one] at hL
  exact tendsto_nhds_unique tendsto_const_nhds (hL.congr fun n => (hJ n).symm)

end SineBetaMom

end
