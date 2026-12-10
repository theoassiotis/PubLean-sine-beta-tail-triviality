module

public import SineBetaDLR.CyclicGapCurvature
public import SineBetaDLR.CanonicalDLR
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

open Set Filter
open scoped Classical Topology

namespace SineBetaDLR
noncomputable section

/-- The scalar periodic error from Section 5.2. The real-log convention gives
zero at `0` and at the two endpoints of the period. -/
def periodicErrorPotential (n t : ℝ) : ℝ :=
  Real.log |Real.sin ((Real.pi / n)*t) / ((Real.pi / n)*t)|

/-- The scalar curvature error, with its removable value prescribed at zero
and zero assigned at the two endpoints. -/
def periodicErrorKernel (n t : ℝ) : ℝ :=
  if t = 0 then Real.pi ^ 2/(3 * n ^ 2)
  else if |t| = n then 0
  else cyclicGapCurvature n t - 1 / t ^ 2

@[simp] theorem periodicErrorPotential_zero (n : ℝ) : periodicErrorPotential n 0 = 0 := by
  simp [periodicErrorPotential]

@[simp] theorem periodicErrorPotential_neg (n t : ℝ) :
    periodicErrorPotential n (-t) = periodicErrorPotential n t := by
  simp [periodicErrorPotential, Real.sin_neg]

@[simp] theorem periodicErrorKernel_zero (n : ℝ) :
    periodicErrorKernel n 0 = Real.pi ^ 2/(3 * n ^ 2) := by simp [periodicErrorKernel]

@[simp] theorem periodicErrorKernel_neg (n t : ℝ) :
    periodicErrorKernel n (-t) = periodicErrorKernel n t := by
  simp only [periodicErrorKernel, neg_eq_zero, abs_neg, cyclicGapCurvature, mul_neg,
    Real.sin_neg, neg_sq]

@[simp] theorem periodicErrorPotential_period {n : ℝ} (hn : 0 < n) :
    periodicErrorPotential n n = 0 := by
  rw [periodicErrorPotential, div_mul_cancel₀ _ hn.ne', Real.sin_pi]
  simp

@[simp] theorem periodicErrorPotential_neg_period {n : ℝ} (hn : 0 < n) :
    periodicErrorPotential n (-n) = 0 := by
  rw [periodicErrorPotential_neg, periodicErrorPotential_period hn]

@[simp] theorem periodicErrorKernel_period {n : ℝ} (hn : 0 < n) :
    periodicErrorKernel n n = 0 := by simp [periodicErrorKernel, hn.ne', abs_of_pos hn]

@[simp] theorem periodicErrorKernel_neg_period {n : ℝ} (hn : 0 < n) :
    periodicErrorKernel n (-n) = 0 := by rw [periodicErrorKernel_neg, periodicErrorKernel_period hn]

private def sincCurvature (x : ℝ) : ℝ := 1 / (Real.sin x) ^ 2 - 1 / x ^ 2

private theorem sincCurvature_nonneg {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    0 ≤ sincCurvature x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [sincCurvature, sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hx.1) (sq_pos_of_pos hs)]
  simpa only [one_mul] using (Real.sin_sq_le_sq (x := x))

private theorem sincCurvature_le_two {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) (hx1 : x ≤ 1) :
    sincCurvature x ≤ 2 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hu := Real.sin_le hx.1.le
  have hl := Real.sin_ge_sub_cube hx.1.le
  have hcube : x ^ 3 ≤ x := by
    have hsq : x ^ 2 ≤ 1 := by
      have he := (sq_le_sq₀ hx.1.le (by norm_num : (0 : ℝ) ≤ 1)).mpr hx1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hx.1.le]
  have hhalf : x / 2 ≤ Real.sin x := by linarith
  have hsq : x ^ 2/4 ≤ (Real.sin x)^2 := by
    have he := (sq_le_sq₀ (by linarith : 0 ≤ x / 2) hs.le).mpr hhalf
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
  have hdef : x ^ 2-(Real.sin x)^2 ≤ x ^ 4/3 := by
    have he := mul_le_mul (show x-Real.sin x ≤ x ^ 3/6 by linarith)
      (show x+Real.sin x ≤ 2*x by linarith) (by linarith : 0 ≤ x+Real.sin x)
      (div_nonneg (pow_nonneg hx.1.le 3) (by norm_num))
    nlinarith
  rw [sincCurvature, div_sub_div _ _ (ne_of_gt (sq_pos_of_pos hs))
    (ne_of_gt (sq_pos_of_pos hx.1))]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hx.1))).mpr
  nlinarith

private theorem sincCurvature_le_four {x : ℝ} (hx : x ∈ Ioo 0 Real.pi)
    (hxhalf : x ≤ Real.pi / 2) : sincCurvature x ≤ 4 := by
  by_cases hx1 : x ≤ 1
  · exact (sincCurvature_le_two hx hx1).trans (by norm_num)
  have hlow := Real.mul_le_sin hx.1.le hxhalf
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hbase : 2/Real.pi ≤ Real.sin x := by
    have hp : 0 < 2/Real.pi := div_pos (by norm_num) Real.pi_pos
    nlinarith
  have htwo : 2 ≤ Real.pi * Real.sin x := by
    have he := (div_le_iff₀ Real.pi_pos).mp hbase
    nlinarith
  have hsq : 4 ≤ Real.pi ^ 2*(Real.sin x)^2 := by
    have he := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ Real.pi*Real.sin x)).mpr htwo
    nlinarith
  have hinv : 1 / (Real.sin x) ^ 2 ≤ Real.pi ^ 2/4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    nlinarith
  have hpi : Real.pi ^ 2 < 16 := by
    have he := (sq_lt_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4)).mpr Real.pi_lt_four
    nlinarith
  dsimp [sincCurvature]
  have ht : 0 ≤ 1 / x ^ 2 := by positivity
  linarith

private theorem sincCurvature_le_boundary {x : ℝ} (hx : x ∈ Ioo 0 Real.pi)
    (hxhalf : Real.pi / 2 ≤ x) :
    sincCurvature x ≤ Real.pi ^ 2/(4*(Real.pi - x)^2) := by
  have hd : 0 < Real.pi - x := sub_pos.mpr hx.2
  have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hl := Real.mul_le_sin hd.le (by linarith : Real.pi - x ≤ Real.pi / 2)
  rw [Real.sin_pi_sub] at hl
  have htwo : 2*(Real.pi - x) ≤ Real.pi*Real.sin x := by
    have he := (div_le_iff₀ Real.pi_pos).mp
      (show (2*(Real.pi - x))/Real.pi ≤ Real.sin x by convert hl using 1; ring)
    nlinarith
  have hsq : 4*(Real.pi - x)^2 ≤ Real.pi ^ 2*(Real.sin x)^2 := by
    have he := (sq_le_sq₀ (by positivity : 0 ≤ 2*(Real.pi - x))
      (by positivity : 0 ≤ Real.pi*Real.sin x)).mpr htwo
    nlinarith
  have hinv : 1 / (Real.sin x) ^ 2 ≤ Real.pi ^ 2/(4*(Real.pi - x)^2) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hs) (by positivity : 0 < 4*(Real.pi - x)^2)).mpr
    nlinarith
  exact (sub_le_self _ (by positivity : 0 ≤ 1 / x ^ 2)).trans hinv

private theorem periodicErrorKernel_eq_scaled {n t : ℝ} (hn : 0 < n)
    (ht : t ∈ Ioo 0 n) :
    periodicErrorKernel n t = (Real.pi / n)^2 * sincCurvature ((Real.pi / n)*t) := by
  have hs := cyclicGap_sin_pos hn ht
  rw [periodicErrorKernel, ite_eq_right ht.1.ne', ite_eq_right
    (by rw [abs_of_pos ht.1]; exact ht.2.ne)]
  dsimp [cyclicGapCurvature, sincCurvature]
  field_simp [hn.ne', ht.1.ne', Real.pi_ne_zero, hs.ne']

/-- An explicit universal constant for equation (36). -/
def periodicErrorKernelBound : ℝ := 4 * Real.pi ^ 2+1

theorem periodicErrorKernelBound_pos : 0 < periodicErrorKernelBound := by
  dsimp [periodicErrorKernelBound]
  positivity

private theorem periodicErrorKernel_bounds_of_pos {n t : ℝ} (hn : 0 < n)
    (ht : t ∈ Ioo 0 n) :
    0 ≤ periodicErrorKernel n t ∧ periodicErrorKernel n t ≤
      periodicErrorKernelBound * (1 / n ^ 2 + 1 / (n - t) ^ 2) := by
  have hc : 0 < Real.pi / n := div_pos Real.pi_pos hn
  have hx : (Real.pi / n)*t ∈ Ioo 0 Real.pi := by
    refine ⟨mul_pos hc ht.1, ?_⟩
    calc
      _ < (Real.pi / n)*n := mul_lt_mul_of_pos_left ht.2 hc
      _ = _ := div_mul_cancel₀ _ hn.ne'
  rw [periodicErrorKernel_eq_scaled hn ht]
  refine ⟨mul_nonneg (sq_nonneg _) (sincCurvature_nonneg hx), ?_⟩
  by_cases hh : (Real.pi / n)*t ≤ Real.pi / 2
  · calc
      _ ≤ (Real.pi / n)^2*4 := mul_le_mul_of_nonneg_left (sincCurvature_le_four hx hh) (sq_nonneg _)
      _ = (4 * Real.pi ^ 2)/n^2 := by ring
      _ ≤ periodicErrorKernelBound/n^2 :=
        div_le_div_of_nonneg_right (by dsimp [periodicErrorKernelBound]; linarith) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_add, mul_one_div, mul_one_div]
        exact le_add_of_nonneg_right (div_nonneg periodicErrorKernelBound_pos.le (sq_nonneg _))
  · have hd : n - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    calc
      _ ≤ (Real.pi / n)^2*(Real.pi ^ 2/(4*(Real.pi-(Real.pi / n)*t)^2)) :=
        mul_le_mul_of_nonneg_left (sincCurvature_le_boundary hx (not_le.mp hh).le) (sq_nonneg _)
      _ = (Real.pi ^ 2/4)/(n - t)^2 := by
        have he : Real.pi-(Real.pi / n)*t = (Real.pi / n)*(n - t) := by field_simp
        rw [he]
        field_simp [hn.ne', Real.pi_ne_zero, hd]
      _ ≤ periodicErrorKernelBound/(n - t)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        dsimp [periodicErrorKernelBound]
        nlinarith [sq_nonneg Real.pi]
      _ ≤ _ := by
        rw [mul_add, mul_one_div, mul_one_div]
        exact le_add_of_nonneg_left (div_nonneg periodicErrorKernelBound_pos.le (sq_nonneg _))

@[simp] theorem periodicErrorKernel_abs (n t : ℝ) :
    periodicErrorKernel n |t| = periodicErrorKernel n t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, periodicErrorKernel_neg]

/-- Equation (36), uniformly throughout the open period, including the
prescribed removable value at zero. -/
theorem periodicErrorKernel_bounds {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    0 ≤ periodicErrorKernel n t ∧ periodicErrorKernel n t ≤
      periodicErrorKernelBound * (1 / n ^ 2 + 1 / (n - |t|) ^ 2) := by
  by_cases ht0 : t = 0
  · subst t
    rw [periodicErrorKernel_zero, abs_zero, sub_zero]
    refine ⟨by positivity, ?_⟩
    calc
      Real.pi ^ 2/(3 * n ^ 2) = (Real.pi ^ 2/3)/n^2 := by ring
      _ ≤ (2*periodicErrorKernelBound)/n^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        dsimp [periodicErrorKernelBound]
        nlinarith [sq_nonneg Real.pi]
      _ = _ := by ring
  · have he := periodicErrorKernel_bounds_of_pos hn ⟨abs_pos.mpr ht0, ht⟩
    simpa only [periodicErrorKernel_abs] using he

private theorem periodic_sin_ne_zero {n t : ℝ} (hn : 0 < n) (ht0 : t ≠ 0) (ht : |t| < n) :
    Real.sin ((Real.pi / n)*t) ≠ 0 := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have he := cyclicGap_sin_pos hn (r := -t) ⟨neg_pos.mpr hneg,
      by simpa only [abs_of_neg hneg] using ht⟩
    rw [mul_neg, Real.sin_neg] at he
    linarith
  · exact (cyclicGap_sin_pos hn ⟨hpos, by simpa only [abs_of_pos hpos] using ht⟩).ne'

/-- The exact line-kernel/periodic-error identity in Section 5.2. -/
theorem logKernel_sub_periodicErrorPotential {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    logKernel t - periodicErrorPotential n t =
      -Real.log |(n / Real.pi)*Real.sin ((Real.pi / n)*t)| := by
  by_cases ht0 : t = 0
  · simp [ht0, logKernel, periodicErrorPotential]
  have hs := periodic_sin_ne_zero hn ht0 ht
  have hc : Real.pi / n ≠ 0 := div_ne_zero Real.pi_ne_zero hn.ne'
  have hci : n / Real.pi ≠ 0 := div_ne_zero hn.ne' Real.pi_ne_zero
  simp only [logKernel, periodicErrorPotential, Real.log_abs]
  rw [Real.log_div hs (mul_ne_zero hc ht0), Real.log_mul hc ht0,
    Real.log_mul hci hs, Real.log_div Real.pi_ne_zero hn.ne',
    Real.log_div hn.ne' Real.pi_ne_zero]
  ring

def periodicErrorPotentialDeriv (n t : ℝ) : ℝ :=
  (Real.pi / n)*Real.cos ((Real.pi / n)*t)/Real.sin ((Real.pi / n)*t) - 1/t

/-- First derivative of the periodic error away from its removable point and
period endpoints. -/
theorem hasDerivAt_periodicErrorPotential {n t : ℝ} (hn : 0 < n)
    (ht0 : t ≠ 0) (ht : |t| < n) :
    HasDerivAt (periodicErrorPotential n) (periodicErrorPotentialDeriv n t) t := by
  have hs := periodic_sin_ne_zero hn ht0 ht
  have hc : Real.pi / n ≠ 0 := div_ne_zero Real.pi_ne_zero hn.ne'
  have ha := (hasDerivAt_id t).const_mul (Real.pi / n)
  have hsin := (Real.hasDerivAt_sin ((Real.pi / n)*t)).comp t ha
  have hd := (hsin.div ha (mul_ne_zero hc ht0)).log (div_ne_zero hs (mul_ne_zero hc ht0))
  convert hd using 1
  · ext u
    simp only [periodicErrorPotential, Real.log_abs, Function.comp_apply, Pi.div_apply, id_eq]
  · dsimp [periodicErrorPotentialDeriv]
    simp only [mul_one]
    have hs' : Real.sin (Real.pi * t*n⁻¹) ≠ 0 := by
      convert hs using 1
      congr 1
      ring
    have hs'' : Real.sin (Real.pi * t / n) ≠ 0 := by
      convert hs using 1
      congr 1
      ring
    field_simp [hn.ne', ht0, Real.pi_ne_zero, hs, hs', hs'']

/-- The curvature-error identity away from zero. -/
theorem hasDerivAt_periodicErrorPotentialDeriv {n t : ℝ} (hn : 0 < n)
    (ht0 : t ≠ 0) (ht : |t| < n) :
    HasDerivAt (periodicErrorPotentialDeriv n) (-periodicErrorKernel n t) t := by
  have hs := periodic_sin_ne_zero hn ht0 ht
  have ha := (hasDerivAt_id t).const_mul (Real.pi / n)
  have hsin := (Real.hasDerivAt_sin ((Real.pi / n)*t)).comp t ha
  have hcos := ((Real.hasDerivAt_cos ((Real.pi / n)*t)).comp t ha).const_mul (Real.pi / n)
  have hq : HasDerivAt
      (fun u : ℝ => (Real.pi / n)*Real.cos ((Real.pi / n)*u)/Real.sin ((Real.pi / n)*u))
      (-cyclicGapCurvature n t) t := by
    convert hcos.div hsin hs using 1
    · ext u
      simp only [Function.comp_apply, Pi.div_apply]
    · dsimp [cyclicGapCurvature]
      simp only [mul_one]
      rw [← neg_div]
      congr 1
      have he := congrArg (fun z : ℝ => (Real.pi / n)^2*z)
        (Real.sin_sq_add_cos_sq ((Real.pi / n)*t))
      nlinarith
  convert hq.sub (hasDerivAt_inv ht0) using 1
  · ext u
    simp only [periodicErrorPotentialDeriv, one_div, Pi.sub_apply]
  · rw [periodicErrorKernel, ite_eq_right ht0, ite_eq_right (ne_of_lt ht)]
    simp only [one_div]
    ring

/-- The actual iterated derivative equals `-k_n` on the punctured open period. -/
theorem deriv2_periodicErrorPotential {n t : ℝ} (hn : 0 < n)
    (ht0 : t ≠ 0) (ht : |t| < n) :
    deriv (deriv (periodicErrorPotential n)) t = -periodicErrorKernel n t := by
  have hne : ∀ᶠ u : ℝ in 𝓝 t, u ≠ 0 := isOpen_compl_singleton.mem_nhds ht0
  have hi : ∀ᶠ u : ℝ in 𝓝 t, |u| < n :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have he : deriv (periodicErrorPotential n) =ᶠ[𝓝 t] periodicErrorPotentialDeriv n := by
    filter_upwards [hne, hi] with u hu0 hu
    exact (hasDerivAt_periodicErrorPotential hn hu0 hu).deriv
  rw [he.deriv_eq]
  exact (hasDerivAt_periodicErrorPotentialDeriv hn ht0 ht).deriv

private theorem analytic_sinc (t : ℝ) : AnalyticAt ℝ Real.sinc t := by
  rw [Real.sinc_eq_dslope]
  exact Real.analyticAt_sin.dslope 0

private theorem sinc_zero_derivatives : deriv Real.sinc 0 = 0 ∧ deriv (deriv Real.sinc) 0 = -(1 / 3 : ℝ) := by
  let f := Real.sinc
  let f' := deriv f
  let f'' := deriv f'
  have hd (t : ℝ) : HasDerivAt f (f' t) t := (analytic_sinc t).differentiableAt.hasDerivAt
  have hd' (t : ℝ) : HasDerivAt f' (f'' t) t := (analytic_sinc t).deriv.differentiableAt.hasDerivAt
  have hd'' (t : ℝ) : HasDerivAt f'' (deriv f'' t) t :=
    (analytic_sinc t).deriv.deriv.differentiableAt.hasDerivAt
  have hmul : (fun t : ℝ => t * f t) = Real.sin := by
    ext t
    by_cases ht : t = 0
    · simp [ht]
    · dsimp [f]
      rw [Real.sinc_of_ne_zero ht]
      field_simp
  have hfirst : (fun t : ℝ => f t + t * f' t) = Real.cos := by
    ext t
    have hp : HasDerivAt (fun u : ℝ => u * f u) (f t + t * f' t) t := by
      convert (hasDerivAt_id t).mul (hd t) using 1
      · ext u
        simp only [Pi.mul_apply, id_eq]
      · simp
    have he := hp.deriv
    rw [hmul, Real.deriv_sin] at he
    exact he.symm
  have hsecond : (fun t : ℝ => 2 * f' t + t * f'' t) = (fun t => -Real.sin t) := by
    ext t
    have hp : HasDerivAt (fun u : ℝ => f u+u * f' u) (2 * f' t + t * f'' t) t := by
      convert (hd t).add ((hasDerivAt_id t).mul (hd' t)) using 1
      · ext u
        simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      · simp only [one_mul, id_eq]
        ring
    have he := hp.deriv
    rw [hfirst, Real.deriv_cos] at he
    exact he.symm
  have hz := congrFun hsecond 0
  have hzero : f' 0 = 0 := by simpa using hz
  have hp : HasDerivAt (fun u : ℝ => 2 * f' u+u * f'' u) (3 * f'' 0) 0 := by
    convert ((hd' 0).const_mul 2).add ((hasDerivAt_id (0 : ℝ)).mul (hd'' 0)) using 1
    · ext u
      simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    · simp
      ring
  rw [hsecond] at hp
  have hn : HasDerivAt (fun t : ℝ => -Real.sin t) (-1) 0 := by
    convert (Real.hasDerivAt_sin 0).neg using 1
    norm_num
  have he := hp.unique hn
  exact ⟨hzero, by change f'' 0 = -(1 / 3 : ℝ); linarith⟩

/-- Writing the error through sinc makes its removable value explicit. -/
theorem periodicErrorPotential_eq_log_sinc (n t : ℝ) :
    periodicErrorPotential n t = Real.log (Real.sinc ((Real.pi / n)*t)) := by
  by_cases h : (Real.pi / n)*t = 0
  · simp [periodicErrorPotential, h]
  · rw [Real.sinc_of_ne_zero h]
    exact Real.log_abs _

private def periodicSincDerivative (n t : ℝ) : ℝ :=
  (Real.pi / n)*deriv Real.sinc ((Real.pi / n)*t)/Real.sinc ((Real.pi / n)*t)

private theorem hasDerivAt_periodicErrorPotential_sinc (n t : ℝ)
    (ht : Real.sinc ((Real.pi / n)*t) ≠ 0) :
    HasDerivAt (periodicErrorPotential n) (periodicSincDerivative n t) t := by
  have ha := (hasDerivAt_id t).const_mul (Real.pi / n)
  have hf := ((analytic_sinc ((Real.pi / n)*t)).differentiableAt.hasDerivAt).comp t ha
  have hd := hf.log ht
  convert hd using 1
  · ext u
    simp only [periodicErrorPotential_eq_log_sinc, Function.comp_apply]
  · dsimp [periodicSincDerivative]
    ring

private theorem analytic_periodicSincDerivative (n t : ℝ)
    (ht : Real.sinc ((Real.pi / n)*t) ≠ 0) :
    AnalyticAt ℝ (periodicSincDerivative n) t := by
  have ha : AnalyticAt ℝ (fun u : ℝ => (Real.pi / n)*u) t := by fun_prop
  have hf := (analytic_sinc ((Real.pi / n)*t)).comp ha
  have hd := (analytic_sinc ((Real.pi / n)*t)).deriv.comp ha
  exact (analyticAt_const.mul hd).div hf ht

private theorem deriv2_periodicErrorPotential_eq_sinc (n t : ℝ)
    (ht : Real.sinc ((Real.pi / n)*t) ≠ 0) :
    deriv (deriv (periodicErrorPotential n)) t = deriv (periodicSincDerivative n) t := by
  have hc : Continuous (fun u : ℝ => Real.sinc ((Real.pi / n)*u)) := by fun_prop
  have hevent : ∀ᶠ u : ℝ in 𝓝 t, Real.sinc ((Real.pi / n)*u) ≠ 0 :=
    (isOpen_ne.preimage hc).mem_nhds ht
  have he : deriv (periodicErrorPotential n) =ᶠ[𝓝 t] periodicSincDerivative n := by
    filter_upwards [hevent] with u hu
    exact (hasDerivAt_periodicErrorPotential_sinc n u hu).deriv
  exact he.deriv_eq

private theorem hasDerivAt_periodicSincDerivative_zero (n : ℝ) :
    HasDerivAt (periodicSincDerivative n) (-periodicErrorKernel n 0) 0 := by
  have hz := sinc_zero_derivatives
  have hf : HasDerivAt Real.sinc 0 0 :=
    ((analytic_sinc 0).differentiableAt.hasDerivAt).congr_deriv hz.1
  have hd : HasDerivAt (deriv Real.sinc) (-(1 / 3 : ℝ)) 0 :=
    ((analytic_sinc 0).deriv.differentiableAt.hasDerivAt).congr_deriv hz.2
  have ha : HasDerivAt (fun u : ℝ => (Real.pi / n)*u) (Real.pi / n) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / n)
  have hf' : HasDerivAt Real.sinc 0 ((Real.pi / n)*(0 : ℝ)) := by simpa only [mul_zero] using hf
  have hd' : HasDerivAt (deriv Real.sinc) (-(1 / 3 : ℝ)) ((Real.pi / n)*(0 : ℝ)) := by
    simpa only [mul_zero] using hd
  have he := ((hd'.comp 0 ha).const_mul (Real.pi / n)).div (hf'.comp 0 ha) (by simp)
  convert he using 1
  · ext u
    simp only [periodicSincDerivative, Function.comp_apply, Pi.div_apply]
  · rw [periodicErrorKernel_zero]
    simp only [Function.comp_apply, mul_zero, Real.sinc_zero, hz.1, zero_mul, mul_one, one_pow, div_one, sub_zero]
    ring

/-- The second derivative at the removable point has exactly the prescribed
value `-π²/(3n²)`. -/
theorem deriv2_periodicErrorPotential_zero (n : ℝ) :
    deriv (deriv (periodicErrorPotential n)) 0 = -periodicErrorKernel n 0 := by
  rw [deriv2_periodicErrorPotential_eq_sinc n 0 (by simp)]
  exact (hasDerivAt_periodicSincDerivative_zero n).deriv

/-- The curvature-error identity holds throughout the open period, including
its removable point. -/
theorem deriv2_periodicErrorPotential_on_period {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    deriv (deriv (periodicErrorPotential n)) t = -periodicErrorKernel n t := by
  by_cases ht0 : t = 0
  · subst t
    exact deriv2_periodicErrorPotential_zero n
  · exact deriv2_periodicErrorPotential hn ht0 ht

private theorem periodic_sinc_pos {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    0 < Real.sinc ((Real.pi / n)*t) := by
  apply Real.sinc_pos
  rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hn)]
  calc
    _ < (Real.pi / n)*n := mul_lt_mul_of_pos_left ht (div_pos Real.pi_pos hn)
    _ = _ := div_mul_cancel₀ _ hn.ne'

/-- The prescribed value at zero is a true removable extension. -/
theorem continuousAt_periodicErrorKernel {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    ContinuousAt (periodicErrorKernel n) t := by
  have hcont := ((analytic_periodicSincDerivative n t (periodic_sinc_pos hn ht).ne').deriv).continuousAt.neg
  have hi : ∀ᶠ u : ℝ in 𝓝 t, |u| < n :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have he : periodicErrorKernel n =ᶠ[𝓝 t] (fun u => -deriv (periodicSincDerivative n) u) := by
    filter_upwards [hi] with u hu
    have h1 := deriv2_periodicErrorPotential_on_period hn hu
    have h2 := deriv2_periodicErrorPotential_eq_sinc n u (periodic_sinc_pos hn hu).ne'
    rw [h2] at h1
    linarith
  exact hcont.congr he.symm

theorem tendsto_periodicErrorKernel_zero {n : ℝ} (hn : 0 < n) :
    Tendsto (periodicErrorKernel n) (𝓝 0) (𝓝 (Real.pi ^ 2/(3 * n ^ 2))) := by
  simpa only [periodicErrorKernel_zero] using
    (continuousAt_periodicErrorKernel hn (t := 0) (by simpa using hn)).tendsto

end
end SineBetaDLR
end
