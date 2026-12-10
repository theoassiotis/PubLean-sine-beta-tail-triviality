module

public import SineBetaDLR.PeriodicStieltjes
public import SineBetaDLR.FiniteBoundaryBackground

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- The log-sinc correction to the line row, anchored at zero. -/
def dlrPeriodicCorrection (n x y : ℝ) : ℝ :=
  periodicErrorPotential n (x-y) - periodicErrorPotential n (-y)

/-- A single curvature bound on the three-quarter period used by a local
test against all points of the centered finite cell. -/
def dlrPeriodicCurvatureBound (n : ℝ) : ℝ :=
  17 * periodicErrorKernelBound / n^2

theorem dlrPeriodicCurvatureBound_nonneg (n : ℝ) :
    0 ≤ dlrPeriodicCurvatureBound n := by
  unfold dlrPeriodicCurvatureBound
  positivity [periodicErrorKernelBound_pos]

theorem differentiableAt_dlrPeriodicErrorDeriv {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    DifferentiableAt ℝ (deriv (periodicErrorPotential n)) t := by
  have h := (contDiffAt_periodicErrorPotential hn ht).derivWithin (m := 1) (by simp)
  exact h.differentiableAt (by norm_num)

private theorem hasDerivAt_periodicError {n t : ℝ} (hn : 0 < n) (ht : |t| < n) :
    HasDerivAt (periodicErrorPotential n) (deriv (periodicErrorPotential n) t) t :=
  ((contDiffAt_periodicErrorPotential hn ht).differentiableAt (by simp)).hasDerivAt

theorem abs_deriv2_periodicError_le_curvatureBound {n t : ℝ} (hn : 0 < n)
    (ht : |t| ≤ 3*n/4) :
    |deriv (deriv (periodicErrorPotential n)) t| ≤ dlrPeriodicCurvatureBound n := by
  have ht' : |t| < n := ht.trans_lt (by linarith)
  obtain ⟨h₀, hB⟩ := periodicErrorKernel_bounds hn ht'
  rw [deriv2_periodicErrorPotential_on_period hn ht', abs_neg, abs_of_nonneg h₀]
  apply hB.trans
  have hGap : n/4 ≤ n-|t| := by linarith
  have hn₄ : 0 < n/4 := by positivity
  have hInv : 1/(n-|t|)^2 ≤ 16/n^2 := by
    calc
      _ ≤ 1 / (n/4)^2 := one_div_le_one_div_of_le (sq_pos_of_pos hn₄)
        ((sq_le_sq₀ hn₄.le (hn₄.le.trans hGap)).mpr hGap)
      _ = _ := by ring
  calc
    _ ≤ periodicErrorKernelBound * (1/n^2 + 16/n^2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hInv) periodicErrorKernelBound_pos.le
    _ = _ := by unfold dlrPeriodicCurvatureBound; ring

/-- The derivative of the smooth extension is Lipschitz at scale n⁻² on
the entire centered region used in the finite DLR comparison. -/
theorem abs_periodicErrorDeriv_sub_le {n u v : ℝ} (hn : 0 < n)
    (hu : |u| ≤ 3*n/4) (hv : |v| ≤ 3*n/4) :
    |deriv (periodicErrorPotential n) u - deriv (periodicErrorPotential n) v| ≤
      dlrPeriodicCurvatureBound n * |u-v| := by
  let K := Icc (-(3*n/4)) (3*n/4)
  have hk (t : ℝ) (ht : t ∈ K) : |t| < n := (abs_le.mpr ht).trans_lt (by linarith)
  have hD (t : ℝ) (ht : t ∈ K) : HasDerivWithinAt (deriv (periodicErrorPotential n))
      (deriv (deriv (periodicErrorPotential n)) t) K t :=
    (differentiableAt_dlrPeriodicErrorDeriv hn (hk t ht)).hasDerivAt.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (fun t ht => by rw [Real.norm_eq_abs]; exact abs_deriv2_periodicError_le_curvatureBound hn (abs_le.mpr ht))
    (convex_Icc (-(3*n/4)) (3*n/4)) (abs_le.mp hv) (abs_le.mp hu)
  simpa only [Real.norm_eq_abs] using h

theorem periodicErrorDeriv_odd (n t : ℝ) :
    deriv (periodicErrorPotential n) (-t) = -deriv (periodicErrorPotential n) t := by
  have hEven : (fun u => periodicErrorPotential n (-u)) = periodicErrorPotential n :=
    funext (periodicErrorPotential_neg n)
  have h := deriv_comp_neg (periodicErrorPotential n) t
  rw [hEven] at h
  linarith

theorem periodicErrorDeriv_zero (n : ℝ) : deriv (periodicErrorPotential n) 0 = 0 := by
  have h := periodicErrorDeriv_odd n 0
  rw [neg_zero] at h
  linarith

theorem abs_periodicErrorDeriv_le {n u : ℝ} (hn : 0 < n) (hu : |u| ≤ 3*n/4) :
    |deriv (periodicErrorPotential n) u| ≤ dlrPeriodicCurvatureBound n * |u| := by
  simpa only [periodicErrorDeriv_zero, sub_zero] using
    abs_periodicErrorDeriv_sub_le hn hu (u := u) (v := 0)
      (by rw [abs_zero]; positivity)

private theorem abs_sub_le_three_quarter {n B x y : ℝ}
    (_hB : 0 ≤ B) (hsize : 4*B ≤ n) (hx : |x| ≤ B) (hy : |y| ≤ n/2) :
    |x-y| ≤ 3*n/4 := (abs_sub _ _).trans (by linarith)

theorem hasDerivAt_dlrPeriodicCorrection {n B x y : ℝ} (hn : 0 < n)
    (hB : 0 ≤ B) (hsize : 4*B ≤ n) (hx : |x| ≤ B) (hy : |y| ≤ n/2) :
    HasDerivAt (dlrPeriodicCorrection n x)
      (deriv (periodicErrorPotential n) (-y) - deriv (periodicErrorPotential n) (x-y)) y := by
  have hxy := (abs_sub_le_three_quarter hB hsize hx hy).trans_lt (show 3*n/4 < n by linarith)
  have hny : |-y| < n := by rw [abs_neg]; exact hy.trans_lt (by linarith)
  have h₁ := (hasDerivAt_periodicError hn hxy).comp y ((hasDerivAt_id y).const_sub x)
  have h₂ := (hasDerivAt_periodicError hn hny).comp y (hasDerivAt_id y).neg
  convert h₁.sub h₂ using 1
  · rfl
  · simp only [mul_neg, mul_one]
    ring

/-- The derivative of the anchored correction in the exterior coordinate
gains a complete factor n⁻² from the local change in the first coordinate. -/
theorem abs_dlrPeriodicCorrection_deriv_le {n B x y : ℝ} (hn : 0 < n)
    (hB : 0 ≤ B) (hsize : 4*B ≤ n) (hx : |x| ≤ B) (hy : |y| ≤ n/2) :
    |deriv (periodicErrorPotential n) (-y) - deriv (periodicErrorPotential n) (x-y)| ≤
      dlrPeriodicCurvatureBound n * B := by
  have hny : |-y| ≤ 3*n/4 := by rw [abs_neg]; linarith
  have h := abs_periodicErrorDeriv_sub_le hn
    (abs_sub_le_three_quarter hB hsize hx hy) hny
  rw [show x-y - -y = x by ring, abs_sub_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx (dlrPeriodicCurvatureBound_nonneg n))

/-- After subtracting its odd linearization, every row in the whole cell has
a uniform quadratic error. This will control the Lebesgue background. -/
theorem abs_dlrPeriodicCorrection_sub_linear_le {n B x y : ℝ} (hn : 0 < n)
    (hB : 0 ≤ B) (hsize : 4*B ≤ n) (hx : |x| ≤ B) (hy : |y| ≤ n/2) :
    |dlrPeriodicCorrection n x y - x * deriv (periodicErrorPotential n) (-y)| ≤
      dlrPeriodicCurvatureBound n * B^2 := by
  let D := deriv (periodicErrorPotential n) (-y)
  let f := fun u : ℝ => periodicErrorPotential n (u-y) - u*D
  let K := Icc (-B) B
  have hF (u : ℝ) (hu : u ∈ K) :
      HasDerivWithinAt f (deriv (periodicErrorPotential n) (u-y)-D) K u := by
    have h := (abs_sub_le_three_quarter hB hsize (abs_le.mpr hu) hy).trans_lt
      (show 3*n/4 < n by linarith)
    have hh := (hasDerivAt_periodicError hn h).comp u ((hasDerivAt_id u).sub_const y)
    convert (hh.sub ((hasDerivAt_id u).mul_const D)).hasDerivWithinAt (s := K) using 1
    · rfl
    · simp only [mul_one, one_mul]
  have hb (u : ℝ) (hu : u ∈ K) :
      ‖deriv (periodicErrorPotential n) (u-y)-D‖ ≤ dlrPeriodicCurvatureBound n * B := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_dlrPeriodicCorrection_deriv_le hn hB hsize (abs_le.mpr hu) hy
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hb (convex_Icc (-B) B)
    (show 0 ∈ K from ⟨by linarith, hB⟩) (abs_le.mp hx)
  simp only [f, Real.norm_eq_abs, sub_zero, zero_sub, zero_mul] at he
  have hEqu : periodicErrorPotential n (x-y) - x * D - periodicErrorPotential n (-y) =
      dlrPeriodicCorrection n x y - x*D := by unfold dlrPeriodicCorrection; ring
  rw [hEqu] at he
  exact he.trans (by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg (dlrPeriodicCurvatureBound_nonneg n) hB))

/-- On the window itself, the anchored error has quadratic smallness,
without using the odd-linear cancellation across the full exterior. -/
theorem abs_dlrPeriodicCorrection_le_inner {n B x y : ℝ} (hn : 0 < n)
    (hB : 0 ≤ B) (hsize : 4*B ≤ n) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |dlrPeriodicCorrection n x y| ≤ 2 * dlrPeriodicCurvatureBound n * B^2 := by
  have he := abs_dlrPeriodicCorrection_sub_linear_le hn hB hsize hx (hy.trans (by linarith))
  have hd : |deriv (periodicErrorPotential n) (-y)| ≤ dlrPeriodicCurvatureBound n * B := by
    have hy' : |-y| ≤ 3*n/4 := by rw [abs_neg]; linarith
    exact (abs_periodicErrorDeriv_le hn hy').trans
      (by rw [abs_neg]; exact mul_le_mul_of_nonneg_left hy (dlrPeriodicCurvatureBound_nonneg n))
  let q := x * deriv (periodicErrorPotential n) (-y)
  have hq : |q| ≤ dlrPeriodicCurvatureBound n * B^2 := by
    rw [show q = x * deriv (periodicErrorPotential n) (-y) from rfl, abs_mul]
    calc
      _ ≤ B * (dlrPeriodicCurvatureBound n * B) :=
        mul_le_mul hx hd (abs_nonneg _) hB
      _ = _ := by ring
  calc
    _ = |(dlrPeriodicCorrection n x y-q)+q| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add he hq).trans_eq (by ring))

end

end SineBetaDLR

end
