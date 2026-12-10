module

public import SineBetaMom.HyperbolicEndpointLogWeightCompensator

@[expose] public section

namespace SineBetaMom

theorem abs_hyperbolicEndpointStepQuadraticDiagonal_le (δ u : ℝ) :
    |hyperbolicEndpointStepQuadraticDiagonal δ u| ≤ |δ+1| := by
  have hR : 0 < 1+u^2 := by positivity
  have hA : |u^2-1| ≤ 1+u^2 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg u]
  have hR2 : 1+u^2 ≤ (1+u^2)^2 := by nlinarith only [sq_nonneg u, sq_nonneg (u^2)]
  unfold hyperbolicEndpointStepQuadraticDiagonal
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
  exact (div_le_iff₀ (sq_pos_of_pos hR)).mpr (mul_le_mul_of_nonneg_left (hA.trans hR2) (abs_nonneg _))

theorem abs_hyperbolicEndpointStepQuadraticCross_le (δ u : ℝ) :
    |hyperbolicEndpointStepQuadraticCross δ u| ≤ 4*|δ+1| := by
  have hR : 0 < 1+u^2 := by positivity
  have hU : |u| ≤ 1+u^2 := by nlinarith [sq_nonneg (|u|-1), sq_abs u]
  have hR2 : 1+u^2 ≤ (1+u^2)^2 := by nlinarith only [sq_nonneg u, sq_nonneg (u^2)]
  unfold hyperbolicEndpointStepQuadraticCross
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hR)]
  have hFour : |(-4:ℝ)| = 4 := by norm_num
  rw [hFour]
  exact (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    (mul_le_mul_of_nonneg_left (hU.trans hR2) (by positivity))

theorem abs_exp_logHeight_cubic {v : ℝ} (hV : |v| ≤ 1) :
    |Real.exp v-1-v-v^2/2| ≤ |v|^3 := by
  have h := Real.exp_bound hV (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hEq : Real.exp v - (1+v+v^2/2) = Real.exp v-1-v-v^2/2 := by ring
  rw [← hEq]
  exact h.trans (by nlinarith only [pow_nonneg (abs_nonneg v) 3])

/-- Uniform cubic remainder for the actual multiplicative height step.
The error is independent of the proposed endpoint and the current state. -/
theorem abs_log_hyperbolicEndpointWeight_step_exp_sub_polynomial_le {q δ x y a v : ℝ}
    (hy : 0 < y) (hSmall : |a|+|v| ≤ 1/16) :
    |Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp v) /
      hyperbolicEndpointWeight q δ x y) - hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| ≤
      ((35/2)*|2*δ+1| + 464*|δ+1| + |δ|) * (|a|+|v|)^3 := by
  let u := (q-x)/y
  let s := |a|+|v|
  let b := Real.exp v-1
  let θx := hyperbolicEndpointThetaX q δ x y
  let θy := hyperbolicEndpointThetaY q δ x y
  let A := 2*δ+1
  let m := δ+1
  let C := hyperbolicEndpointStepQuadraticDiagonal δ u
  let D := hyperbolicEndpointStepQuadraticCross δ u
  let K := 2*|A|+57*|m|
  have hs : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hVle : |v| ≤ s := le_add_of_nonneg_left (abs_nonneg a)
  have hV : |v| ≤ 1 := by linarith
  have hB : |b| ≤ 2*|v| := Real.abs_exp_sub_one_le hV
  have hBV : |b-v| ≤ s^2 :=
    (Real.abs_exp_sub_one_sub_id_le hV).trans (by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg _) hVle _)
  have hE : |b-v-v^2/2| ≤ s^3 := (abs_exp_logHeight_cubic hV).trans
    (pow_le_pow_left₀ (abs_nonneg _) hVle _)
  have hDsq : |b^2-v^2| ≤ 3*s^3 := by
    have hSum : |b+v| ≤ 3*s := (abs_add_le _ _).trans (by linarith)
    rw [show b^2-v^2=(b-v)*(b+v) by ring, abs_mul]
    calc
      _ ≤ s^2*(3*s) := mul_le_mul hBV hSum (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hCross : |a*(b-v)| ≤ s^3 := by
    rw [abs_mul]
    calc
      _ ≤ s*s^2 := mul_le_mul (le_add_of_nonneg_right (abs_nonneg v)) hBV (abs_nonneg _) hs
      _ = _ := by ring
  have hT : |θy| ≤ |δ| + |m| :=
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg θx))).trans (hyperbolicEndpointTheta_euclidean_le hy)
  have hC : |C+A/2| ≤ |m|+|A|/2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact add_le_add (abs_hyperbolicEndpointStepQuadraticDiagonal_le δ u) le_rfl
  have hD : |D| ≤ 4*|m| := abs_hyperbolicEndpointStepQuadraticCross_le δ u
  have hP : |hyperbolicEndpointStepLogPolynomial δ u a b - hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| ≤
      ((|δ|+|m|) + 3*(|m|+|A|/2) + 4*|m|)*s^3 := by
    have hEq : hyperbolicEndpointStepLogPolynomial δ u a b - hyperbolicEndpointStepLogHeightPolynomial q δ x y a v =
        θy*(b-v-v^2/2)-(C+A/2)*(b^2-v^2)+D*(a*(b-v)) := by
      rw [hyperbolicEndpointStepLogPolynomial_eq hy]
      change θx*a+θy*b+C*(a^2-b^2)+D*a*b-A*b^2/2 -
        (θx*a+θy*v+C*(a^2-v^2)+D*a*v+(θy-A)*v^2/2) = _
      ring
    rw [hEq]
    calc
      _ ≤ |θy*(b-v-v^2/2)-(C+A/2)*(b^2-v^2)|+|D*(a*(b-v))| := abs_add_le _ _
      _ ≤ |θy*(b-v-v^2/2)|+|(C+A/2)*(b^2-v^2)|+|D*(a*(b-v))| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ (|δ|+|m|)*s^3 + (|m|+|A|/2)*(3*s^3) + (4*|m|)*s^3 := by
        rw [abs_mul,abs_mul,abs_mul]
        exact add_le_add (add_le_add (mul_le_mul hT hE (abs_nonneg _) (by positivity))
          (mul_le_mul hC hDsq (abs_nonneg _) (by positivity)))
          (mul_le_mul hD hCross (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hS : |a|+|b| ≤ 2*s := by linarith [abs_nonneg a]
  have hStep : |a|+|b| ≤ 1/8 := by linarith
  have hbEq : y*(1+b) = y*Real.exp v := by dsimp only [b]; ring
  have hbPos : 0 < 1+b := by dsimp only [b]; linarith [Real.exp_pos v]
  rw [← hbEq, log_hyperbolicEndpointWeight_step hy hbPos]
  change |hyperbolicEndpointStepLogRatio δ u a b-hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| ≤ _
  have hTaylor := abs_hyperbolicEndpointStepLogRatio_sub_polynomial_le hStep δ u
  have hPowl : (|a|+|b|)^3 ≤ (2*s)^3 := pow_le_pow_left₀ (by positivity) hS _
  calc
    _ ≤ |hyperbolicEndpointStepLogRatio δ u a b-hyperbolicEndpointStepLogPolynomial δ u a b| +
      |hyperbolicEndpointStepLogPolynomial δ u a b-hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| :=
        abs_sub_le _ _ _
    _ ≤ K*(2*s)^3+((|δ|+|m|)+3*(|m|+|A|/2)+4*|m|)*s^3 :=
      add_le_add (hTaylor.trans (mul_le_mul_of_nonneg_left hPowl (by positivity : 0 ≤ K))) hP
    _ = _ := by change _ = ((35/2)*|A|+464*|m|+|δ|)*s^3; dsimp only [K]; ring

end SineBetaMom

end
