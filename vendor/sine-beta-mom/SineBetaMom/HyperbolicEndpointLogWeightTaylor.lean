module

public import SineBetaMom.HyperbolicEndpointLogWeightStep
import SineBetaMom.SpecialYAnalytic

@[expose] public section

namespace SineBetaMom

/-- Linear part of the normalized radius change. -/
noncomputable def hyperbolicEndpointStepRadiusLinear (u a b : ℝ) : ℝ :=
  (-2*u*a+2*b)/(1+u^2)

/-- Quadratic part of the normalized radius change. -/
noncomputable def hyperbolicEndpointStepRadiusQuadratic (u a b : ℝ) : ℝ :=
  (a^2+b^2)/(1+u^2)

                                                                      
                   
noncomputable def hyperbolicEndpointStepLogPolynomial (δ u a b : ℝ) : ℝ :=
  let l := hyperbolicEndpointStepRadiusLinear u a b
  let z := hyperbolicEndpointStepRadiusQuadratic u a b
  (2*δ+1)*(b-b^2/2) - (δ+1)*(l+z-l^2/2)

private theorem abs_hyperbolicEndpointStepRadiusLinear_le (u a b : ℝ) :
    |hyperbolicEndpointStepRadiusLinear u a b| ≤ 2*(|a|+|b|) := by
  have hR : 0 < 1+u^2 := by positivity
  have hU : |u| ≤ 1+u^2 := by nlinarith [sq_nonneg (|u|-1), sq_abs u]
  have hR1 : (1:ℝ) ≤ 1+u^2 := le_add_of_nonneg_right (sq_nonneg u)
  unfold hyperbolicEndpointStepRadiusLinear
  rw [abs_div, abs_of_pos hR]
  apply (div_le_iff₀ hR).2
  calc
    _ ≤ |-2*u*a|+|2*b| := abs_add_le _ _
    _ = 2*|u| * |a|+2*|b| := by rw [abs_mul, abs_mul, abs_mul]; norm_num
    _ ≤ 2*(1+u^2) * |a|+2*(1+u^2) * |b| := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by positivity)) (abs_nonneg _)
      · have h := mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ (2:ℝ))
        simp only [mul_one] at h
        exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := by ring

private theorem hyperbolicEndpointStepRadiusQuadratic_le (u a b : ℝ) :
    0 ≤ hyperbolicEndpointStepRadiusQuadratic u a b ∧
      hyperbolicEndpointStepRadiusQuadratic u a b ≤ (|a|+|b|)^2 := by
  have hR : 0 < 1+u^2 := by positivity
  unfold hyperbolicEndpointStepRadiusQuadratic
  constructor
  · positivity
  · have hSum : a^2+b^2 ≤ (|a|+|b|)^2 := by
      rw [add_sq, sq_abs, sq_abs]
      nlinarith only [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    apply (div_le_iff₀ hR).2
    exact hSum.trans (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg u)))

/-- A cubic remainder with a constant independent of the current point,
including arbitrarily large normalized horizontal endpoint distance. -/
theorem abs_hyperbolicEndpointStepLogRatio_sub_polynomial_le {a b : ℝ}
    (hSmall : |a|+|b| ≤ 1/8) (δ u : ℝ) :
    |hyperbolicEndpointStepLogRatio δ u a b - hyperbolicEndpointStepLogPolynomial δ u a b| ≤
      (2*|2*δ+1| + 57*|δ+1|) * (|a|+|b|)^3 := by
  let s := |a|+|b|
  let l := hyperbolicEndpointStepRadiusLinear u a b
  let z := hyperbolicEndpointStepRadiusQuadratic u a b
  let r := l+z
  have hs : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hs1 : s ≤ 1 := hSmall.trans (by norm_num)
  have hsCube : 0 ≤ s^3 := pow_nonneg hs _
  have hL : |l| ≤ 2*s := abs_hyperbolicEndpointStepRadiusLinear_le u a b
  obtain ⟨hZ0, hZ⟩ : 0 ≤ z ∧ z ≤ s^2 := hyperbolicEndpointStepRadiusQuadratic_le u a b
  have hZs : z ≤ s := hZ.trans (by nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs1)])
  have hRle : |r| ≤ 3*s := by
    calc
      _ ≤ |l|+|z| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hZ0]; linarith
  have hB : |b| ≤ s := le_add_of_nonneg_left (abs_nonneg a)
  have hb : 0 < 1+b := by linarith [neg_abs_le b]
  have hBHalf : |b| ≤ 1/2 := by linarith
  have hRHalf : |r| ≤ 1/2 := by linarith
  have hQuad : |(l^2-r^2)/2| ≤ 3*s^3 := by
    have hPair : |2*l+z| ≤ 5*s := by
      calc
        _ ≤ |2*l|+|z| := abs_add_le _ _
        _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)), abs_of_nonneg hZ0]; linarith
    rw [show (l^2-r^2)/2 = -(z*(2*l+z))/2 by dsimp only [r]; ring,
      abs_div, abs_neg, abs_mul, abs_of_nonneg hZ0, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    calc
      _ ≤ s^2*(5*s)/2 := div_le_div_of_nonneg_right
        (mul_le_mul hZ hPair (abs_nonneg _) (sq_nonneg _)) (by norm_num)
      _ ≤ _ := by nlinarith only [hsCube]
  have hLogR : |Real.log (1+r)-(l+z-l^2/2)| ≤ 57*s^3 := by
    rw [show Real.log (1+r)-(l+z-l^2/2) =
      (Real.log (1+r)-r+r^2/2)+(l^2-r^2)/2 by dsimp only [r]; ring]
    have hPow : |r|^3 ≤ (3*s)^3 := pow_le_pow_left₀ (abs_nonneg _) hRle _
    calc
      _ ≤ |Real.log (1+r)-r+r^2/2|+|(l^2-r^2)/2| := abs_add_le _ _
      _ ≤ 2*|r|^3+3*s^3 := add_le_add (abs_log_one_add_remainder_le hRHalf) hQuad
      _ ≤ _ := by nlinarith only [hPow]
  have hLogB : |Real.log (1+b)-(b-b^2/2)| ≤ 2*s^3 := by
    rw [show Real.log (1+b)-(b-b^2/2) = Real.log (1+b)-b+b^2/2 by ring]
    exact (abs_log_one_add_remainder_le hBHalf).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hB _) (by positivity))
  have hRatio : hyperbolicEndpointStepRadiusSq u a b/(1+u^2) = 1+r := by
    unfold hyperbolicEndpointStepRadiusSq r l z hyperbolicEndpointStepRadiusLinear
      hyperbolicEndpointStepRadiusQuadratic
    have hPos : 0 < 1+u^2 := by positivity
    field_simp [hPos.ne']
    ring
  rw [hyperbolicEndpointStepLogRatio_eq_log_div δ u a hb, hRatio]
  change |((2*δ+1)*Real.log (1+b)-(δ+1)*Real.log (1+r)) -
    ((2*δ+1)*(b-b^2/2)-(δ+1)*(l+z-l^2/2))| ≤ _
  rw [show ((2*δ+1)*Real.log (1+b)-(δ+1)*Real.log (1+r)) -
    ((2*δ+1)*(b-b^2/2)-(δ+1)*(l+z-l^2/2)) =
    (2*δ+1)*(Real.log (1+b)-(b-b^2/2))-(δ+1)*(Real.log (1+r)-(l+z-l^2/2)) by ring]
  calc
    _ ≤ |(2*δ+1)*(Real.log (1+b)-(b-b^2/2))|+
      |(δ+1)*(Real.log (1+r)-(l+z-l^2/2))| := abs_sub _ _
    _ ≤ |2*δ+1| * (2*s^3) + |δ+1| * (57*s^3) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hLogB (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hLogR (abs_nonneg _))
    _ = _ := by ring

end SineBetaMom

end
