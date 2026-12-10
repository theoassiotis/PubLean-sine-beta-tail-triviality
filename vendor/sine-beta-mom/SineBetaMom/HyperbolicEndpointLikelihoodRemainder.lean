module

public import SineBetaMom.HyperbolicEndpointLikelihoodStep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

namespace SineBetaMom

private theorem abs_mul_le_square_abs_add (a b : ℝ) : |a*b| ≤ (|a|+|b|)^2 := by
  rw [abs_mul, pow_two]
  exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) (by positivity)

private theorem abs_brownianQuadraticFeature_zero_le (i : Fin 3) (a v : ℝ) :
    |brownianQuadraticFeature i 0 (a,v)| ≤ (|a|+|v|)^2 := by
  fin_cases i
  · change |a^2-0| ≤ _
    rw [sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) _
  · exact abs_mul_le_square_abs_add a v
  · change |v^2-0| ≤ _
    rw [sub_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) _

/-- The logarithmic Taylor error has a cubic envelope on the whole
displacement plane. The small-displacement estimate provides the local
bound; the global log-slope bound controls its complement. -/
theorem exists_abs_hyperbolicEndpointLogWeight_global_remainder (δ : ℝ) :
    ∃ R > 0, ∀ (q x y a v : ℝ), 0 < y →
      |Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp v) /
        hyperbolicEndpointWeight q δ x y) -
          hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| ≤ R*(|a|+|v|)^3 := by
  let M := hyperbolicEndpointLikelihoodCoeffBound δ
  let R₀ := (35/2)*|2*δ+1| + 464*|δ+1| + |δ|
  let R := R₀ + 600*M
  have hM : 0 < M := hyperbolicEndpointLikelihoodCoeffBound_pos δ
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  refine ⟨R, by dsimp only [R]; positivity, ?_⟩
  intro q x y a v hy
  let s := |a|+|v|
  have hs : 0 ≤ s := by dsimp [s]; positivity
  by_cases hSmall : s ≤ 1/16
  · apply (abs_log_hyperbolicEndpointWeight_step_exp_sub_polynomial_le hy hSmall).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    change R₀ ≤ R
    exact le_add_of_nonneg_right (by positivity)
  have hS : 1/16 ≤ s := (lt_of_not_ge hSmall).le
  have hC : |δ|+|δ+1| ≤ M := by
    dsimp [M, hyperbolicEndpointLikelihoodCoeffBound]
    linarith [abs_nonneg δ, abs_nonneg (δ+1)]
  have hStep := abs_log_hyperbolicEndpointWeight_step_exp_le (q := q) (δ := δ) (x := x) hy a v
  have hPoly : |hyperbolicEndpointStepLogHeightPolynomial q δ x y a v| ≤ M*s+3*M*s^2 := by
    rw [hyperbolicEndpointStepLogHeightPolynomial_eq_sum]
    have hθ := abs_hyperbolicEndpointTheta_le (q := q) (δ := δ) (x := x) hy
    have hL : |hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*v| ≤ M*s := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ M*|a|+M*|v| := add_le_add
          (mul_le_mul_of_nonneg_right (hθ.1.trans hC) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hθ.2.trans hC) (abs_nonneg _))
        _ = _ := by unfold s; ring
    have hQ : |∑ i : Fin 3, hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y i *
          brownianQuadraticFeature i 0 (a,v)| ≤ 3*M*s^2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin 3, M*s^2 := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_hyperbolicEndpointLikelihoodQuadraticCoeff_le hy i)
            (abs_brownianQuadraticFeature_zero_le i a v) (abs_nonneg _) hM.le
        _ = _ := by simp [mul_assoc]
    exact (abs_add_le _ _).trans (add_le_add hL hQ)
  have hs2 : s^2 ≤ 16*s^3 := by
    nlinarith only [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hS)]
  have hs1 : s ≤ 256*s^3 := by
    have h := mul_le_mul_of_nonneg_right hS hs
    nlinarith only [h, hs2]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ M*s+(M*s+3*M*s^2) := add_le_add
      (hStep.trans (mul_le_mul_of_nonneg_right hC hs)) hPoly
    _ ≤ 600*M*s^3 := by
      have h1 := mul_le_mul_of_nonneg_left hs1 hM.le
      have h2 := mul_le_mul_of_nonneg_left hs2 hM.le
      nlinarith only [h1, h2, mul_nonneg hM.le (pow_nonneg hs 3)]
    _ ≤ R*s^3 := mul_le_mul_of_nonneg_right (by dsimp only [R]; linarith) (by positivity)

/-- Perturbing the horizontal and log-height displacements affects the
quadratic terms by a bilinear error plus a square error. -/
theorem abs_brownianQuadraticFeature_zero_add_sub_le (i : Fin 3) (w v e d : ℝ) :
    |brownianQuadraticFeature i 0 (w+e,v+d)-brownianQuadraticFeature i 0 (w,v)| ≤
      (2*(|w|+|v|)+(|e|+|d|))*(|e|+|d|) := by
  let S := |w|+|v|
  let E := |e|+|d|
  have hw : |w| ≤ S := le_add_of_nonneg_right (abs_nonneg _)
  have hv : |v| ≤ S := le_add_of_nonneg_left (abs_nonneg _)
  have he : |e| ≤ E := le_add_of_nonneg_right (abs_nonneg _)
  have hd : |d| ≤ E := le_add_of_nonneg_left (abs_nonneg _)
  have hS : 0 ≤ S := (abs_nonneg _).trans hw
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  have hSq (x r : ℝ) (hx : |x| ≤ S) (hr : |r| ≤ E) :
      |(x+r)^2-x^2| ≤ (2*S+E)*E := by
    rw [show (x+r)^2-x^2 = (2*x+r)*r by ring, abs_mul]
    have hT : |2*x+r| ≤ 2*S+E := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num)) hr
    exact mul_le_mul hT hr (abs_nonneg _) (by positivity)
  fin_cases i
  · change |(w+e)^2-0-(w^2-0)| ≤ _
    rw [sub_zero, sub_zero]
    exact hSq w e hw he
  · change |(w+e)*(v+d)-w*v| ≤ (2*S+E)*E
    rw [show (w+e)*(v+d)-w*v = w*d+e*v+e*d by ring]
    refine (abs_add_le _ _).trans ?_
    have hM₁ : |w*d| ≤ S*E := by
      rw [abs_mul]
      exact mul_le_mul hw hd (abs_nonneg _) hS
    have hM₂ : |e*v| ≤ S*E := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul hv he (abs_nonneg _) hS
    have hM₃ : |e*d| ≤ E*E := by
      rw [abs_mul]
      exact mul_le_mul he hd (abs_nonneg _) hE
    have hM₁₂ := (abs_add_le (w*d) (e*v)).trans (add_le_add hM₁ hM₂)
    linarith only [hM₁₂, hM₃]
  · change |(v+d)^2-0-(v^2-0)| ≤ _
    rw [sub_zero, sub_zero]
    exact hSq v d hv hd

end SineBetaMom

end
