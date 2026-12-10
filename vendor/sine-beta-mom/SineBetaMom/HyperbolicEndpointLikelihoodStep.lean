module

public import SineBetaMom.HyperbolicEndpointLogWeightGlobal
public import SineBetaMom.BrownianQuadraticMeshMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

namespace SineBetaMom

/-- The three coefficients of the log likelihood in log-height coordinates. -/
noncomputable def hyperbolicEndpointLikelihoodQuadraticCoeff (q δ x y : ℝ) (i : Fin 3) : ℝ :=
  let u := (q-x)/y
  ![hyperbolicEndpointStepQuadraticDiagonal δ u,
    hyperbolicEndpointStepQuadraticCross δ u,
    (hyperbolicEndpointThetaY q δ x y-(2*δ+1))/2 -
      hyperbolicEndpointStepQuadraticDiagonal δ u] i

noncomputable def hyperbolicEndpointLikelihoodCoeffBound (δ : ℝ) : ℝ :=
  4 * (1 + |δ| + |δ+1|)

theorem hyperbolicEndpointLikelihoodCoeffBound_pos (δ : ℝ) :
    0 < hyperbolicEndpointLikelihoodCoeffBound δ := by
  unfold hyperbolicEndpointLikelihoodCoeffBound
  positivity

theorem abs_hyperbolicEndpointTheta_le {q δ x y : ℝ} (hy : 0 < y) :
    |hyperbolicEndpointThetaX q δ x y| ≤ |δ|+|δ+1| ∧
      |hyperbolicEndpointThetaY q δ x y| ≤ |δ|+|δ+1| := by
  have h := hyperbolicEndpointTheta_euclidean_le (q := q) (δ := δ) (x := x) hy
  exact ⟨(Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans h,
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans h⟩

theorem abs_hyperbolicEndpointLikelihoodQuadraticCoeff_le {q δ x y : ℝ} (hy : 0 < y)
    (i : Fin 3) : |hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y i| ≤
      hyperbolicEndpointLikelihoodCoeffBound δ := by
  let u := (q-x)/y
  let C := hyperbolicEndpointStepQuadraticDiagonal δ u
  let D := hyperbolicEndpointStepQuadraticCross δ u
  let θ := hyperbolicEndpointThetaY q δ x y
  have hC : |C| ≤ |δ+1| := abs_hyperbolicEndpointStepQuadraticDiagonal_le δ u
  have hD : |D| ≤ 4*|δ+1| := abs_hyperbolicEndpointStepQuadraticCross_le δ u
  have hθ : |θ| ≤ |δ|+|δ+1| := (abs_hyperbolicEndpointTheta_le hy).2
  have htilt : |2*δ+1| ≤ 2*|δ|+1 := by
    simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one]
      using abs_add_le (2*δ) 1
  unfold hyperbolicEndpointLikelihoodCoeffBound
  fin_cases i
  · change |C| ≤ _
    linarith [abs_nonneg δ, abs_nonneg (δ+1)]
  · change |D| ≤ _
    linarith [abs_nonneg δ]
  · change |(θ-(2*δ+1))/2-C| ≤ _
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub θ (2*δ+1), abs_nonneg δ, abs_nonneg (δ+1)]

theorem hyperbolicEndpointStepLogHeightPolynomial_eq_sum {q δ x y : ℝ} (a v : ℝ) :
    hyperbolicEndpointStepLogHeightPolynomial q δ x y a v =
      hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*v +
        ∑ i : Fin 3, hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y i *
          brownianQuadraticFeature i 0 (a,v) := by
  simp only [Fin.sum_univ_three]
  unfold hyperbolicEndpointStepLogHeightPolynomial
  change _ = hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*v +
    (hyperbolicEndpointStepQuadraticDiagonal δ ((q-x)/y)*(a^2-0) +
      hyperbolicEndpointStepQuadraticCross δ ((q-x)/y)*(a*v) +
      ((hyperbolicEndpointThetaY q δ x y-(2*δ+1))/2 -
        hyperbolicEndpointStepQuadraticDiagonal δ ((q-x)/y))*(v^2-0))
  ring

/-- The unperturbed linear term and compensator use the actual Brownian
coordinates, with the three centered quadratic terms on the same grid. -/
theorem hyperbolicEndpointStepLogHeightPolynomial_split {q δ x y : ℝ} (hy : 0 < y)
    (w v dt e : ℝ) :
    let c := δ+1/2
    let θx := hyperbolicEndpointThetaX q δ x y
    let θy := hyperbolicEndpointThetaY q δ x y
    let K := hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y
    hyperbolicEndpointStepLogHeightPolynomial q δ x y (w+e) (v-c*dt) =
      (θx*w+θy*v-(θx^2+θy^2)*dt/2) + θx*e +
      (∑ i : Fin 3, K i * brownianQuadraticFeature i dt (w,v)) +
      (∑ i : Fin 3, K i * (brownianQuadraticFeature i 0 (w+e,v-c*dt) -
        brownianQuadraticFeature i 0 (w,v))) := by
  dsimp only
  rw [hyperbolicEndpointStepLogHeightPolynomial_eq_sum, hyperbolicEndpointTheta_sq_sum_eq hy]
  simp only [Fin.sum_univ_three]
  let A := hyperbolicEndpointThetaX q δ x y
  let B := hyperbolicEndpointThetaY q δ x y
  let C := hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y 0
  let D := hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y 1
  let E := hyperbolicEndpointLikelihoodQuadraticCoeff q δ x y 2
  let v' := v-(δ+1/2)*dt
  change A*(w+e)+B*v'+(C*((w+e)^2-0)+D*((w+e)*v')+E*(v'^2-0)) =
    A*w+B*v-(2*δ+1+2*δ*B)*dt/2 + A*e +
      (C*(w^2-dt)+D*(w*v)+E*(v^2-dt)) +
      (C*((w+e)^2-0-(w^2-0))+D*((w+e)*v'-w*v)+E*(v'^2-0-(v^2-0)))
  have hCE : C+E = (B-(2*δ+1))/2 := by
    change hyperbolicEndpointStepQuadraticDiagonal δ ((q-x)/y) +
      ((B-(2*δ+1))/2 - hyperbolicEndpointStepQuadraticDiagonal δ ((q-x)/y)) = _
    ring
  have hE : E = (B-(2*δ+1))/2 - C := by linarith only [hCE]
  rw [hE]
  dsimp only [v']
  ring

end SineBetaMom

end
