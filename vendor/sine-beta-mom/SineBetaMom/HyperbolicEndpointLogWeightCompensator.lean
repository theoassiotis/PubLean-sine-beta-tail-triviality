module

public import SineBetaMom.HyperbolicEndpointLogWeightTaylor

@[expose] public section

namespace SineBetaMom

noncomputable def hyperbolicEndpointStepQuadraticDiagonal (δ u : ℝ) : ℝ :=
  (δ+1)*(u^2-1)/(1+u^2)^2

noncomputable def hyperbolicEndpointStepQuadraticCross (δ u : ℝ) : ℝ :=
  -4*(δ+1)*u/(1+u^2)^2

/-- In displacement coordinates, the first-order coefficients are exactly
`y ∇ log h_q` in the original state. -/
theorem hyperbolicEndpointTheta_eq_normalized {q δ x y : ℝ} (hy : 0 < y) :
    let u := (q-x)/y
    hyperbolicEndpointThetaX q δ x y = 2*(δ+1)*u/(1+u^2) ∧
      hyperbolicEndpointThetaY q δ x y = 2*δ+1-2*(δ+1)/(1+u^2) := by
  dsimp only
  have hR : 0 < hyperbolicEndpointRadiusSq q x y := hyperbolicEndpointRadiusSq_pos q x hy
  have hN : 0 < 1+((q-x)/y)^2 := by positivity
  constructor
  · unfold hyperbolicEndpointThetaX hyperbolicEndpointLogSlopeX
    field_simp [hy.ne', hR.ne', hN.ne']
    unfold hyperbolicEndpointRadiusSq
    ring
  · unfold hyperbolicEndpointThetaY hyperbolicEndpointLogSlopeY
    field_simp [hy.ne', hR.ne', hN.ne']
    unfold hyperbolicEndpointRadiusSq
    ring

/-- The diagonal second-order terms split into a traceless part and
`-(2δ+1)b²/2`. The cross term has the source sign. -/
theorem hyperbolicEndpointStepLogPolynomial_eq {q δ x y : ℝ} (hy : 0 < y) (a b : ℝ) :
    let u := (q-x)/y
    hyperbolicEndpointStepLogPolynomial δ u a b =
      hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*b +
        hyperbolicEndpointStepQuadraticDiagonal δ u*(a^2-b^2) +
        hyperbolicEndpointStepQuadraticCross δ u*a*b - (2*δ+1)*b^2/2 := by
  let u := (q-x)/y
  have hN : 0 < 1+u^2 := by positivity
  obtain ⟨hX,hY⟩ := hyperbolicEndpointTheta_eq_normalized (q := q) (δ := δ) (x := x) hy
  change hyperbolicEndpointStepLogPolynomial δ u a b = _
  rw [hX,hY]
  unfold hyperbolicEndpointStepLogPolynomial hyperbolicEndpointStepRadiusLinear hyperbolicEndpointStepRadiusQuadratic
    hyperbolicEndpointStepQuadraticDiagonal hyperbolicEndpointStepQuadraticCross
  change (2*δ+1)*(b-b^2/2)-(δ+1)*((-2*u*a+2*b)/(1+u^2)+(a^2+b^2)/(1+u^2)-
    ((-2*u*a+2*b)/(1+u^2))^2/2) = _
  change _ = 2*(δ+1)*u/(1+u^2)*a+(2*δ+1-2*(δ+1)/(1+u^2))*b +
    (δ+1)*(u^2-1)/(1+u^2)^2*(a^2-b^2)+(-4*(δ+1)*u/(1+u^2)^2)*a*b-(2*δ+1)*b^2/2
  field_simp [hN.ne']
  ring

/-- Exact compensation for the additive-height Euler step with vertical
noise increment `v` and original vertical drift `-δ`. -/
theorem hyperbolicEndpointStepLogPolynomial_euler_compensator {q δ x y : ℝ} (hy : 0 < y)
    (a v dt : ℝ) :
    let u := (q-x)/y
    let b := v-δ*dt
    hyperbolicEndpointStepLogPolynomial δ u a b =
      hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*v -
        (hyperbolicEndpointThetaX q δ x y ^2+hyperbolicEndpointThetaY q δ x y ^2)*dt/2 +
        hyperbolicEndpointStepQuadraticDiagonal δ u*(a^2-b^2) +
        hyperbolicEndpointStepQuadraticCross δ u*a*b - (2*δ+1)*(b^2-dt)/2 := by
  dsimp only
  rw [hyperbolicEndpointStepLogPolynomial_eq hy, hyperbolicEndpointTheta_sq_sum_eq hy]
  ring

/-- Second-order polynomial of the log likelihood when the vertical
step is the increment in log height, rather than additive height. -/
noncomputable def hyperbolicEndpointStepLogHeightPolynomial (q δ x y a v : ℝ) : ℝ :=
  let u := (q-x)/y
  hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*v +
    hyperbolicEndpointStepQuadraticDiagonal δ u*(a^2-v^2) +
    hyperbolicEndpointStepQuadraticCross δ u*a*v + (hyperbolicEndpointThetaY q δ x y-(2*δ+1))*v^2/2

/-- The exact log-height drift uses `c=δ+1/2`. The corresponding Gaussian
quadratic compensation is still `-‖θ‖² dt/2`. -/
theorem hyperbolicEndpointStepLogHeightPolynomial_compensator {q δ x y : ℝ} (hy : 0 < y)
    (a v dt : ℝ) :
    let u := (q-x)/y
    let b := v-(δ+1/2)*dt
    hyperbolicEndpointStepLogHeightPolynomial q δ x y a b =
      hyperbolicEndpointThetaX q δ x y*a + hyperbolicEndpointThetaY q δ x y*v -
        (hyperbolicEndpointThetaX q δ x y ^2+hyperbolicEndpointThetaY q δ x y ^2)*dt/2 +
        hyperbolicEndpointStepQuadraticDiagonal δ u*(a^2-b^2) +
        hyperbolicEndpointStepQuadraticCross δ u*a*b +
          (hyperbolicEndpointThetaY q δ x y-(2*δ+1))*(b^2-dt)/2 := by
  dsimp only [hyperbolicEndpointStepLogHeightPolynomial]
  rw [hyperbolicEndpointTheta_sq_sum_eq hy]
  ring

end SineBetaMom

end
