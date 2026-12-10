module

public import SineBetaMom.HyperbolicConditionedGeneratorDoob
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace SineBetaMom

/-- Horizontal log-weight slope in the unit Brownian coefficient. -/
noncomputable def hyperbolicEndpointThetaX (q δ x y : ℝ) : ℝ :=
  y * hyperbolicEndpointLogSlopeX q δ x y

/-- Vertical log-weight slope in the unit Brownian coefficient. -/
noncomputable def hyperbolicEndpointThetaY (q δ x y : ℝ) : ℝ :=
  y * hyperbolicEndpointLogSlopeY q δ x y

theorem hasDerivAt_log_hyperbolicEndpointWeight_x {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => Real.log (hyperbolicEndpointWeight q δ u y))
      (hyperbolicEndpointLogSlopeX q δ x y) x := by
  have hPos := hyperbolicEndpointWeight_pos q δ x hy
  exact ((hasDerivAt_hyperbolicEndpointWeight_x hy).log hPos.ne').congr_deriv
    (mul_div_cancel_left₀ _ hPos.ne')

theorem hasDerivAt_log_hyperbolicEndpointWeight_y {q δ x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => Real.log (hyperbolicEndpointWeight q δ x u))
      (hyperbolicEndpointLogSlopeY q δ x y) y := by
  have hPos := hyperbolicEndpointWeight_pos q δ x hy
  exact ((hasDerivAt_hyperbolicEndpointWeight_y hy).log hPos.ne').congr_deriv
    (mul_div_cancel_left₀ _ hPos.ne')

/-- `y ∇ log h_q` decomposes as `(0,δ)` plus a vector of length `|δ+1|`. -/
theorem hyperbolicEndpointTheta_eq {q δ x y : ℝ} (hy : 0 < y) :
    hyperbolicEndpointThetaX q δ x y =
      (δ+1) * (2*y*(q-x)/hyperbolicEndpointRadiusSq q x y) ∧
    hyperbolicEndpointThetaY q δ x y =
      δ + (δ+1) * (((q-x)^2-y^2)/hyperbolicEndpointRadiusSq q x y) := by
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  constructor
  · unfold hyperbolicEndpointThetaX hyperbolicEndpointLogSlopeX
    ring
  · unfold hyperbolicEndpointThetaY hyperbolicEndpointLogSlopeY
    field_simp [hy.ne', hR.ne']
    unfold hyperbolicEndpointRadiusSq
    ring

/-- The Brownian drift shift from the endpoint log weight produces the
same coordinate drifts as the frozen conditioned-generator formulas. -/
theorem hyperbolicEndpointTheta_drift_eq {q δ x y : ℝ} (hy : 0 < y) :
    y * hyperbolicEndpointThetaX q δ x y = hyperbolicConditionedDriftX q δ x y ∧
      y * hyperbolicEndpointThetaY q δ x y - δ*y = hyperbolicConditionedDriftY q δ x y := by
  obtain ⟨hX, hY⟩ := hyperbolicEndpointTheta_eq (q := q) (δ := δ) (x := x) hy
  rw [hX, hY]
  unfold hyperbolicConditionedDriftX hyperbolicConditionedDriftY
  constructor <;> ring

private theorem hyperbolicEndpoint_direction_sq {q x y : ℝ} (hy : 0 < y) :
    (2*y*(q-x)/hyperbolicEndpointRadiusSq q x y)^2 +
      (((q-x)^2-y^2)/hyperbolicEndpointRadiusSq q x y)^2 = 1 := by
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  field_simp [hR.ne']
  unfold hyperbolicEndpointRadiusSq
  ring

/-- Exact Euclidean square of the shift, written in terms of the vertical
shift. This is the compensator identity for the log-weight increment. -/
theorem hyperbolicEndpointTheta_sq_sum_eq {q δ x y : ℝ} (hy : 0 < y) :
    hyperbolicEndpointThetaX q δ x y ^2 + hyperbolicEndpointThetaY q δ x y ^2 =
      2*δ+1 + 2*δ*hyperbolicEndpointThetaY q δ x y := by
  obtain ⟨hX, hY⟩ := hyperbolicEndpointTheta_eq (q := q) (δ := δ) (x := x) hy
  rw [hX,hY]
  let A := 2*y*(q-x)/hyperbolicEndpointRadiusSq q x y
  let B := ((q-x)^2-y^2)/hyperbolicEndpointRadiusSq q x y
  have hUnit : A^2+B^2=1 := hyperbolicEndpoint_direction_sq hy
  change ((δ+1)*A)^2 + (δ+(δ+1)*B)^2 = 2*δ+1+2*δ*(δ+(δ+1)*B)
  calc
    _ = (δ+1)^2*(A^2+B^2) + δ^2 + 2*δ*(δ+1)*B := by ring
    _ = _ := by rw [hUnit]; ring

/-- A uniform Euclidean bound on the Brownian drift shift. It is
independent of both the endpoint and the current upper-half-plane state. -/
theorem hyperbolicEndpointTheta_sq_sum_le {q δ x y : ℝ} (hy : 0 < y) :
    hyperbolicEndpointThetaX q δ x y ^2 + hyperbolicEndpointThetaY q δ x y ^2 ≤
      (|δ| + |δ+1|)^2 := by
  let A := 2*y*(q-x)/hyperbolicEndpointRadiusSq q x y
  let B := ((q-x)^2-y^2)/hyperbolicEndpointRadiusSq q x y
  have hUnit : A^2+B^2=1 := hyperbolicEndpoint_direction_sq hy
  have hB : |B| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg A, sq_nonneg B]
  have hCross : 2*δ*(δ+1)*B ≤ 2*|δ| * |δ+1| := by
    calc
      _ ≤ |2*δ*(δ+1)*B| := le_abs_self _
      _ = 2*|δ| * |δ+1| * |B| := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ))]
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*|δ| * |δ+1|)
  obtain ⟨hX, hY⟩ := hyperbolicEndpointTheta_eq (q := q) (δ := δ) (x := x) hy
  rw [hX,hY]
  change ((δ+1)*A)^2+(δ+(δ+1)*B)^2 ≤ _
  calc
    _ = (δ+1)^2*(A^2+B^2)+δ^2+2*δ*(δ+1)*B := by ring
    _ ≤ (δ+1)^2+δ^2+2*|δ| * |δ+1| := by rw [hUnit,mul_one]; exact add_le_add_right hCross _
    _ = _ := by rw [add_sq (|δ|) (|δ+1|), sq_abs, sq_abs]; ring

theorem hyperbolicEndpointTheta_euclidean_le {q δ x y : ℝ} (hy : 0 < y) :
    Real.sqrt (hyperbolicEndpointThetaX q δ x y ^2 + hyperbolicEndpointThetaY q δ x y ^2) ≤
      |δ| + |δ+1| := by
  rw [Real.sqrt_le_left (by positivity)]
  exact hyperbolicEndpointTheta_sq_sum_le hy

/-- At zero tilt the Euclidean square is exactly one. -/
theorem hyperbolicEndpointTheta_sq_sum_zero_tilt {q x y : ℝ} (hy : 0 < y) :
    hyperbolicEndpointThetaX q 0 x y ^2 + hyperbolicEndpointThetaY q 0 x y ^2 = 1 := by
  simpa using hyperbolicEndpointTheta_sq_sum_eq (q := q) (δ := 0) (x := x) hy

end SineBetaMom

end
