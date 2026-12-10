module

public import SineBetaMom.HyperbolicEndpointLogWeight

@[expose] public section

namespace SineBetaMom

                                                                          
                                 
def hyperbolicEndpointStepRadiusSq (u a b : ℝ) : ℝ :=
  (u-a)^2+(1+b)^2

theorem hyperbolicEndpointStepRadiusSq_pos (u a : ℝ) {b : ℝ} (hb : 0 < 1+b) :
    0 < hyperbolicEndpointStepRadiusSq u a b := by
  unfold hyperbolicEndpointStepRadiusSq
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hb)

                                                                    
                                           
noncomputable def hyperbolicEndpointStepLogRatio (δ u a b : ℝ) : ℝ :=
  (2*δ+1)*Real.log (1+b) -
    (δ+1)*(Real.log (hyperbolicEndpointStepRadiusSq u a b)-Real.log (1+u^2))

private theorem log_hyperbolicEndpointWeight {q δ x y : ℝ} (hy : 0 < y) :
    Real.log (hyperbolicEndpointWeight q δ x y) =
      (2*δ+1)*Real.log y - (δ+1)*Real.log (hyperbolicEndpointRadiusSq q x y) := by
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  unfold hyperbolicEndpointWeight
  rw [Real.log_div (Real.rpow_pos_of_pos hy _).ne' (Real.rpow_pos_of_pos hR _).ne',
    Real.log_rpow hy, Real.log_rpow hR]

/-- Exact multiplicative likelihood increment for a positive-height step. -/
theorem log_hyperbolicEndpointWeight_step {q δ x y a b : ℝ} (hy : 0 < y) (hb : 0 < 1+b) :
    Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*(1+b)) /
      hyperbolicEndpointWeight q δ x y) =
      hyperbolicEndpointStepLogRatio δ ((q-x)/y) a b := by
  let u := (q-x)/y
  have hY := mul_pos hy hb
  have hBase : hyperbolicEndpointRadiusSq q x y = y^2*(1+u^2) := by
    unfold hyperbolicEndpointRadiusSq u
    field_simp
    ring
  have hStep : hyperbolicEndpointRadiusSq q (x+y*a) (y*(1+b)) =
      y^2*hyperbolicEndpointStepRadiusSq u a b := by
    unfold hyperbolicEndpointRadiusSq hyperbolicEndpointStepRadiusSq u
    field_simp
    ring
  have hLogBase : Real.log (hyperbolicEndpointRadiusSq q x y) = Real.log (y^2) + Real.log (1+u^2) := by
    rw [hBase, Real.log_mul (pow_ne_zero _ hy.ne') (by positivity)]
  have hLogStep : Real.log (hyperbolicEndpointRadiusSq q (x+y*a) (y*(1+b))) =
      Real.log (y^2) + Real.log (hyperbolicEndpointStepRadiusSq u a b) := by
    rw [hStep, Real.log_mul (pow_ne_zero _ hy.ne') (hyperbolicEndpointStepRadiusSq_pos u a hb).ne']
  rw [Real.log_div (hyperbolicEndpointWeight_pos q δ (x+y*a) hY).ne'
    (hyperbolicEndpointWeight_pos q δ x hy).ne', log_hyperbolicEndpointWeight hY,
    log_hyperbolicEndpointWeight hy, Real.log_mul hy.ne' hb.ne', hLogBase, hLogStep]
  change _ = hyperbolicEndpointStepLogRatio δ u a b
  unfold hyperbolicEndpointStepLogRatio
  ring

/-- The radius term can equivalently be written as a single logarithm of a
ratio, whose two real arguments are strictly positive. -/
theorem hyperbolicEndpointStepLogRatio_eq_log_div (δ u a : ℝ) {b : ℝ} (hb : 0 < 1+b) :
    hyperbolicEndpointStepLogRatio δ u a b =
      (2*δ+1)*Real.log (1+b) - (δ+1)*Real.log (hyperbolicEndpointStepRadiusSq u a b/(1+u^2)) := by
  unfold hyperbolicEndpointStepLogRatio
  rw [Real.log_div (hyperbolicEndpointStepRadiusSq_pos u a hb).ne' (by positivity)]

/-- Form of the same increment when the vertical step is measured in log
height, as in the explicit Brownian reference. -/
theorem log_hyperbolicEndpointWeight_step_exp {q δ x y : ℝ} (hy : 0 < y) (a b : ℝ) :
    Real.log (hyperbolicEndpointWeight q δ (x+y*a) (y*Real.exp b) /
      hyperbolicEndpointWeight q δ x y) =
      (2*δ+1)*b - (δ+1)*Real.log
        ((((q-x)/y-a)^2+Real.exp (2*b))/(1+((q-x)/y)^2)) := by
  have hExp : 1+(Real.exp b-1) = Real.exp b := by ring
  have hb : 0 < 1+(Real.exp b-1) := by rw [hExp]; exact Real.exp_pos b
  have h := log_hyperbolicEndpointWeight_step (q := q) (δ := δ) (x := x) (a := a) hy hb
  rw [hyperbolicEndpointStepLogRatio_eq_log_div δ _ a hb] at h
  simpa only [hyperbolicEndpointStepRadiusSq, hExp, Real.log_exp, ← Real.exp_nat_mul, Nat.cast_ofNat] using h

end SineBetaMom

end
