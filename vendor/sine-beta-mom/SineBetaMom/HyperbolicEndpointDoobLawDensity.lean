module

public import SineBetaMom.HyperbolicEndpointRestartAffine
public import SineBetaMom.HyperbolicConditionedGenerator

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SineBetaMom

theorem continuous_cjPearsonDensity (m : ℝ) : Continuous (cjPearsonDensity m) := by
  unfold cjPearsonDensity
  exact continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
    (fun x => Or.inl (by positivity : (1:ℝ)+x^2 ≠ 0)))

theorem cjPearsonDensity_pos_of_half_lt {m : ℝ} (hm : 1/2 < m) (q : ℝ) :
    0 < cjPearsonDensity m q := by
  rw [cjPearsonDensity_gamma_ratio hm]
  exact mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith))))
    (Real.rpow_pos_of_pos (by positivity) _)

theorem cjPearsonDensity_le_zero_value {m : ℝ} (hm : 1/2 < m) (q : ℝ) :
    cjPearsonDensity m q ≤ cjPearsonDensity m 0 := by
  rw [cjPearsonDensity_gamma_ratio hm q, cjPearsonDensity_gamma_ratio hm 0]
  apply mul_le_mul_of_nonneg_left
  · simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.one_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg q)) (by linarith)
  · exact (div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))).le

/-- The real-tilt affine Pearson normalization is the frozen generator's
endpoint weight times the original density at the origin. -/
theorem cjPearsonAffineDensity_eq_weight {δ y : ℝ} (hδ : -1/2 < δ) (q x : ℝ) (hy : 0 < y) :
    cjPearsonAffineDensity (δ+1) x y q =
      cjPearsonDensity (δ+1) 0 * hyperbolicEndpointWeight q δ x y := by
  have hm : 1/2 < δ+1 := by linarith
  have hR := hyperbolicEndpointRadiusSq_pos q x hy
  have hNorm : 1 + ((q-x)/y)^2 = hyperbolicEndpointRadiusSq q x y / y^2 := by
    unfold hyperbolicEndpointRadiusSq
    field_simp
    ring
  have hSq : ((y^2 : ℝ)^(δ+1) : ℝ) = y^(2*(δ+1)) := by
    simpa using (Real.rpow_natCast_mul hy.le 2 (δ+1)).symm
  have hExp : y^(2*δ+1) = y^(2*(δ+1))/y := by
    rw [← Real.rpow_sub_one hy.ne']
    congr 1
    ring
  unfold cjPearsonAffineDensity hyperbolicEndpointWeight
  rw [cjPearsonDensity_gamma_ratio hm ((q-x)/y), cjPearsonDensity_gamma_ratio hm 0,
    hNorm, Real.rpow_neg (div_nonneg hR.le (sq_nonneg _)), Real.div_rpow hR.le (sq_nonneg _),
    hSq, hExp]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.one_rpow, mul_one]
  have hRp : 0 < hyperbolicEndpointRadiusSq q x y ^ (δ+1) := Real.rpow_pos_of_pos hR _
  have hYp : 0 < y^(2*(δ+1)) := Real.rpow_pos_of_pos hy _
  field_simp

/-- Exact cancellation of the Pearson normalizer in the Doob density
ratio, with initial horizontal position zero and height one. -/
theorem cjPearsonAffineDensity_div_eq_weight_ratio {δ y : ℝ} (hδ : -1/2 < δ)
    (q x : ℝ) (hy : 0 < y) :
    cjPearsonAffineDensity (δ+1) x y q / cjPearsonDensity (δ+1) q =
      hyperbolicEndpointWeight q δ x y / hyperbolicEndpointWeight q δ 0 1 := by
  have hBase : cjPearsonAffineDensity (δ+1) 0 1 q = cjPearsonDensity (δ+1) q := by
    simp [cjPearsonAffineDensity]
  rw [← hBase, cjPearsonAffineDensity_eq_weight hδ q x hy,
    cjPearsonAffineDensity_eq_weight hδ q 0 zero_lt_one]
  exact mul_div_mul_left _ _ (cjPearsonDensity_pos_of_half_lt (by linarith : 1/2 < δ+1) 0).ne'

theorem measurable_cjPearsonAffineDensity_uncurry (m : ℝ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => cjPearsonAffineDensity m p.2.1 p.2.2 p.1) := by
  exact measurable_snd.snd.inv.mul ((continuous_cjPearsonDensity m).measurable.comp
    ((measurable_fst.sub measurable_snd.fst).div measurable_snd.snd))

theorem continuous_cjPearsonAffineDensity_endpoint (m x y : ℝ) :
    Continuous (cjPearsonAffineDensity m x y) :=
  ((continuous_cjPearsonDensity m).comp ((continuous_id.sub continuous_const).div_const y)).const_mul y⁻¹

theorem cjPearsonAffineDensity_pos_of_half_lt {m x y q : ℝ} (hm : 1/2 < m) (hy : 0 < y) :
    0 < cjPearsonAffineDensity m x y q :=
  mul_pos (inv_pos.2 hy) (cjPearsonDensity_pos_of_half_lt hm _)

theorem cjPearsonAffineDensity_le_inv_height {m x y q : ℝ} (hm : 1/2 < m) (hy : 0 < y) :
    cjPearsonAffineDensity m x y q ≤ y⁻¹ * cjPearsonDensity m 0 :=
  mul_le_mul_of_nonneg_left (cjPearsonDensity_le_zero_value hm _) (inv_pos.2 hy).le

end SineBetaMom

end
