module

public import CollisionNoncollision.Configuration
public import CollisionNoncollision.LogarithmicCutoff
public import CollisionNoncollision.TwoPointEstimate
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The supported first-coordinate derivative majorant `Aε` in (2.8). -/

@[expose] public section

namespace CollisionNoncollision

open Set Function
open scoped Classical ContDiff

private theorem deriv_spatialGapPair (spatialCut h : ℝ → ℝ) (x y : ℝ)
    (hSpatial : DifferentiableAt ℝ spatialCut x) (hh : DifferentiableAt ℝ h (x - y)) :
    deriv (fun t => spatialCut t * spatialCut y * h (t - y)) x =
      deriv spatialCut x * spatialCut y * h (x - y) + spatialCut x * spatialCut y * deriv h (x - y) := by
  have hshift : HasDerivAt (fun t => t - y) 1 x := (hasDerivAt_id' x).sub_const y
  have hg : HasDerivAt (fun t => h (t - y)) (deriv h (x - y)) x := by
    simpa only [Function.comp_def, mul_one] using hh.hasDerivAt.comp x hshift
  have hf := hSpatial.hasDerivAt.mul_const (spatialCut y)
  simpa only [Pi.mul_def] using (hf.mul hg).deriv

/-- The same constant controls the spatial and gap-derivative terms. The
indicator records exactly the localization needed in the correlation bounds. -/
theorem abs_deriv_logarithmicPair_le_supportedProfile {spatialCut : ℝ → ℝ} {r M D C ε : ℝ}
    (hSpatial : Differentiable ℝ spatialCut) (hs : tsupport spatialCut ⊆ window r)
    (hM : ∀ t, |spatialCut t| ≤ M) (hD : ∀ t, |deriv spatialCut t| ≤ D)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hC : 0 ≤ C)
    (hderiv : ∀ t, |deriv (logarithmicCutoff ε) t| ≤ C / (max |t| ε * |Real.log ε|))
    (x y : ℝ) :
    |deriv (fun t => spatialCut t * spatialCut y * logarithmicCutoff ε (t - y)) x| ≤
      if x ∈ window r ∧ y ∈ window r ∧ |x - y| < Real.sqrt ε then
        (D * M + M ^ 2 * C) * twoPointProfile ε |x - y| else 0 := by
  classical
  rw [deriv_spatialGapPair spatialCut (logarithmicCutoff ε) x y (hSpatial x)
    ((logarithmicCutoff_contDiff hε hε1).differentiable (by simp) (x - y))]
  have hM0 : 0 ≤ M := (abs_nonneg (spatialCut x)).trans (hM x)
  have hD0 : 0 ≤ D := (abs_nonneg (deriv spatialCut x)).trans (hD x)
  have hgap := logarithmicCutoff_mem_Icc ε (x - y)
  by_cases hin : x ∈ window r ∧ y ∈ window r ∧ |x - y| < Real.sqrt ε
  · rw [ite_eq_left hin]
    let d := |Real.log ε| * max |x - y| ε
    have hd : 0 ≤ 1 / d := div_nonneg zero_le_one
      (mul_nonneg (abs_nonneg _) (hε.le.trans (le_max_right _ _)))
    have hbound := hderiv (x - y)
    rw [mul_comm (max |x - y| ε)] at hbound
    calc
      _ ≤ |deriv spatialCut x| * |spatialCut y| * |logarithmicCutoff ε (x - y)| +
          |spatialCut x| * |spatialCut y| * |deriv (logarithmicCutoff ε) (x - y)| := by
        simpa only [abs_mul] using (abs_add_le
          (deriv spatialCut x * spatialCut y * logarithmicCutoff ε (x - y))
          (spatialCut x * spatialCut y * deriv (logarithmicCutoff ε) (x - y)))
      _ ≤ D * M * 1 + M * M * (C / d) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul (hD x) (hM y) (abs_nonneg _) hD0)
            ((abs_of_nonneg hgap.1).trans_le hgap.2) (abs_nonneg _) (mul_nonneg hD0 hM0)
        · exact mul_le_mul (mul_le_mul (hM x) (hM y) (abs_nonneg _) hM0)
            hbound (abs_nonneg _) (mul_nonneg hM0 hM0)
      _ = D * M + (M ^ 2 * C) * (1 / d) := by ring
      _ ≤ (D * M + M ^ 2 * C) + (D * M + M ^ 2 * C) * (1 / d) :=
        add_le_add (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hC))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hD0 hM0)) hd)
      _ = _ := by unfold twoPointProfile d; ring
  rw [ite_eq_right hin]
  by_cases hx : x ∈ window r
  · by_cases hy : y ∈ window r
    · have hout : x - y ∉ tsupport (logarithmicCutoff ε) := fun h =>
        hin ⟨hx, hy, logarithmicCutoff_tsupport_subset hε hε1 h⟩
      have hz : logarithmicCutoff ε (x - y) = 0 :=
        notMem_support.mp (fun h => hout (subset_tsupport _ h))
      have hdz : deriv (logarithmicCutoff ε) (x - y) = 0 :=
        notMem_support.mp (fun h => hout (support_deriv_subset h))
      simp [hz, hdz]
    · have hz : spatialCut y = 0 := notMem_support.mp (fun h => hy (hs (subset_tsupport _ h)))
      simp [hz]
  · have hz : spatialCut x = 0 := notMem_support.mp (fun h => hx (hs (subset_tsupport _ h)))
    have hdz : deriv spatialCut x = 0 := notMem_support.mp (fun h => hx (hs (support_deriv_subset h)))
    simp [hz, hdz]

end CollisionNoncollision

end
