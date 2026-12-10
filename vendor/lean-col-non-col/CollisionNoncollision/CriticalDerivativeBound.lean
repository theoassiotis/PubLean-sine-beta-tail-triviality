module

public import CollisionNoncollision.CriticalPairCutoff
public import CollisionNoncollision.PairDerivativeBound

/-! The supported derivative profile (2.8) for the concrete spatial cutoff. -/

@[expose] public section

namespace CollisionNoncollision

open Function Set
open scoped Classical

/-- The outer smooth transition in (2.5) has a uniform bounded derivative. -/
theorem exists_outerPairCutoff_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv outerPairCutoff x| ≤ C := by
  obtain ⟨M, hM, hMb⟩ := exists_smoothTransition_deriv_bound
  refine ⟨M * 2, by positivity, fun x => ?_⟩
  have hlin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have hdiff : DifferentiableAt ℝ Real.smoothTransition (2 * x - 1) :=
    Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) _
  have he : deriv outerPairCutoff x = deriv Real.smoothTransition (2 * x - 1) * 2 :=
    (hdiff.hasDerivAt.comp x hlin).deriv
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (hMb _) (by norm_num)

theorem exists_spatialWindowCutoff_deriv_bound {m r : ℝ} (hmr : m < r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |deriv (spatialWindowCutoff m r) x| ≤ D := by
  have hcomp := (hasCompactSupport_spatialWindowCutoff hmr).deriv
  have hcont : Continuous (deriv (spatialWindowCutoff m r)) :=
    (contDiff_spatialWindowCutoff m r).continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := hcomp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (deriv (spatialWindowCutoff m r))
  · exact (hD x hx).trans (le_max_left _ _)
  · have he : deriv (spatialWindowCutoff m r) x = 0 :=
      notMem_support.mp (fun h => hx (subset_tsupport _ h))
    simp [he]

/-- A slightly larger window contains the closed support of the concrete
spatial cutoff. All constants are independent of the gap parameter. -/
theorem exists_criticalPairDerivative_bound {m r R : ℝ} (hmr : m < r) (hrR : r < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ x y : ℝ,
      |deriv (fun t => spatialWindowCutoff m r t * spatialWindowCutoff m r y *
        logarithmicCutoff ε (t - y)) x| ≤
        if x ∈ window R ∧ y ∈ window R ∧ |x - y| < Real.sqrt ε then
          K * twoPointProfile ε |x - y| else 0 := by
  obtain ⟨D, hD, hDb⟩ := exists_spatialWindowCutoff_deriv_bound hmr
  obtain ⟨C, hC, hCb⟩ := exists_logarithmicCutoff_deriv_bound
  have hsub : tsupport (spatialWindowCutoff m r) ⊆ window R := by
    have hs : support (spatialWindowCutoff m r) ⊆ Icc (-r) r := by
      intro x hx
      by_contra hn
      exact hx (spatialWindowCutoff_zero hmr (fun h => hn (Ioo_subset_Icc_self h)))
    exact (closure_minimal hs isClosed_Icc).trans fun x hx =>
      ⟨(neg_lt_neg hrR).trans_le hx.1, hx.2.trans_lt hrR⟩
  refine ⟨D + C, add_pos_of_nonneg_of_pos hD hC, fun ε hε hε4 x y => ?_⟩
  have hε1 : ε < 1 := by linarith
  have hM (t : ℝ) : |spatialWindowCutoff m r t| ≤ 1 :=
    (abs_of_nonneg (spatialWindowCutoff_mem_Icc m r t).1).trans_le
      (spatialWindowCutoff_mem_Icc m r t).2
  simpa only [mul_one, one_pow, one_mul] using
    abs_deriv_logarithmicPair_le_supportedProfile ((contDiff_spatialWindowCutoff m r).differentiable (by simp))
      hsub hM hDb hε hε1 hC.le (hCb ε hε hε1) x y

end CollisionNoncollision

end
