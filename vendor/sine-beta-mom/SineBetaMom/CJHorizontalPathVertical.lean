module

public import SineBetaMom.CJHorizontalPathVariance

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The n disk increments give n+1 positive preterminal heights; the actual
endpoint after the terminal circle increment is zero. -/
noncomputable def cjHorizontalSourceHeight {n : ℕ} (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k ≤ n then cjVerticalY k y else 0

noncomputable def cjHorizontalSourceCoefficient {n : ℕ} (y : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  cjHorizontalSourceHeight y j.val + cjHorizontalSourceHeight y (j.val + 1)

theorem cjHorizontalSourceHeight_nonneg {n : ℕ} (y : Fin n → ℝ) (k : ℕ) :
    0 ≤ cjHorizontalSourceHeight y k := by
  unfold cjHorizontalSourceHeight
  split
  · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  · exact le_rfl

@[simp] theorem cjHorizontalSourceHeight_endpoint {n : ℕ} (y : Fin n → ℝ) :
    cjHorizontalSourceHeight y (n + 1) = 0 := by simp [cjHorizontalSourceHeight]

theorem measurable_cjHorizontalSourceCoefficient (n : ℕ) (j : Fin (n + 1)) :
    Measurable (fun y : Fin n → ℝ => cjHorizontalSourceCoefficient y j) := by
  have hHeight (k : ℕ) : Measurable (fun y : Fin n → ℝ => cjHorizontalSourceHeight y k) := by
    unfold cjHorizontalSourceHeight
    split
    · unfold cjVerticalY
      apply Finset.measurable_prod
      intro i _
      simpa only [Real.norm_eq_abs] using
        (measurable_pi_apply i : Measurable (fun y : Fin n → ℝ => y i)).norm
    · exact measurable_const
  exact (hHeight j.val).add (hHeight (j.val + 1))

theorem cjHorizontalSourceCoefficient_sq_le {n : ℕ} {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (y : Fin n → ℝ)
    (hPath : ∀ k ≤ n, cjVerticalY k y ≤ K * cjVerticalSourceBase n k ^ q)
    (j : Fin (n + 1)) :
    cjHorizontalSourceCoefficient y j ^ (2 : ℕ) ≤
      4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * q) := by
  have hj : j.val ≤ n := by omega
  have hBase : 0 < cjVerticalSourceBase n j.val := cjVerticalSourceBase_pos hj
  have hY : cjHorizontalSourceHeight y j.val ≤ K * cjVerticalSourceBase n j.val ^ q := by
    simpa only [cjHorizontalSourceHeight, ite_eq_left hj] using hPath j.val hj
  have hY' : cjHorizontalSourceHeight y (j.val + 1) ≤ K * cjVerticalSourceBase n j.val ^ q := by
    by_cases hNext : j.val + 1 ≤ n
    · have hB : cjVerticalSourceBase n (j.val + 1) ≤ cjVerticalSourceBase n j.val := by
        unfold cjVerticalSourceBase
        have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Nat.cast_add, Nat.cast_one]
        exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith : (j.val : ℝ) ≤ j.val + 1) hN.le) 1
      have hPow := Real.rpow_le_rpow (cjVerticalSourceBase_pos hNext).le hB hq
      exact (show cjHorizontalSourceHeight y (j.val + 1) = cjVerticalY (j.val + 1) y by
        simp only [cjHorizontalSourceHeight, ite_eq_left hNext]) ▸
          (hPath (j.val + 1) hNext).trans (mul_le_mul_of_nonneg_left hPow hK)
    · simp only [cjHorizontalSourceHeight, ite_eq_right hNext]
      positivity
  have hSum : cjHorizontalSourceCoefficient y j ≤ 2 * (K * cjVerticalSourceBase n j.val ^ q) := by
    unfold cjHorizontalSourceCoefficient
    linarith
  have hNon : 0 ≤ cjHorizontalSourceCoefficient y j :=
    add_nonneg (cjHorizontalSourceHeight_nonneg y _) (cjHorizontalSourceHeight_nonneg y _)
  have hSq := (sq_le_sq₀ hNon (by positivity : 0 ≤ 2 * (K * cjVerticalSourceBase n j.val ^ q))).mpr hSum
  have hPow : (cjVerticalSourceBase n j.val ^ q) ^ (2 : ℕ) =
      cjVerticalSourceBase n j.val ^ (2 * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBase.le]
    congr 1
    ring
  rw [cjHorizontalMeshBase_eq_source]
  nlinarith [hPow]

/-- The checked Proposition 34 vertical envelope supplies exactly the
coefficient barrier in the horizontal variance estimate, including the last cell. -/
theorem ae_cjHorizontalSourceCoefficient_sq_le {β δ ε : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hε : 0 < ε) (hεc : ε < cjVerticalDriftRate β δ) (n : ℕ) :
    ∀ᵐ y ∂cjVerticalSourceLaw β δ n, ∀ j : Fin (n + 1),
      cjHorizontalSourceCoefficient y j ^ (2 : ℕ) ≤
        4 * cjVerticalSourceKappa β δ ε n y ^ (2 : ℕ) *
          cjHorizontalMeshBase j ^ (2 * (cjVerticalDriftRate β δ - ε)) := by
  filter_upwards [(cjProposition34_real hβ hδ hε hεc).2.2.2 n] with y hy j
  exact cjHorizontalSourceCoefficient_sq_le
    ((cjProposition34_real hβ hδ hε hεc).2.1 n y).le (by linarith)
    y (fun k hk => (hy k hk).2) j

end SineBetaMom

end
