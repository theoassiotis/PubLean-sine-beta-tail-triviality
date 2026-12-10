module

public import SineBetaMom.CJGaussianHorizontalConvergencePaths

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

noncomputable def cjGaussianHorizontalConvergenceVerticalLaw (β δ : ℝ) (n : ℕ) :
    Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun j => cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)

noncomputable def cjGaussianHorizontalConvergencePairLaw (β δ : ℝ) (n : ℕ) :
    Measure ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
  (cjGaussianHorizontalConvergenceVerticalLaw β δ n).prod
    (Measure.pi fun j => cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc))

theorem cjGaussianHorizontalConvergenceVerticalLaw_isProbabilityMeasure {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    IsProbabilityMeasure (cjGaussianHorizontalConvergenceVerticalLaw β δ n) := by
  let _ (j : Fin n) := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ
    (finiteVerblunskyShape_pos_castSucc hβ j)
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

/-- Horizontal paired-row approximation on compact physical prefixes.
The three orthogonal vertical inputs are explicit: height-difference
convergence, small maximum raw step, and eventual tightness of the true
height maximum. No condition is imposed on finitely many early rows. -/
theorem tendsto_measure_cjGaussianHorizontalConvergence_rows {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1)
    (hPrefix : ∀ q : ℝ, 0 < q → Tendsto (fun n =>
      cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ k ≤ finiteJacobiCellIndex (n+1) T,
          q ≤ |cjGaussianTrueHeight β v k - cjGaussianIdealHeight β δ v k|}) atTop (𝓝 0))
    (hStep : ∀ a : ℝ, 0 < a → Tendsto (fun n =>
      cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ j : Fin n, j.val < finiteJacobiCellIndex (n+1) T ∧
          a ≤ |cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (v j).1 - 1|}) atTop (𝓝 0))
    (hTight : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      cjGaussianHorizontalConvergenceVerticalLaw β δ n
        {v | ∃ k ≤ finiteJacobiCellIndex (n+1) T, B < |cjGaussianTrueHeight β v k|} ≤ ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => cjGaussianHorizontalConvergencePairLaw β δ n
      {p | ∃ k ≤ finiteJacobiCellIndex (n+1) T,
        ε ≤ |cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k|})
      atTop (𝓝 0) := by
  let K (n : ℕ) := finiteJacobiCellIndex (n+1) T
  let μ (n : ℕ) := cjGaussianHorizontalConvergenceVerticalLaw β δ n
  let P (n : ℕ) := cjGaussianHorizontalConvergencePairLaw β δ n
    {p | ∃ k ≤ K n, ε ≤ |cjGaussianTrueHorizontal β p.1 p.2 k - cjGaussianIdealHorizontal β δ p.1 p.2 k|}
  apply cjGaussianHorizontalConvergence_squeeze P
    (fun n B => μ n {v | ∃ k ≤ K n, B < |cjGaussianTrueHeight β v k|})
    (fun n q => μ n {v | ∃ k ≤ K n, q ≤ |cjGaussianTrueHeight β v k - cjGaussianIdealHeight β δ v k|})
    (fun n a => μ n {v | ∃ j : Fin n, j.val < K n ∧
      a ≤ |cjGaussianVerticalUnscale (finiteVerblunskyShape β j.castSucc) (v j).1 - 1|})
    (C := (4 / β) * (T / (1 - T))) hε hTight hPrefix hStep
  intro B q a e hB hq ha he
  filter_upwards [eventually_cjGaussianHorizontal_compact_prefix_inputs hβ hδ hT he] with n hn
  let _ := cjGaussianHorizontalConvergenceVerticalLaw_isProbabilityMeasure hβ hδ n
  have hK : K n ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)
  have hFrac : (K n : ℝ) / ((n : ℝ)+1) ≤ T :=
    (finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1
  let clock (j : Fin (K n)) := cjGaussianDiskClock β (cjGaussianHorizontalPrefixEmbedding hK j)
  let Y (v : Fin n → ℝ × ℝ) (j : Fin (K n)) := cjGaussianTrueHeight β v j.val
  let Z (v : Fin n → ℝ × ℝ) (j : Fin (K n)) := cjGaussianIdealHeight β δ v j.val
  let step (v : Fin n → ℝ × ℝ) (j : Fin (K n)) := cjGaussianVerticalUnscale
    (finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hK j).castSucc)
      (v (cjGaussianHorizontalPrefixEmbedding hK j)).1
  have hClock (j : Fin (K n)) : 0 ≤ clock j := by
    exact (div_pos (by norm_num) (finiteVerblunskyShape_pos_castSucc hβ _)).le
  have hSafe (j : Fin (K n)) : 1 / 2 <
      finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hK j).castSucc + δ := by
    have h := (hn (K n) hK hFrac j).1
    linarith
  have hY (j : Fin (K n)) : Measurable (fun v => Y v j) :=
    measurable_cjGaussianHorizontalConvergence_trueHeight β n j.val
  have hZ (j : Fin (K n)) : Measurable (fun v => Z v j) :=
    measurable_cjGaussianHorizontalConvergence_idealHeight β δ n j.val
  have hStepM (j : Fin (K n)) : Measurable (fun v => step v j) := by
    dsimp [step]
    unfold cjGaussianVerticalUnscale
    fun_prop
  have hLocal := cjGaussianHorizontal_local_probability_bound (η := μ n)
    hβ hδ hK clock hClock hSafe hB hq.le ha.le hε Y Z step hY hZ hStepM
      (fun j => (hn (K n) hK hFrac j).2)
  have hTarget : P n ≤ (μ n).prod (Measure.pi fun j : Fin n =>
      cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc))
        {p | ∃ k ≤ K n, ε ≤ |cjGaussianHorizontalDifference clock
          (fun j => cjGaussianHorizontalTrueWeight (Y p.1 j) (step p.1 j)) (Z p.1) k
            (fun j => p.2 (cjGaussianHorizontalPrefixEmbedding hK j))|} := by
    apply measure_mono
    rintro p ⟨k,hk,hp⟩
    refine ⟨k,hk,?_⟩
    have hEq := cjGaussianHorizontalConvergence_trim_eq_path_sub β δ hK p.1 p.2 hk
    rw [← hEq] at hp
    exact hp
  apply hTarget.trans (hLocal.trans ?_)
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · apply measure_mono
        rintro v ⟨j,hj⟩
        exact ⟨j.val, j.isLt.le, hj⟩
      · apply measure_mono
        rintro v ⟨j,hj⟩
        exact ⟨j.val, j.isLt.le, hj.le⟩
    · apply measure_mono
      rintro v ⟨j,hj⟩
      exact ⟨cjGaussianHorizontalPrefixEmbedding hK j, j.isLt, hj.le⟩
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact cjGaussianHorizontalConvergence_sum_clock_le hβ hT₀ hT n

end SineBetaMom

end
