module

public import SineBetaMom.CJGaussianProductArray

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private theorem measurableSet_cjGaussianPairedProduct_max {E : Type*} [MeasurableSpace E]
    {m n : ℕ} {a : Fin n → E → ℝ} (ha : ∀ j, Measurable (a j)) (B : ℝ) :
    MeasurableSet {x | ∃ k ≤ m, B ≤ |cjGaussianPairedProduct a k x|} := by
  have hSet : {x | ∃ k ≤ m, B ≤ |cjGaussianPairedProduct a k x|} =
      ⋃ k : ℕ, {x | k ≤ m ∧ B ≤ |cjGaussianPairedProduct a k x|} := by
    ext x
    simp
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ m
  · have hM : Measurable (cjGaussianPairedProduct a k) :=
      (measurable_cjGaussianPairedProduct ha k).mono ((cjGaussianPairedFiltration n).le k) le_rfl
    have hAbs : Measurable (fun x => |cjGaussianPairedProduct a k x|) := continuous_abs.measurable.comp hM
    simpa only [hk, true_and] using measurableSet_le measurable_const hAbs
  · simp [hk]

/-- Positive-power tightness of the unnormalized finite heights, on the
exact vertical-pair marginal and on the physical prefix used for the
horizontal approximation. -/
theorem eventually_measure_cjGaussianTrueHeight_compact_large_le
    {β δ T η : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hT₀ : 0 ≤ T) (hT : T < 1) (hη : 0 < η) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ n in atTop,
      (Measure.pi (fun j : Fin n => cjGaussianBetaPrimeCoupling δ (finiteVerblunskyShape β j.castSucc)))
        {v | ∃ k ≤ finiteJacobiCellIndex (n+1) T, B < |cjGaussianTrueHeight β v k|} ≤
          ENNReal.ofReal η := by
  let D := (4/β)*(T/(1-T))
  let B := Real.sqrt (Real.exp (18 * D) / η)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) hη)
  have hBs : B^2 = Real.exp (18*D)/η := Real.sq_sqrt (by positivity)
  have hBcalc : Real.exp (18 * D) / B^2 = η := by
    rw [hBs]
    field_simp [Real.exp_ne_zero]
  refine ⟨B, hB.le, ?_⟩
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_cjGaussianVerticalFactor_variance_le hδ)
  filter_upwards [eventually_cjGaussian_compactPrefix_shapes hβ hT (max S 5)] with n hShapes
  let m := finiteJacobiCellIndex (n+1) T
  have hm : m ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)
  have hmT : (m : ℝ) / ((n : ℝ) + 1) ≤ T :=
    (finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1
  let e := cjGaussianHorizontalPrefixEmbedding hm
  let shape (j : Fin n) := finiteVerblunskyShape β j.castSucc
  let κ (j : Fin n) := cjGaussianBetaPrimeCoupling δ (shape j)
  let τ (j : Fin m) := κ (e j)
  have hShape j : 0 < shape j := finiteVerblunskyShape_pos_castSucc hβ j
  let (j : Fin n) : IsProbabilityMeasure (κ j) := cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (hShape j)
  let (j : Fin m) : IsProbabilityMeasure (τ j) :=
    cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (hShape (e j))
  let a (j : Fin m) := cjGaussianBetaPrimeVerticalFactor δ (shape (e j))
  let d (j : Fin m) := cjGaussianProductWidth (shape (e j))
  let c (j : Fin m) := cjGaussianBetaPrimeVerticalMean δ (shape (e j))
  have haM j : Measurable (a j) := measurable_cjGaussianBetaPrimeVerticalFactor _ _
  have hLarge (j : Fin m) : 4 < shape (e j) :=
    (by norm_num : (4:ℝ) < 5).trans_le ((le_max_right S 5).trans (hShapes m hm hmT j))
  have hVar (j : Fin m) : (∫ z, (a j z - 1)^2 ∂τ j) ≤ 18 * d j :=
    (hS _ ((le_max_left S 5).trans (hShapes m hm hmT j))).1
  have hClock : (∑ j, d j) ≤ D := sum_cjGaussianProductWidth_compactPrefix_le hβ hT hm hmT
  have hc j : |c j| ≤ 1 := by
    have H := cjGaussianBetaPrimeVerticalMean_mem_Icc hδ (hShape (e j))
    exact (abs_of_nonneg H.1).trans_le H.2
  let A : Set (Fin m → ℝ × ℝ) := {r | ∃ k ≤ m, B ≤ |cjGaussianPairedProduct a k r|}
  have hA : MeasurableSet A := measurableSet_cjGaussianPairedProduct_max haM B
  have hBound : (Measure.pi τ) A ≤ ENNReal.ofReal η := by
    refine (cjGaussianPairedProduct_maximal (μ := τ) haM
      (fun j => memLp_cjGaussianBetaPrimeVerticalFactor hδ (hLarge j))
      (fun j => integral_cjGaussianBetaPrimeVerticalFactor hδ (hLarge j)) d hVar hB).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← hBcalc]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hClock (by norm_num)))
      (sq_nonneg _)
  have hLaw := measurePreserving_cjGaussianHorizontal_select κ e
  have hSub : {v : Fin n → ℝ × ℝ | ∃ k ≤ m, B < |cjGaussianTrueHeight β v k|} ⊆
      (fun v : Fin n → ℝ × ℝ => fun j => v (e j)) ⁻¹' A := by
    rintro v ⟨k,hk,hv⟩
    refine ⟨k,hk,hv.le.trans ?_⟩
    let raw (j : Fin n) (z : ℝ × ℝ) := cjGaussianVerticalUnscale (shape j) z.1
    have hRaw : (fun j z => c j * a j z) = fun j => raw (e j) := by
      funext j z
      exact cjGaussianBetaPrimeVerticalMean_mul_factor hδ (hShape (e j)) z
    change |cjGaussianPairedProduct raw k v| ≤ |cjGaussianPairedProduct a k (fun j => v (e j))|
    rw [← cjGaussianPairedProduct_compactPrefix hm hk, ← hRaw, cjGaussianPairedProduct_mul_coordinate,
      abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cjGaussianPrefixMultiplier_le_one hc k)
  exact (measure_mono hSub).trans ((hLaw.measure_preimage hA.nullMeasurableSet).le.trans hBound)

end SineBetaMom

end
