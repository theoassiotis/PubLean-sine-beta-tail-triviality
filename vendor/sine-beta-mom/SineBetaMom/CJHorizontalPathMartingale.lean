module

public import SineBetaMom.CJVerticalPathProduct
public import SineBetaMom.CJHyperbolicMomentsPearson
public import SineBetaMom.CJHyperbolicCoefficientTerminal
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- A deterministic-vertical horizontal path: the coefficients are fixed
while the independent centered horizontal increments are sampled. -/
noncomputable def cjHorizontalPartial {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∑ j ∈ cjVerticalPrefixIndices n k, c j * z j

theorem measurable_cjHorizontalPartial {n : ℕ} (c : Fin n → ℝ) (k : ℕ) :
    @Measurable (Fin n → ℝ) ℝ (cjVerticalFiltration n k) _ (cjHorizontalPartial c k) := by
  apply Finset.measurable_sum
  intro j hj
  exact (measurable_cjVerticalEval (Finset.mem_filter.mp hj).2).const_mul _

theorem cjHorizontalPartial_eq_full {n : ℕ} (c : Fin n → ℝ) (k : ℕ) (z : Fin n → ℝ) :
    cjHorizontalPartial c k z = ∑ j : Fin n, if j.val < k then c j * z j else 0 := by
  simp [cjHorizontalPartial, cjVerticalPrefixIndices, Finset.sum_filter]

theorem cjHorizontalPartial_succ {n k : ℕ} (hk : k < n) (c : Fin n → ℝ) (z : Fin n → ℝ) :
    cjHorizontalPartial c (k + 1) z = cjHorizontalPartial c k z + c ⟨k, hk⟩ * z ⟨k, hk⟩ := by
  have hSet : cjVerticalPrefixIndices n (k + 1) = insert ⟨k, hk⟩ (cjVerticalPrefixIndices n k) := by
    ext j
    simp only [cjVerticalPrefixIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
      · exact Or.inr hj'
      · exact Or.inl (Fin.ext hj')
    · rintro (rfl | hj)
      · simp
      · exact Nat.lt_succ_of_lt hj
  have hnot : (⟨k, hk⟩ : Fin n) ∉ cjVerticalPrefixIndices n k := by simp [cjVerticalPrefixIndices]
  rw [cjHorizontalPartial, hSet, Finset.sum_insert hnot]
  exact add_comm _ _

theorem cjHorizontalPartial_after {n k : ℕ} (hk : n ≤ k) (c : Fin n → ℝ) :
    cjHorizontalPartial c (k + 1) = cjHorizontalPartial c k := by
  funext z
  simp only [cjHorizontalPartial_eq_full]
  apply Finset.sum_congr rfl
  intro j _
  rw [ite_eq_left (j.isLt.trans_le (by omega)), ite_eq_left (j.isLt.trans_le hk)]

theorem integrable_cjHorizontalPartial {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (c : Fin n → ℝ)
    (hi : ∀ j, Integrable (fun x : ℝ => x) (μ j)) (k : ℕ) :
    Integrable (cjHorizontalPartial c k) (Measure.pi μ) := by
  apply integrable_finsetSum
  intro j _
  exact (((measurePreserving_eval μ j).integrable_comp (hi j).aestronglyMeasurable).2 (hi j)).const_mul _

/-- Conditional on the vertical coordinates, the centered horizontal
partial sums form a martingale. -/
theorem martingale_cjHorizontalPartial {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (c : Fin n → ℝ)
    (hi : ∀ j, Integrable (fun x : ℝ => x) (μ j))
    (hMean : ∀ j, (∫ x, x ∂μ j) = 0) :
    Martingale (cjHorizontalPartial c) (cjVerticalFiltration n) (Measure.pi μ) := by
  have hMeanPi (j : Fin n) : (∫ z : Fin n → ℝ, z j ∂Measure.pi μ) = 0 :=
    (integral_comp_eval (μ := μ) (i := j) (f := fun x : ℝ => x)
      (hi j).aestronglyMeasurable).trans (hMean j)
  apply martingale_of_setIntegral_eq_succ
    (fun k => (measurable_cjHorizontalPartial c k).stronglyMeasurable)
    (integrable_cjHorizontalPartial c hi)
  intro k A hA
  by_cases hk : k < n
  · have hAGlobal : MeasurableSet A := (cjVerticalFiltration n).le k A hA
    have hFactor : @Measurable (Fin n → ℝ) ℝ (cjVerticalFiltration n k) _
        (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
    obtain ⟨F, hFm, hFe⟩ := hFactor.exists_eq_measurable_comp
    have hInd := (cjVerticalPrefix_indep_eval hk μ).comp hFm measurable_id
    have hZero : (∫ z : Fin n → ℝ, A.indicator (fun _ => (1 : ℝ)) z * z ⟨k, hk⟩ ∂Measure.pi μ) = 0 := by
      rw [hFe]
      have hFactor' := hInd.integral_mul_eq_mul_integral
        ((hFm.comp (measurable_cjVerticalPrefix n k)).aestronglyMeasurable)
        (measurable_pi_apply _).aestronglyMeasurable
      simp only [Pi.mul_apply, Function.comp_apply, id_eq] at hFactor'
      simp only [Function.comp_apply]
      rw [hFactor', hMeanPi, mul_zero]
    have hIntZero : (∫ z in A, c ⟨k, hk⟩ * z ⟨k, hk⟩ ∂Measure.pi μ) = 0 := by
      rw [integral_const_mul, ← integral_indicator hAGlobal]
      have he : (A.indicator (fun z : Fin n → ℝ => z ⟨k, hk⟩)) =
          fun z => A.indicator (fun _ => (1 : ℝ)) z * z ⟨k, hk⟩ := by
        funext z
        by_cases hz : z ∈ A <;> simp [hz]
      rw [he, hZero, mul_zero]
    have hSucc : cjHorizontalPartial c (k + 1) =
        fun z => cjHorizontalPartial c k z + c ⟨k, hk⟩ * z ⟨k, hk⟩ :=
      funext (cjHorizontalPartial_succ hk c)
    have hStepInt : Integrable (fun z : Fin n → ℝ => c ⟨k, hk⟩ * z ⟨k, hk⟩) (Measure.pi μ) := by
      simpa only [Function.comp_apply] using
        ((((measurePreserving_eval μ ⟨k, hk⟩).integrable_comp (hi ⟨k, hk⟩).aestronglyMeasurable).2
          (hi ⟨k, hk⟩)).const_mul (c ⟨k, hk⟩))
    rw [hSucc]
    change (∫ z in A, cjHorizontalPartial c k z ∂Measure.pi μ) =
      ∫ z in A, cjHorizontalPartial c k z + c ⟨k, hk⟩ * z ⟨k, hk⟩ ∂Measure.pi μ
    rw [integral_add ((integrable_cjHorizontalPartial c hi k).restrict) hStepInt.restrict,
      hIntZero, add_zero]
  · rw [cjHorizontalPartial_after (by omega : n ≤ k) c]


theorem memLp_cjHorizontalPartial {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (c : Fin n → ℝ)
    (hL2 : ∀ j, MemLp (fun x : ℝ => x) 2 (μ j)) (k : ℕ) :
    MemLp (cjHorizontalPartial c k) 2 (Measure.pi μ) := by
  apply memLp_finsetSum
  intro j _
  exact ((hL2 j).comp_measurePreserving (measurePreserving_eval μ j)).const_mul _

theorem integral_cjHorizontalPartial {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (c : Fin n → ℝ)
    (hi : ∀ j, Integrable (fun x : ℝ => x) (μ j))
    (hMean : ∀ j, (∫ x, x ∂μ j) = 0) (k : ℕ) :
    (∫ z, cjHorizontalPartial c k z ∂Measure.pi μ) = 0 := by
  have hMeanPi (j : Fin n) : (∫ z : Fin n → ℝ, z j ∂Measure.pi μ) = 0 :=
    (integral_comp_eval (μ := μ) (i := j) (f := fun x : ℝ => x)
      (hi j).aestronglyMeasurable).trans (hMean j)
  have hgi (j : Fin n) : Integrable (fun z : Fin n → ℝ => c j * z j) (Measure.pi μ) := by
    simpa only [Function.comp_apply] using
      (((measurePreserving_eval μ j).integrable_comp (hi j).aestronglyMeasurable).2 (hi j)).const_mul (c j)
  unfold cjHorizontalPartial
  rw [integral_finsetSum _ (fun j _ => hgi j)]
  simp_rw [integral_const_mul, hMeanPi, mul_zero]
  exact Finset.sum_const_zero

/-- The conditional variance of every horizontal prefix is the diagonal sum;
independence supplies the cancellation of all mixed terms. -/
theorem integral_cjHorizontalPartial_sq {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (c : Fin n → ℝ)
    (hL2 : ∀ j, MemLp (fun x : ℝ => x) 2 (μ j))
    (hMean : ∀ j, (∫ x, x ∂μ j) = 0) (k : ℕ) :
    (∫ z, cjHorizontalPartial c k z ^ (2 : ℕ) ∂Measure.pi μ) =
      ∑ j ∈ cjVerticalPrefixIndices n k, c j ^ (2 : ℕ) * (∫ x, x ^ (2 : ℕ) ∂μ j) := by
  have hi (j : Fin n) := (hL2 j).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hMeas := (memLp_cjHorizontalPartial c hL2 k).aemeasurable
  rw [← variance_of_integral_eq_zero hMeas (integral_cjHorizontalPartial c hi hMean k)]
  let X (j : Fin n) (x : ℝ) := if j.val < k then c j * x else 0
  have hX (j : Fin n) : MemLp (X j) 2 (μ j) := by
    by_cases hj : j.val < k
    · simpa only [X, ite_eq_left hj] using (hL2 j).const_mul (c j)
    · simpa only [X, ite_eq_right hj] using (MemLp.zero' : MemLp (fun _ : ℝ => (0 : ℝ)) 2 (μ j))
  have hRep : cjHorizontalPartial c k = ∑ j, (fun z : Fin n → ℝ => X j (z j)) := by
    funext z
    simp [cjHorizontalPartial_eq_full, X, Finset.sum_apply]
  rw [hRep, variance_sum_pi hX]
  rw [cjVerticalPrefixIndices, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < k
  · simp only [X, ite_eq_left hj]
    rw [variance_const_mul, variance_of_integral_eq_zero (X := fun x : ℝ => x) measurable_id.aemeasurable (hMean j)]
  · simp only [X, ite_eq_right hj]
    exact variance_zero (μ j)

/-- Exact safe-range Pearson variance, with no assertion about excluded
terminal or low-rank coordinates. -/
theorem integral_cjHorizontalPartial_sq_pearson {n : ℕ} (m c : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (k : ℕ) :
    (∫ z, cjHorizontalPartial c k z ^ (2 : ℕ) ∂Measure.pi (fun j => cjPearsonLaw (m j))) =
      ∑ j ∈ cjVerticalPrefixIndices n k, c j ^ (2 : ℕ) / (2 * m j - 3) := by
  let _ (j : Fin n) := cjPearsonLaw_isProbabilityMeasure (show 1 ≤ m j by linarith [hm j])
  have hL2 (j : Fin n) : MemLp (fun x : ℝ => x) 2 (cjPearsonLaw (m j)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_cjPearson_pow (by linarith [hm j]) 2 (by norm_num; exact hm j))
  rw [integral_cjHorizontalPartial_sq c hL2 (fun j => integral_cjPearson_id (m j))]
  simp_rw [integral_cjPearson_sq (hm _), div_eq_mul_inv, one_mul]

end SineBetaMom

end
