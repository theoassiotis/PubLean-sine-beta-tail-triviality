module

public import SineBetaMom.CJHorizontalPathBlocks
import Mathlib.Algebra.BigOperators.Module

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Abel summation converts a tail with decreasing deterministic weights
into an ordinary maximal-prefix estimate. -/
theorem cjHorizontal_abel_tail_le {n j : ℕ} (hjn : j < n) (w g : ℕ → ℝ) {M : ℝ}
    (_hM : 0 ≤ M) (hw : ∀ k < n, 0 ≤ w k)
    (hAnti : ∀ k < n - 1, w (k + 1) ≤ w k)
    (hPrefix : ∀ k ≤ n, |∑ i ∈ Finset.range k, g i| ≤ M) :
    |∑ k ∈ Finset.Ico j n, w k * g k| ≤ 2 * w j * M := by
  have hn' : n - 1 < n := by omega
  have hj' : j ≤ n - 1 := by omega
  have hTele : (∑ k ∈ Finset.Ico j (n - 1), (w k - w (k + 1))) = w j - w (n - 1) := by
    have h := Finset.sum_Ico_sub (fun k => -w k) hj'
    simpa only [neg_sub_neg] using h
  have hBound : |∑ k ∈ Finset.Ico j (n - 1),
      (w (k + 1) - w k) * (∑ i ∈ Finset.range (k + 1), g i)| ≤
      (w j - w (n - 1)) * M := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico j (n - 1),
          |(w (k + 1) - w k) * (∑ i ∈ Finset.range (k + 1), g i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico j (n - 1), (w k - w (k + 1)) * M := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hAnti k hk'.2)), neg_sub]
        exact mul_le_mul_of_nonneg_left (hPrefix (k + 1) (by omega))
          (sub_nonneg.mpr (hAnti k hk'.2))
      _ = _ := by rw [← Finset.sum_mul, hTele]
  rw [show (∑ k ∈ Finset.Ico j n, w k * g k) =
      w (n - 1) * (∑ i ∈ Finset.range n, g i) - w j * (∑ i ∈ Finset.range j, g i) -
        ∑ k ∈ Finset.Ico j (n - 1),
          (w (k + 1) - w k) * (∑ i ∈ Finset.range (k + 1), g i) by
    simpa only [smul_eq_mul] using Finset.sum_Ico_by_parts w g hjn]
  calc
    _ ≤ |w (n - 1) * (∑ i ∈ Finset.range n, g i)| +
        |w j * (∑ i ∈ Finset.range j, g i)| +
        |∑ k ∈ Finset.Ico j (n - 1),
          (w (k + 1) - w k) * (∑ i ∈ Finset.range (k + 1), g i)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ w (n - 1) * M + w j * M + (w j - w (n - 1)) * M := by
      rw [abs_mul, abs_of_nonneg (hw (n - 1) hn'), abs_mul, abs_of_nonneg (hw j hjn)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hPrefix n le_rfl) (hw (n - 1) hn'))
        (mul_le_mul_of_nonneg_left (hPrefix j hjn.le) (hw j hjn))) hBound
    _ = _ := by ring


noncomputable def cjHorizontalExtend {n : ℕ} (c : Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then c ⟨k, hk⟩ * z ⟨k, hk⟩ else 0

theorem cjHorizontal_sum_range_extend {n : ℕ} (c : Fin n → ℝ) (z : Fin n → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range k, cjHorizontalExtend c z i) = cjHorizontalPartial c k z := by
  induction k with
  | zero => simp [cjHorizontalPartial, cjVerticalPrefixIndices]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k < n
    · rw [cjHorizontalPartial_succ hk]
      simp [cjHorizontalExtend, hk]
    · rw [cjHorizontalPartial_after (by omega : n ≤ k)]
      simp [cjHorizontalExtend, hk]

/-- The finite-array form of the Abel reduction, with all divisions
justified by strictly positive target weights. -/
theorem cjHorizontal_abel_partial_tail_le {n j : ℕ} (hjn : j < n)
    (w : ℕ → ℝ) (c : Fin n → ℝ) (z : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ k < n, 0 < w k) (hAnti : ∀ k < n - 1, w (k + 1) ≤ w k)
    (hPrefix : ∀ k ≤ n, |cjHorizontalPartial (fun i => c i / w i.val) k z| ≤ M) :
    |cjHorizontalPartial c n z - cjHorizontalPartial c j z| ≤ 2 * w j * M := by
  let d (i : Fin n) := c i / w i.val
  have hCancel (i : ℕ) : w i * cjHorizontalExtend d z i = cjHorizontalExtend c z i := by
    by_cases hi : i < n
    · simp only [cjHorizontalExtend, dite_eq_left hi, d]
      field_simp [(hw i hi).ne']
    · simp [cjHorizontalExtend, hi]
  have hId : (∑ i ∈ Finset.Ico j n, w i * cjHorizontalExtend d z i) =
      cjHorizontalPartial c n z - cjHorizontalPartial c j z := by
    simp_rw [hCancel]
    rw [Finset.sum_Ico_eq_sub _ hjn.le, cjHorizontal_sum_range_extend, cjHorizontal_sum_range_extend]
  rw [← hId]
  exact cjHorizontal_abel_tail_le hjn w (cjHorizontalExtend d z) hM
    (fun k hk => (hw k hk).le) hAnti (fun k hk => by
      rw [cjHorizontal_sum_range_extend]
      exact hPrefix k hk)

/-- Weighted maximal inequality without a block decomposition. Abel summation
moves the power weight into the conditional variance of a single martingale. -/
theorem cjHorizontal_pearson_weighted_maximal {n : ℕ} (m c : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (w : ℕ → ℝ)
    (hw : ∀ k < n, 0 < w k) (hAnti : ∀ k < n - 1, w (k + 1) ≤ w k)
    {R : ℝ} (hR : 0 < R) :
    (Measure.pi fun j => cjPearsonLaw (m j))
      {z | ∃ k < n, R * w k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ≤
      ENNReal.ofReal (16 * (∑ j, (c j / w j.val) ^ (2 : ℕ) / (2 * m j - 3)) / R ^ (2 : ℕ)) := by
  let _ (j : Fin n) := cjPearsonLaw_isProbabilityMeasure (show 1 ≤ m j by linarith [hm j])
  let d (j : Fin n) := c j / w j.val
  have hL2 (j : Fin n) : MemLp (fun x : ℝ => x) 2 (cjPearsonLaw (m j)) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_cjPearson_pow (by linarith [hm j]) 2 (by norm_num; exact hm j))
  have hSub : {z : Fin n → ℝ | ∃ k < n,
      R * w k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ⊆
      {z | ∃ k ≤ n, R / 4 ≤ |cjHorizontalPartial d k z|} := by
    rintro z ⟨j, hj, hTail⟩
    by_contra hNot
    have hPref (k : ℕ) (hk : k ≤ n) : |cjHorizontalPartial d k z| ≤ R / 4 := by
      exact le_of_lt (lt_of_not_ge (fun h => hNot ⟨k, hk, h⟩))
    have hBound := cjHorizontal_abel_partial_tail_le hj w c z (show 0 ≤ R / 4 by linarith)
      hw hAnti hPref
    have hW := hw j hj
    nlinarith
  have hM := martingale_cjHorizontalPartial d
    (fun j => integrable_cjPearson_id (show 1 < m j by linarith [hm j]))
    (fun j => integral_cjPearson_id (m j))
  have hMax := cjHorizontal_martingale_maximal hM
    (fun k => (memLp_cjHorizontalPartial d hL2 k).integrable_sq) n (show 0 < R / 4 by linarith)
  rw [integral_cjHorizontalPartial_sq_pearson m d hm] at hMax
  have hFull : cjVerticalPrefixIndices n n = Finset.univ := by
    ext j
    simp [cjVerticalPrefixIndices, j.isLt]
  rw [hFull] at hMax
  apply (measure_mono hSub).trans (hMax.trans_eq ?_)
  congr 1
  dsimp [d]
  field_simp
  ring


/-- The weighted maximal bound also applies to centered truncated laws;
only their finite second moments enter the estimate. -/
theorem cjHorizontal_weighted_maximal {n : ℕ} {μ : Fin n → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (c : Fin n → ℝ)
    (hL2 : ∀ j, MemLp (fun x : ℝ => x) 2 (μ j))
    (hMean : ∀ j, (∫ x, x ∂μ j) = 0) (w : ℕ → ℝ)
    (hw : ∀ k < n, 0 < w k) (hAnti : ∀ k < n - 1, w (k + 1) ≤ w k)
    {R : ℝ} (hR : 0 < R) :
    (Measure.pi μ)
      {z | ∃ k < n, R * w k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ≤
      ENNReal.ofReal (16 * (∑ j, (c j / w j.val) ^ (2 : ℕ) * (∫ x, x ^ (2 : ℕ) ∂μ j)) /
        R ^ (2 : ℕ)) := by
  let d (j : Fin n) := c j / w j.val
  have hSub : {z : Fin n → ℝ | ∃ k < n,
      R * w k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ⊆
      {z | ∃ k ≤ n, R / 4 ≤ |cjHorizontalPartial d k z|} := by
    rintro z ⟨j, hj, hTail⟩
    by_contra hNot
    have hPref (k : ℕ) (hk : k ≤ n) : |cjHorizontalPartial d k z| ≤ R / 4 := by
      exact le_of_lt (lt_of_not_ge (fun h => hNot ⟨k, hk, h⟩))
    have hBound := cjHorizontal_abel_partial_tail_le hj w c z (show 0 ≤ R / 4 by linarith)
      hw hAnti hPref
    have hW := hw j hj
    nlinarith
  have hM := martingale_cjHorizontalPartial d (fun j => (hL2 j).integrable (by norm_num)) hMean
  have hMax := cjHorizontal_martingale_maximal hM
    (fun k => (memLp_cjHorizontalPartial d hL2 k).integrable_sq) n (show 0 < R / 4 by linarith)
  rw [integral_cjHorizontalPartial_sq d hL2 hMean] at hMax
  have hFull : cjVerticalPrefixIndices n n = Finset.univ := by
    ext j
    simp [cjVerticalPrefixIndices, j.isLt]
  rw [hFull] at hMax
  apply (measure_mono hSub).trans (hMax.trans_eq ?_)
  congr 1
  dsimp [d]
  field_simp
  ring

end SineBetaMom

end
