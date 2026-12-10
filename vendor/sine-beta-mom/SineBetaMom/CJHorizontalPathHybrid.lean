module

public import SineBetaMom.CJHorizontalPathTruncation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Only a fixed number L of low-rank coordinates are clipped. The unsafe
strip always includes the terminal Pearson coordinate when L>0. -/
noncomputable def cjHorizontalHybridLaw (β δ T : ℝ) (L : ℕ) {n : ℕ}
    (j : Fin (n + 1)) : Measure ℝ :=
  if n - j.val < L then
    cjHorizontalTruncatedPearsonLaw (cjHorizontalPearsonShape β δ j) T
  else cjPearsonLaw (cjHorizontalPearsonShape β δ j)

theorem cjHorizontalHybridLaw_isProbabilityMeasure {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (T : ℝ) (L : ℕ) {n : ℕ} (j : Fin (n + 1)) :
    IsProbabilityMeasure (cjHorizontalHybridLaw β δ T L j) := by
  unfold cjHorizontalHybridLaw
  split
  · exact cjHorizontalTruncatedPearsonLaw_isProbabilityMeasure
      (cjHorizontalPearsonShape_ge_one hβ hδ j) T
  · exact cjPearsonLaw_isProbabilityMeasure (cjHorizontalPearsonShape_ge_one hβ hδ j)

theorem cjHorizontalHybridLaw_mean_zero (β δ T : ℝ) (L : ℕ) {n : ℕ} (j : Fin (n + 1)) :
    (∫ x, x ∂cjHorizontalHybridLaw β δ T L j) = 0 := by
  unfold cjHorizontalHybridLaw
  split
  · exact cjHorizontalTruncatedPearson_mean_zero _ _
  · exact integral_cjPearson_id _

theorem cjHorizontalHybridLaw_bulk_shape {β δ : ℝ} {L n : ℕ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hL : 2 ≤ β * (L : ℝ))
    (j : Fin (n + 1)) (hj : L ≤ n - j.val) :
    3 / 2 < cjHorizontalPearsonShape β δ j := by
  have hRank : (L : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by exact_mod_cast hj
  have hMul := mul_le_mul_of_nonneg_left hRank hβ.le
  unfold cjHorizontalPearsonShape finiteVerblunskyShape
  linarith

theorem memLp_id_cjHorizontalHybridLaw {β δ T : ℝ} {L n : ℕ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hL : 2 ≤ β * (L : ℝ))
    (j : Fin (n + 1)) :
    MemLp (fun x : ℝ => x) 2 (cjHorizontalHybridLaw β δ T L j) := by
  unfold cjHorizontalHybridLaw
  split
  · exact memLp_id_cjHorizontalTruncatedPearson (cjHorizontalPearsonShape_ge_one hβ hδ j) hT
  · rename_i hj
    have hm := cjHorizontalHybridLaw_bulk_shape hβ hδ hL j (by omega)
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_cjPearson_pow (by linarith) 2 (by norm_num; exact hm))

/-- Every hybrid variance has a uniform harmonic envelope, including the
clipped Cauchy endpoint. The constant is independent of the row length. -/
theorem cjHorizontalHybridLaw_variance_le {β δ T : ℝ} {L n : ℕ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hL : 2 ≤ β * (L : ℝ))
    (j : Fin (n + 1)) :
    (∫ x, x ^ (2 : ℕ) ∂cjHorizontalHybridLaw β δ T L j) ≤
      (4 / β + T ^ (2 : ℕ) * (L : ℝ)) / (((n + 1 - j.val : ℕ) : ℝ)) := by
  have hRankPos : (0 : ℝ) < ((n + 1 - j.val : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hRank : ((n + 1 - j.val : ℕ) : ℝ) = ((n - j.val : ℕ) : ℝ) + 1 := by
    rw [show n + 1 - j.val = (n - j.val) + 1 by omega]
    simp
  unfold cjHorizontalHybridLaw
  split
  · rename_i hj
    have hSmall : ((n + 1 - j.val : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show n + 1 - j.val ≤ L by omega)
    apply (integral_cjHorizontalTruncatedPearson_sq_le (cjHorizontalPearsonShape_ge_one hβ hδ j) hT).trans
    apply (le_div_iff₀ hRankPos).mpr
    have := mul_le_mul_of_nonneg_left hSmall (sq_nonneg T)
    have : 0 ≤ 4 / β := by positivity
    nlinarith
  · rename_i hj
    have hBig : L ≤ n - j.val := by omega
    have hMul := mul_le_mul_of_nonneg_left
      (show (L : ℝ) ≤ ((n - j.val : ℕ) : ℝ) by exact_mod_cast hBig) hβ.le
    have hm := cjHorizontalHybridLaw_bulk_shape hβ hδ hL j hBig
    rw [integral_cjPearson_sq hm]
    have hDen : 2 * cjHorizontalPearsonShape β δ j - 3 = β * ((n - j.val : ℕ) : ℝ) + 2 * δ - 1 := by
      unfold cjHorizontalPearsonShape finiteVerblunskyShape
      ring
    rw [hDen]
    have hr : (1 : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by
      have : 0 < n - j.val := by
        by_contra h
        have : n - j.val = 0 := by omega
        simp only [this, Nat.cast_zero, mul_zero] at hMul
        linarith
      exact_mod_cast this
    have hD : 0 < β * ((n - j.val : ℕ) : ℝ) + 2 * δ - 1 := by linarith
    have hB : 0 < β * ((n + 1 - j.val : ℕ) : ℝ) := mul_pos hβ hRankPos
    calc
      _ ≤ 4 / (β * ((n + 1 - j.val : ℕ) : ℝ)) := by
        apply (div_le_div_iff₀ hD hB).mpr
        rw [hRank]
        nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hr)]
      _ ≤ _ := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hRankPos.le

end SineBetaMom

end
