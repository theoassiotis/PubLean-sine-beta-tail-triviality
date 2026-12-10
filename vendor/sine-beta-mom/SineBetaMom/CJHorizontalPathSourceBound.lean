module

public import SineBetaMom.CJHorizontalPathVertical
public import SineBetaMom.CJHorizontalPathWeightedConditional
public import SineBetaMom.CJHorizontalPathHybrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

theorem cjHorizontal_source_weight_pos {n k : ℕ} {t : ℝ} (hk : k < n + 1) :
    0 < cjVerticalSourceBase n k ^ t :=
  Real.rpow_pos_of_pos (cjVerticalSourceBase_pos (by omega)) _

theorem cjHorizontal_source_weight_antitone {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ∀ k < (n + 1) - 1,
      cjVerticalSourceBase n (k + 1) ^ t ≤ cjVerticalSourceBase n k ^ t := by
  intro k hk
  have hkn : k + 1 ≤ n := by omega
  apply Real.rpow_le_rpow (cjVerticalSourceBase_pos hkn).le _ ht
  unfold cjVerticalSourceBase
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hN.le
  exact_mod_cast (show k ≤ k + 1 by omega)

/-- The rank-uniform horizontal estimate on a deterministic vertical good
set. It applies to the fixed-strip hybrid row for every β>0 and δ≥0,
including the terminal Cauchy coordinate at δ=0. -/
theorem cjHorizontal_hybrid_source_good_bound {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {β δ T p q t K R : ℝ} {L n : ℕ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hL : 2 ≤ β * (L : ℝ))
    (hp : 0 < p) (hp₁ : p ≤ 1) (hGap : p ≤ 2 * (q - t)) (ht : 0 ≤ t) (hR : 0 < R)
    (c : Y → Fin (n + 1) → ℝ) (hc : ∀ j, Measurable (fun y => c y j))
    {A : Set Y} (hA : MeasurableSet A)
    (hCoeff : ∀ y ∈ A, ∀ j, c y j ^ (2 : ℕ) ≤
      4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * q)) :
    μ.prod (Measure.pi fun j : Fin (n + 1) => cjHorizontalHybridLaw β δ T L j)
      {a | a.1 ∈ A ∧ ∃ k < n + 1,
        R * cjVerticalSourceBase n k ^ t ≤
          |cjHorizontalPartial (c a.1) (n + 1) a.2 - cjHorizontalPartial (c a.1) k a.2|} ≤
      ENNReal.ofReal (64 * K ^ (2 : ℕ) * (4 / β + T ^ (2 : ℕ) * (L : ℝ)) /
        (p * R ^ (2 : ℕ))) := by
  let ν (j : Fin (n + 1)) := cjHorizontalHybridLaw β δ T L j
  let _ (j : Fin (n + 1)) := cjHorizontalHybridLaw_isProbabilityMeasure hβ hδ T L j
  have hBound := cjHorizontal_conditional_weighted_maximal (μ := μ) ν
    (memLp_id_cjHorizontalHybridLaw hβ hδ hT hL)
    (cjHorizontalHybridLaw_mean_zero β δ T L)
    (fun k => cjVerticalSourceBase n k ^ t)
    (fun _ hk => cjHorizontal_source_weight_pos hk)
    (cjHorizontal_source_weight_antitone ht) c hc hA hR
    (V := 4 * K ^ (2 : ℕ) * (4 / β + T ^ (2 : ℕ) * (L : ℝ)) / p) ?_
  · apply hBound.trans_eq
    congr 1
    field_simp
    ring
  · intro y hy
    have hV := cjHorizontal_weighted_variance_le (Nat.succ_pos n) hp hp₁ hGap
      (show 0 ≤ 4 / β + T ^ (2 : ℕ) * (L : ℝ) by positivity)
      (c y) (fun j => ∫ x, x ^ (2 : ℕ) ∂ν j)
      (fun j => integral_nonneg fun x => sq_nonneg x)
      (cjHorizontalHybridLaw_variance_le hβ hδ hT hL) (hCoeff y hy)
    simpa only [cjHorizontalMeshBase_eq_source] using hV

end SineBetaMom

end
