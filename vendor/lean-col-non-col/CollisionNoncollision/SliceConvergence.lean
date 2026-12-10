module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! Subsequence extraction for the slice graph limits in
arXiv:2607.22333v1, Lemma 3.2. A summable subsequence of total nonnegative
errors yields vanishing slice errors almost everywhere. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- Vanishing nonnegative integrals admit a subsequence vanishing a.e.
The proof selects geometrically summable integral errors and integrates
the series before extracting its a.e. finite values. -/
theorem exists_subseq_ae_tendsto_zero_of_lintegral_tendsto_zero
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {e : ℕ → α → ℝ≥0∞}
    (he : ∀ n, AEMeasurable (e n) μ)
    (hlim : Tendsto (fun n => ∫⁻ x, e n x ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => e (ns n) x) atTop (𝓝 0) := by
  have hsmall (n : ℕ) : ∀ᶠ k in atTop,
      (∫⁻ x, e k x ∂μ) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    apply ENNReal.tendsto_nhds_zero.1 hlim
    exact pos_iff_ne_zero.2 (pow_ne_zero n (by norm_num))
  obtain ⟨ns, hns, hbound⟩ := Filter.extraction_forall_of_eventually hsmall
  have hsum : (∑' n, ∫⁻ x, e (ns n) x ∂μ) ≤ 2 := by
    exact (ENNReal.tsum_le_tsum hbound).trans_eq ENNReal.tsum_geometric_two
  have hsumint : (∫⁻ x, ∑' n, e (ns n) x ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => he (ns n))]
    exact hsum.trans_lt (by norm_num)
  refine ⟨ns, hns, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun n => he (ns n))) hsumint.ne] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

/-- Tonelli converts vanishing product errors into vanishing inner errors
along one subsequence, for almost every first coordinate. This is the
slice extraction needed before applying the weighted graph-limit trace
bound. Neither the errors nor their individual integrals must be finite
everywhere. -/
theorem exists_subseq_ae_inner_lintegral_tendsto_zero
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [SFinite ν] {e : ℕ → α × γ → ℝ≥0∞}
    (he : ∀ n, AEMeasurable (e n) (μ.prod ν))
    (hlim : Tendsto (fun n => ∫⁻ p, e n p ∂(μ.prod ν)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => ∫⁻ y, e (ns n) (x, y) ∂ν) atTop (𝓝 0) := by
  apply exists_subseq_ae_tendsto_zero_of_lintegral_tendsto_zero
    (fun n => (he n).lintegral_prod_right')
  simpa only [lintegral_prod _ (he _)] using hlim

/-- Function and derivative errors can be combined before extraction, so
both slice error integrals converge along the same subsequence. -/
theorem exists_subseq_ae_two_inner_lintegrals_tendsto_zero
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [SFinite ν]
    {e d : ℕ → α × γ → ℝ≥0∞}
    (he : ∀ n, AEMeasurable (e n) (μ.prod ν))
    (hd : ∀ n, AEMeasurable (d n) (μ.prod ν))
    (hlim : Tendsto (fun n => ∫⁻ p, e n p + d n p ∂(μ.prod ν)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => ∫⁻ y, e (ns n) (x, y) ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ y, d (ns n) (x, y) ∂ν) atTop (𝓝 0) := by
  obtain ⟨ns, hns, hae⟩ := exists_subseq_ae_inner_lintegral_tendsto_zero
    (fun n => (he n).add (hd n)) hlim
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with x hx
  constructor
  · apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hx ε hε] with n hn
    exact (lintegral_mono fun y => le_add_right le_rfl).trans hn
  · apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hx ε hε] with n hn
    exact (lintegral_mono fun y => le_add_left le_rfl).trans hn

end
end CollisionNoncollision
