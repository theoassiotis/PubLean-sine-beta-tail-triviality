module

public import SineBetaMom.CJHorizontalPathCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

noncomputable def cjHorizontalLowRankMoment (β δ : ℝ) (r : ℕ) : ℝ :=
  ∫ x, |x| ^ (1 / 2 : ℝ) ∂cjPearsonLaw (β * (r : ℝ) / 2 + δ + 1)

theorem cjHorizontalLowRankMoment_nonneg (β δ : ℝ) (r : ℕ) :
    0 ≤ cjHorizontalLowRankMoment β δ r :=
  integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _

/-- The exact finite unsafe strip can be removed with a rank-uniform error.
The safe order 1/2 is valid even at the δ=0 Cauchy endpoint. -/
theorem cjHorizontalHybridMap_changed_moment_bound {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : 0 < T) (L n : ℕ) :
    (Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
      {z | cjHorizontalHybridMap T L z ≠ z} ≤
      ENNReal.ofReal ((∑ r : Fin L, cjHorizontalLowRankMoment β δ r.val) / T ^ (1 / 2 : ℝ)) := by
  apply (cjHorizontalHybridMap_changed_le hβ hδ T L n).trans
  have hNon (r : Fin L) : 0 ≤ cjHorizontalLowRankMoment β δ r.val / T ^ (1 / 2 : ℝ) :=
    div_nonneg (cjHorizontalLowRankMoment_nonneg _ _ _) (Real.rpow_nonneg hT.le _)
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun r _ => hNon r)]
  apply Finset.sum_le_sum
  intro r _
  let m := β * (r.val : ℝ) / 2 + δ + 1
  have hm : 1 ≤ m := by
    dsimp [m]
    have : 0 ≤ β * (r.val : ℝ) / 2 := by positivity
    linarith
  let _ := cjPearsonLaw_isProbabilityMeasure hm
  have hMoment := (cjHorizontal_endpoint_fractional_moment hm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).2
  have hTail := cjHorizontal_endpoint_fractional_tail hm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hT
  rw [← hMoment] at hTail
  calc
    _ ≤ cjPearsonLaw m {x | T ≤ |x|} := measure_mono (by
      intro x hx
      change T < |x| at hx
      change T ≤ |x|
      exact hx.le)
    _ = ENNReal.ofReal ((cjPearsonLaw m).real {x | T ≤ |x|}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hTail

/-- No unresolved uniform-integrability premise remains for clipping the
unsafe strip: for each fixed β,δ,L its error vanishes uniformly in n. -/
theorem cjHorizontalHybridMap_uniform_approximation {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (L : ℕ) :
    ∀ η : ℝ, 0 < η → ∃ T : ℝ, 1 ≤ T ∧ ∀ n,
      (Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
        {z | cjHorizontalHybridMap T L z ≠ z} ≤ ENNReal.ofReal η := by
  intro η hη
  have hLim : Tendsto (fun T : ℝ =>
      (∑ r : Fin L, cjHorizontalLowRankMoment β δ r.val) / T ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_div_atTop _
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hLim.eventually (eventually_lt_nhds hη))
  refine ⟨max 1 T₀, le_max_left _ _, fun n => ?_⟩
  exact (cjHorizontalHybridMap_changed_moment_bound hβ hδ
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) L n).trans
    (ENNReal.ofReal_le_ofReal (hT₀ _ (le_max_right _ _)).le)

end SineBetaMom

end
