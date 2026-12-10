module

public import SineBetaMom.CJHorizontalPathTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Uniform tightness of the exact finite horizontal weighted maximum.
This holds for every real nonnegative tilt, every β>0, and every exponent
strictly below the vertical drift. -/
theorem cjHorizontal_source_uniform_tail {β δ t : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (ht : 0 < t) (htc : t < cjVerticalDriftRate β δ) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 1 ≤ R ∧ ∀ n,
      (cjVerticalSourceLaw β δ n).prod
        (Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
        {a | ∃ k < n + 1, R * cjVerticalSourceBase n k ^ t ≤
          |cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) (n + 1) a.2 -
            cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) k a.2|} ≤ ENNReal.ofReal η := by
  intro η hη
  let ε := (cjVerticalDriftRate β δ - t) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεc : ε < cjVerticalDriftRate β δ := by dsimp [ε]; linarith
  let p := min 1 (cjVerticalDriftRate β δ - t)
  have hp : 0 < p := lt_min (by norm_num) (by linarith)
  have hp₁ : p ≤ 1 := min_le_left _ _
  have hGap : p ≤ 2 * (cjVerticalDriftRate β δ - ε - t) := by
    have := min_le_right 1 (cjVerticalDriftRate β δ - t)
    dsimp [p, ε]
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / β)
  have hL' : 2 ≤ β * (L : ℝ) := by
    have := (div_lt_iff₀ hβ).mp hL
    nlinarith
  have hClipLim : Tendsto (fun T : ℝ =>
      (∑ r : Fin L, cjHorizontalLowRankMoment β δ r.val) / T ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_div_atTop _
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hClipLim.eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < η / 3)))
  let T := max 1 T₀
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hClip : (∑ r : Fin L, cjHorizontalLowRankMoment β δ r.val) / T ^ (1 / 2 : ℝ) ≤ η / 3 :=
    (hT₀ T (le_max_right _ _)).le
  obtain ⟨K, hK, hVertical⟩ := (cjProposition34_real hβ hδ hε hεc).2.2.1
    (η / 3) (by positivity)
  let D := 64 * K ^ (2 : ℕ) * (4 / β + T ^ (2 : ℕ) * (L : ℝ)) / p
  have hLim : Tendsto (fun R : ℝ => D / R ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℕ))).const_div_atTop D
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hLim.eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < η / 3)))
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R, le_max_left _ _, fun n => ?_⟩
  apply (cjHorizontal_source_tail hβ hδ hε hεc hT hL' hp hp₁ hGap ht.le
    (le_trans zero_le_one hK) hR).trans
  have hLast : 64 * K ^ (2 : ℕ) * (4 / β + T ^ (2 : ℕ) * (L : ℝ)) /
      (p * R ^ (2 : ℕ)) ≤ η / 3 := by
    have h := (hR₀ R (le_max_right _ _)).le
    dsimp [D] at h
    convert h using 1 <;> ring
  calc
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
      add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hClip) (hVertical n))
        (ENNReal.ofReal_le_ofReal hLast)
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end SineBetaMom

end
