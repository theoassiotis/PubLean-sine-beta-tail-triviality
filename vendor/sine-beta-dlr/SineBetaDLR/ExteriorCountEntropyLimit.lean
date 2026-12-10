module

public import SineBetaDLR.ExteriorCountSector

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

private theorem IsSolution.exteriorCountEntropy_moments_lt_top
    {q β L : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (hL : 0 < L) :
    candidatePeriodicErrorFirstMoment P L hL < ⊤ ∧
      randomCircularPeriodicMoment β (P : Measure Configuration) (fun γ => γ.count (box L)) < ⊤ ∧
      weightedDilationFirstMoment P L < ⊤ := by
  obtain ⟨hI, hLinear, _⟩ := hP.countDiscrepancies hq hq₂
  obtain ⟨C, hC, hVC⟩ := hLinear
  have hV₀ (t : ℝ) (ht : 0 ≤ t) :
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t) := by
    simpa only [sub_zero] using hVC 0 t ht
  have hv : boxCountDiscrepancySecondMoment P L ≠ ⊤ := by
    rw [boxCountDiscrepancySecondMoment_of_pos P hL]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV₀ L hL.le)
  have hs := hP.2.2.ae_simple
  refine ⟨(candidatePeriodicErrorFirstMoment_le_linear hP.1 hI hs hC hV₀ hL).trans_lt
    ENNReal.ofReal_lt_top, ?_, (weightedDilationFirstMoment_le hP.1 hI hC hV₀ hs hL).trans_lt
      (by finiteness)⟩
  apply randomCircularPeriodicMoment_lt_top hP.2.2.1 hV (P : Measure Configuration)
    (Configuration.measurable_count (measurableSet_box _))
  rw [hI.lintegral_count_box hL]
  exact ENNReal.ofReal_lt_top

/-- The averaged entropy on the exterior-and-count base is finite in each window
and is bounded by the actual real first moments. -/
theorem IsSolution.exteriorCountConditionalEntropy_finite_le
    {q β L : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    exteriorCountConditionalEntropy P β hL r < ⊤ ∧
      (exteriorCountConditionalEntropy P β hL r).toReal ≤
        (β / 2) * (candidatePeriodicErrorFirstMoment P L hL).toReal +
        (β / 2) * (randomCircularPeriodicMoment β (P : Measure Configuration)
          (fun γ => γ.count (box L))).toReal +
        β * (weightedDilationFirstMoment P L).toReal + β * boundaryTailMomentSum P β L := by
  obtain ⟨hI, hLinear, _⟩ := hP.countDiscrepancies hq hq₂
  obtain ⟨h₁, h₂, h₃⟩ := hP.exteriorCountEntropy_moments_lt_top hq hq₂ hV hL
  have hβ := hP.2.2.1
  have h := hP.2.2.exteriorCountConditionalEntropy_le_four_moments hL hP.1 hI hLinear
    (hV.linearCircularArcCountBound hβ) hr
  have ht₁ := ENNReal.mul_lt_top (a := ENNReal.ofReal (β / 2)) ENNReal.ofReal_lt_top h₁
  have ht₂ := ENNReal.mul_lt_top (a := ENNReal.ofReal (β / 2)) ENNReal.ofReal_lt_top h₂
  have ht₃ := ENNReal.mul_lt_top (a := ENNReal.ofReal β) ENNReal.ofReal_lt_top h₃
  have ht₄ := ENNReal.mul_lt_top (a := ENNReal.ofReal β) (b := ENNReal.ofReal (boundaryTailMomentSum P β L))
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have ht₁₂ := ENNReal.add_lt_top.mpr ⟨ht₁, ht₂⟩
  have ht₁₂₃ := ENNReal.add_lt_top.mpr ⟨ht₁₂, ht₃⟩
  have ht := ENNReal.add_lt_top.mpr ⟨ht₁₂₃, ht₄⟩
  refine ⟨h.trans_lt ht, ?_⟩
  have hh := ENNReal.toReal_mono ht.ne h
  rw [ENNReal.toReal_add ht₁₂₃.ne ht₄.ne, ENNReal.toReal_add ht₁₂.ne ht₃.ne,
    ENNReal.toReal_add ht₁.ne ht₂.ne] at hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hβ.le,
    ENNReal.toReal_ofReal (half_pos hβ).le,
    ENNReal.toReal_ofReal (boundaryTailMomentSum_nonneg P β L)] using hh

/-- Proposition 7.3 with conditioning on the exterior and the observed count. -/
theorem IsSolution.tendsto_normalized_exteriorCountConditionalEntropy
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (exteriorCountConditionalEntropy P β hL (r L hL)).toReal / L else 0) atTop (𝓝 0) := by
  obtain ⟨hI, hLinear, hSub⟩ := hP.countDiscrepancies hq hq₂
  have hβ := hP.2.2.1
  have hs := hP.2.2.ae_simple
  let A := fun L : ℝ => if hL : 0 < L then (candidatePeriodicErrorFirstMoment P L hL).toReal / L else 0
  let B := fun L : ℝ => (randomCircularPeriodicMoment β (P : Measure Configuration)
          (fun γ => γ.count (box L))).toReal / L
  let C := fun L : ℝ => (weightedDilationFirstMoment P L).toReal / L
  let D := fun L : ℝ => boundaryTailMomentSum P β L / L
  have hA : Tendsto A atTop (𝓝 0) :=
    candidatePeriodicErrorFirstMoment_toReal_sublinear hP.1 hI hs hLinear hSub
  have hB : Tendsto B atTop (𝓝 0) :=
    randomCircularPeriodicMoment_count_box_sublinear hβ hV hI
  have hC : Tendsto C atTop (𝓝 0) := weightedDilationFirstMoment_toReal_sublinear hP.1 hI hLinear hSub hs
  have hD : Tendsto D atTop (𝓝 0) :=
    boundaryTailMomentSum_sublinear hβ hP.1 hI hLinear hSub (hV.linearCircularArcCountBound hβ)
  have hUpper : Tendsto (fun L => (β / 2) * A L + (β / 2) * B L + β * C L + β * D L) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((hA.const_mul (β / 2)).add (hB.const_mul (β / 2))).add (hC.const_mul β)).add (hD.const_mul β)
  apply squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
    have h := (hP.exteriorCountConditionalEntropy_finite_le hq hq₂ hV hL (hr L hL)).2
    apply (div_le_div_of_nonneg_right h hL.le).trans_eq
    simp only [A, B, C, D, dite_eq_left hL]
    ring

/-- Equations (64)–(66) give the same normalized gap entropy through the
exterior-and-count disintegration. -/
theorem IsSolution.tendsto_normalizedNeutralGapEntropy_of_exteriorCount
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j) :
    Tendsto (normalizedNeutralGapEntropy P β) atTop (𝓝 0) := by
  have hβ := hP.2.2.1
  have hE := hP.tendsto_normalized_exteriorCountConditionalEntropy hq hq₂ hV r hr
  have hLimit := (ENNReal.continuous_ofReal.tendsto 0).comp
    (by simpa only [mul_zero] using hE.const_mul (2 / β))
  simp only [Function.comp_def, ENNReal.ofReal_zero] at hLimit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [normalizedNeutralGapEntropy, dite_eq_left hL, dite_eq_left hL]
  let H := exteriorCountConditionalEntropy P β hL (r L hL)
  have hFinite : H < ⊤ := (hP.exteriorCountConditionalEntropy_finite_le hq hq₂ hV hL (hr L hL)).1
  have hS := hP.2.2.tsum_weighted_klDiv_gap_le_exteriorCountEntropy hL (hr L hL)
  apply (ENNReal.div_le_div_right (mul_le_mul' (le_refl 2) hS) _).trans_eq
  change (2 : ℝ≥0∞) * H / ENNReal.ofReal (β * L) = ENNReal.ofReal ((2 / β) * (H.toReal / L))
  conv_lhs => rw [← ENNReal.ofReal_toReal hFinite.ne]
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_div_of_pos (mul_pos hβ hL)]
  congr 1
  field_simp

theorem IsSolution.exists_cyclicGapTransportFamily_of_exteriorCount
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (hB : CircularGapBregmanTransport β) :
    Nonempty (CyclicGapTransportFamily P β) := by
  have hR (L : ℝ) (hL : 0 < L) : ∃ r : ℕ → Configuration,
      ∀ j, r j ∈ Configuration.fibre (box L) j := by
    obtain ⟨r, hr⟩ := exists_simple_fibre_reference (intervalWindow L hL)
    exact ⟨r, fun j => (hr j).1⟩
  choose r hr using hR
  apply exists_cyclicGapTransportFamily_of_gapEntropy hP.2.2.1 hB ?_
    (hP.tendsto_normalizedNeutralGapEntropy_of_exteriorCount hq hq₂ hV r hr)
  intro L hL j
  exact klDiv_averagedNeutralGapLaw_lt_top_of_weighted hP.2.2.1 hL
    (hP.2.2.tsum_weighted_klDiv_gap_le_exteriorCountEntropy hL (hr L hL))
    (hP.exteriorCountConditionalEntropy_finite_le hq hq₂ hV hL (hr L hL)).1 j

end

end SineBetaDLR

end
