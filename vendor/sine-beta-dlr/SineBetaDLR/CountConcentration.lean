module

public import SineBetaDLR.DilationMoments
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The particle count divided by the box length. -/
def boxCountRatio (L : ℝ) (γ : Configuration) : ℝ := (γ.count (box L) : ℝ) / L

theorem measurable_boxCountRatio (L : ℝ) : Measurable (boxCountRatio L) :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count (measurableSet_box L))).div_const L

theorem boxCountRatio_nonneg {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    0 ≤ boxCountRatio L γ := div_nonneg (Nat.cast_nonneg _) hL.le

theorem boxCountRatio_sub_one {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    boxCountRatio L γ - 1 = boxCountDiscrepancy L γ / L := by
  rw [boxCountRatio, boxCountDiscrepancy, max_eq_left hL.le]
  field_simp [hL.ne']

/-- The normalized second moment. -/
def countRatioSecondMoment (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, ENNReal.ofReal ((boxCountRatio L γ - 1)^2) ∂(P : Measure Configuration)

theorem countRatioSecondMoment_eq {P : PointProcess} {L : ℝ} (hL : 0 < L) :
    countRatioSecondMoment P L = ENNReal.ofReal (1 / L ^ 2) * boxCountDiscrepancySecondMoment P L := by
  have hf : Measurable (fun γ => ENNReal.ofReal ((boxCountDiscrepancy L γ)^2)) :=
    ((measurable_boxCountDiscrepancy L).pow_const 2).ennreal_ofReal
  rw [countRatioSecondMoment]
  simp_rw [boxCountRatio_sub_one hL, div_pow, div_eq_mul_inv,
    mul_comm ((boxCountDiscrepancy L _)^2), ← one_div,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / L ^ 2)]
  rw [lintegral_const_mul _ hf]
  simp only [one_mul, boxCountDiscrepancySecondMoment]

theorem countRatioSecondMoment_le {P : PointProcess} {C : ℝ} (_hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) : countRatioSecondMoment P L ≤ ENNReal.ofReal (C / L) := by
  rw [countRatioSecondMoment_eq hL, boxCountDiscrepancySecondMoment_of_pos P hL]
  calc
    _ ≤ ENNReal.ofReal (1 / L ^ 2) * ENNReal.ofReal (C * L) := by gcongr; exact hV L hL.le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / L ^ 2)]
      congr 1
      field_simp [hL.ne']

/-- Chebyshev's inequality for the count/length ratio. -/
theorem measure_boxCountRatio_deviation_le {P : PointProcess} {L ε : ℝ}
    (hε : 0 < ε) :
    (P : Measure Configuration) {γ | ε < |boxCountRatio L γ - 1|} ≤
      countRatioSecondMoment P L / ENNReal.ofReal (ε ^ 2) := by
  have hf : Measurable (fun γ => ENNReal.ofReal ((boxCountRatio L γ - 1)^2)) :=
    (((measurable_boxCountRatio L).sub_const 1).pow_const 2).ennreal_ofReal
  calc
    _ ≤ (P : Measure Configuration) {γ | ENNReal.ofReal (ε ^ 2) ≤
        ENNReal.ofReal ((boxCountRatio L γ - 1)^2)} := by
      apply measure_mono
      intro γ hγ
      apply ENNReal.ofReal_le_ofReal
      have he := (sq_le_sq₀ hε.le (abs_nonneg (boxCountRatio L γ - 1))).mpr hγ.le
      simpa only [sq_abs] using he
    _ ≤ _ := meas_ge_le_lintegral_div hf.aemeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hε)) ENNReal.ofReal_ne_top

theorem measure_boxCountRatio_deviation_le_linear {P : PointProcess} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    (P : Measure Configuration) {γ | ε < |boxCountRatio L γ - 1|} ≤
      ENNReal.ofReal (C/(ε ^ 2 * L)) := by
  apply (measure_boxCountRatio_deviation_le hε).trans
  calc
    _ ≤ ENNReal.ofReal (C / L) / ENNReal.ofReal (ε ^ 2) :=
      ENNReal.div_le_div_right (countRatioSecondMoment_le hC hV hL) _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
      congr 1
      ring

private theorem tendsto_ofReal_const_div (a : ℝ) :
    Tendsto (fun L : ℝ => ENNReal.ofReal (a/L)) atTop (𝓝 0) := by
  simpa only [ENNReal.ofReal_zero, Function.comp_def, id_eq] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_id.const_div_atTop a)

/-- `N_L/L` converges to one in probability under the linear discrepancy
bound. Stationarity and intensity are not needed at this step. -/
theorem boxCountRatio_tendsto_one_in_probability {P : PointProcess} (hV : LinearCountDiscrepancy P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℝ => (P : Measure Configuration) {γ | ε < |boxCountRatio L γ - 1|})
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hV⟩ := hV
  have hu : Tendsto (fun L : ℝ => ENNReal.ofReal (C/(ε ^ 2 * L))) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div] using tendsto_ofReal_const_div (C/ε ^ 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun L => bot_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  apply measure_boxCountRatio_deviation_le_linear hC (fun t ht => ?_) hL hε
  simpa only [sub_zero] using hV 0 t ht

/-- The exact count thresholds of the bad sector. -/
def badCountSector (L : ℝ) (γ : Configuration) : Prop :=
  (γ.count (box L) : ℝ) < L / 2 ∨ 2 * L < (γ.count (box L) : ℝ)

/-- The good sector also excludes the counts zero, one, and two. -/
def goodCountSector (L : ℝ) (γ : Configuration) : Prop :=
  3 ≤ γ.count (box L) ∧ L / 2 ≤ (γ.count (box L) : ℝ) ∧ (γ.count (box L) : ℝ) ≤ 2 * L

theorem measurableSet_badCountSector (L : ℝ) : MeasurableSet {γ | badCountSector L γ} := by
  have hn : Measurable (fun γ : Configuration => (γ.count (box L) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count (measurableSet_box L))
  exact (measurableSet_lt hn measurable_const).union (measurableSet_lt measurable_const hn)

theorem measurableSet_goodCountSector (L : ℝ) : MeasurableSet {γ | goodCountSector L γ} := by
  have hn := Configuration.measurable_count (measurableSet_box L)
  have hr : Measurable (fun γ : Configuration => (γ.count (box L) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hn
  exact (measurableSet_le measurable_const hn).inter
    ((measurableSet_le measurable_const hr).inter (measurableSet_le hr measurable_const))

theorem badCountSector_iff_ratio {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    badCountSector L γ ↔ boxCountRatio L γ < 1 / 2 ∨ 2 < boxCountRatio L γ := by
  rw [badCountSector, boxCountRatio, div_lt_iff₀ hL, lt_div_iff₀ hL]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr h

private theorem ratio_bad_abs {r : ℝ} (hr : r < 1 / 2 ∨ 2 < r) : (1 / 2 : ℝ) < |r - 1| := by
  rcases hr with hr | hr
  · rw [abs_of_nonpos (by linarith : r - 1 ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ r - 1)]
    linarith

private theorem ratio_bad_weight_le_sq {r : ℝ} (_hr0 : 0 ≤ r) (hr : r < 1 / 2 ∨ 2 < r) :
    r ≤ 2 * (r - 1)^2 := by
  rcases hr with hr | hr
  · nlinarith [mul_nonneg (show 0 ≤ 1 / 2-r by linarith) (show 0 ≤ 2-r by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ r - 1 / 2 by linarith) (show 0 ≤ r-2 by linarith)]

/-- The size-biased error, with count zero contributing exactly zero. -/
def badCountWeightedTerm (L : ℝ) (γ : Configuration) : ℝ≥0∞ :=
  if badCountSector L γ then ENNReal.ofReal (boxCountRatio L γ) else 0

def countWeightedBadSectorMass (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, badCountWeightedTerm L γ ∂(P : Measure Configuration)

def countWeightedGoodSectorError (P : PointProcess) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ γ, if goodCountSector L γ then 0 else ENNReal.ofReal (boxCountRatio L γ) ∂(P : Measure Configuration)

theorem measurable_badCountWeightedTerm (L : ℝ) : Measurable (badCountWeightedTerm L) :=
  Measurable.ite (measurableSet_badCountSector L) (measurable_boxCountRatio L).ennreal_ofReal measurable_const

@[simp] theorem badCountWeightedTerm_zero_of_count_zero {L : ℝ} {γ : Configuration}
    (hn : γ.count (box L) = 0) : badCountWeightedTerm L γ = 0 := by
  simp [badCountWeightedTerm, boxCountRatio, hn]

theorem badCountWeightedTerm_le {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    badCountWeightedTerm L γ ≤ 2 * ENNReal.ofReal ((boxCountRatio L γ - 1)^2) := by
  by_cases hb : badCountSector L γ
  · rw [badCountWeightedTerm, ite_eq_left hb]
    calc
      _ ≤ ENNReal.ofReal (2*(boxCountRatio L γ - 1)^2) := ENNReal.ofReal_le_ofReal
        (ratio_bad_weight_le_sq (boxCountRatio_nonneg hL γ) ((badCountSector_iff_ratio hL γ).mp hb))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · rw [badCountWeightedTerm, ite_eq_right hb]
    exact bot_le

/-- A direct second-moment bound is stronger than a Cauchy--Schwarz estimate
for these two exact bad-sector thresholds. -/
theorem countWeightedBadSectorMass_le {P : PointProcess} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    countWeightedBadSectorMass P L ≤ ENNReal.ofReal (2 * C / L) := by
  have hf : Measurable (fun γ => ENNReal.ofReal ((boxCountRatio L γ - 1)^2)) :=
    (((measurable_boxCountRatio L).sub_const 1).pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ γ, 2 * ENNReal.ofReal ((boxCountRatio L γ - 1)^2) ∂(P : Measure Configuration) :=
      lintegral_mono (badCountWeightedTerm_le hL)
    _ = 2 * countRatioSecondMoment P L := lintegral_const_mul _ hf
    _ ≤ 2 * ENNReal.ofReal (C / L) := by gcongr; exact countRatioSecondMoment_le hC hV hL
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

theorem measure_badCountSector_le {P : PointProcess} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t))
    {L : ℝ} (hL : 0 < L) :
    (P : Measure Configuration) {γ | badCountSector L γ} ≤ ENNReal.ofReal (4 * C / L) := by
  calc
    _ ≤ (P : Measure Configuration) {γ | (1 / 2 : ℝ) < |boxCountRatio L γ - 1|} := by
      apply measure_mono
      intro γ hγ
      exact ratio_bad_abs ((badCountSector_iff_ratio hL γ).mp hγ)
    _ ≤ ENNReal.ofReal (C/((1 / 2 : ℝ)^2 * L)) :=
      measure_boxCountRatio_deviation_le_linear hC hV hL (by norm_num)
    _ = _ := by congr 1; ring

theorem countWeightedBadSectorMass_tendsto_zero {P : PointProcess} (hV : LinearCountDiscrepancy P) :
    Tendsto (countWeightedBadSectorMass P) atTop (𝓝 0) := by
  obtain ⟨C, hC, hV⟩ := hV
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_ofReal_const_div (2 * C))
    (Eventually.of_forall (fun L => bot_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  apply countWeightedBadSectorMass_le hC (fun t ht => ?_) hL
  simpa only [sub_zero] using hV 0 t ht

theorem measure_badCountSector_tendsto_zero {P : PointProcess} (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => (P : Measure Configuration) {γ | badCountSector L γ}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hV⟩ := hV
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_ofReal_const_div (4 * C))
    (Eventually.of_forall (fun L => bot_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  apply measure_badCountSector_le hC (fun t ht => ?_) hL
  simpa only [sub_zero] using hV 0 t ht

/-- Counts below three are inside the strict lower bad sector for every
`L ≥ 6`. This includes the count-zero convention. -/
theorem count_lt_three_implies_lower_bad {L : ℝ} (hL : 6 ≤ L) (γ : Configuration)
    (hn : γ.count (box L) < 3) : (γ.count (box L) : ℝ) < L / 2 := by
  have htwo : γ.count (box L) ≤ 2 := by omega
  have he : (γ.count (box L) : ℝ) ≤ 2 := by exact_mod_cast htwo
  linarith

theorem not_goodCountSector_iff_bad {L : ℝ} (hL : 6 ≤ L) (γ : Configuration) :
    ¬ goodCountSector L γ ↔ badCountSector L γ := by
  simp only [goodCountSector, not_and_or, not_le, badCountSector]
  constructor
  · rintro (hn | hlo | hhi)
    · exact Or.inl (count_lt_three_implies_lower_bad hL γ hn)
    · exact Or.inl hlo
    · exact Or.inr hhi
  · rintro (hlo | hhi)
    · exact Or.inr (Or.inl hlo)
    · exact Or.inr (Or.inr hhi)

theorem countWeightedGoodSectorError_eq_bad {P : PointProcess} {L : ℝ} (hL : 6 ≤ L) :
    countWeightedGoodSectorError P L = countWeightedBadSectorMass P L := by
  apply lintegral_congr
  intro γ
  have he := not_goodCountSector_iff_bad hL γ
  by_cases hg : goodCountSector L γ
  · have hb : ¬ badCountSector L γ := by
      intro hb
      exact (he.mpr hb) hg
    simp [badCountWeightedTerm, hg, hb]
  · simp [badCountWeightedTerm, hg, he.mp hg]

/-- The full size-biased error outside the exact good sector vanishes. -/
theorem countWeightedGoodSectorError_tendsto_zero {P : PointProcess} (hV : LinearCountDiscrepancy P) :
    Tendsto (countWeightedGoodSectorError P) atTop (𝓝 0) := by
  apply (countWeightedBadSectorMass_tendsto_zero hV).congr'
  filter_upwards [eventually_ge_atTop (6 : ℝ)] with L hL
  exact (countWeightedGoodSectorError_eq_bad hL).symm

theorem measure_not_goodCountSector_tendsto_zero {P : PointProcess} (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => (P : Measure Configuration) {γ | ¬ goodCountSector L γ}) atTop (𝓝 0) := by
  apply (measure_badCountSector_tendsto_zero hV).congr'
  filter_upwards [eventually_ge_atTop (6 : ℝ)] with L hL
  congr 1
  ext γ
  exact (not_goodCountSector_iff_bad hL γ).symm

/-- Ordinary real probability version of count concentration. -/
theorem boxCountRatio_tendsto_one_in_probability_toReal {P : PointProcess}
    (hV : LinearCountDiscrepancy P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℝ => ((P : Measure Configuration)
      {γ | ε < |boxCountRatio L γ - 1|}).toReal) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (boxCountRatio_tendsto_one_in_probability hV hε)

theorem countWeightedBadSectorMass_toReal_tendsto_zero {P : PointProcess}
    (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => (countWeightedBadSectorMass P L).toReal) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (countWeightedBadSectorMass_tendsto_zero hV)

theorem countWeightedGoodSectorError_toReal_tendsto_zero {P : PointProcess}
    (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => (countWeightedGoodSectorError P L).toReal) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (countWeightedGoodSectorError_tendsto_zero hV)

end
end SineBetaDLR
end
