module

public import SineBetaDLR.CyclicGapCurvature
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- A strictly positive coercivity constant for ratio costs away from `1`. -/
def gapRatioCostGap (δ : ℝ) : ℝ :=
  min (δ ^ 2/4) ((Real.sqrt (1 + δ)-1)^2)

theorem gapRatioCostGap_pos {δ : ℝ} (hδ : 0 < δ) : 0 < gapRatioCostGap δ := by
  apply lt_min
  · positivity
  · apply sq_pos_of_pos
    have he : Real.sqrt (1 : ℝ) < Real.sqrt (1 + δ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    norm_num at he
    linarith

/-- A useful elementary lower bound, independent of the cyclic potential. -/
theorem gapRatioCost_ge_sqrt_sq {q : ℝ} (hq : 0 < q) :
    (Real.sqrt q - 1)^2 ≤ gapRatioCost q := by
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq)
  rw [Real.log_sqrt hq.le] at hs
  have he := Real.sq_sqrt hq.le
  dsimp [gapRatioCost]
  nlinarith

/-- The ratio cost has a uniform positive lower bound away from ratio `1`. -/
theorem gapRatioCost_ge_away {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (haway : δ ≤ |q - 1|) : gapRatioCostGap δ ≤ gapRatioCost q := by
  apply le_trans _ (gapRatioCost_ge_sqrt_sq hq)
  by_cases hq1 : 1 ≤ q
  · have hsq : Real.sqrt (1 + δ) ≤ Real.sqrt q := by
      apply Real.sqrt_le_sqrt
      rw [abs_of_nonneg (by linarith : 0 ≤ q - 1)] at haway
      linarith
    have hone : 1 ≤ Real.sqrt (1 + δ) := by
      have he := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + δ by linarith)
      simpa only [Real.sqrt_one] using he
    apply (min_le_right _ _).trans
    nlinarith [Real.sqrt_nonneg q]
  · have hroot : Real.sqrt q ≤ 1 := by
      have he := Real.sqrt_le_sqrt (le_of_not_ge hq1)
      simpa only [Real.sqrt_one] using he
    have hsq := Real.sq_sqrt hq.le
    have hδroot : δ / 2 ≤ 1-Real.sqrt q := by
      rw [abs_of_nonpos (by linarith : q - 1 ≤ 0)] at haway
      nlinarith [sq_nonneg (Real.sqrt q - 1)]
    apply (min_le_left _ _).trans
    nlinarith

/-- On a bounded positive first coordinate, an absolute difference forces a
uniform positive ratio cost. -/
theorem gapRatioCost_ge_of_coordinate_difference {x y ε M : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε) (hM : 0 < M) (hxM : x ≤ M)
    (hd : ε < |y - x|) : gapRatioCostGap (ε / M) ≤ gapRatioCost (y / x) := by
  apply gapRatioCost_ge_away (div_pos hε hM) (div_pos hy hx)
  rw [div_sub_one hx.ne', abs_div, abs_of_pos hx]
  apply (div_le_div_iff₀ hM hx).mpr
  calc
    ε * x ≤ ε * M := mul_le_mul_of_nonneg_left hxM hε.le
    _ ≤ |y - x| * M := mul_le_mul_of_nonneg_right hd.le hM.le

theorem measurable_gapRatioCost : Measurable gapRatioCost :=
  (measurable_id.sub_const 1).sub Real.measurable_log

/-- Markov's inequality with a cutoff on the first coordinate. This is the
statistical coercivity step behind equation (68). -/
theorem measure_coordinate_difference_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hpos : ∀ᵐ ω ∂μ, 0 < X ω ∧ 0 < Y ω) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    μ {ω | ε < |Y ω - X ω|} ≤ μ {ω | M < X ω} +
      (∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y ω / X ω)) ∂μ) /
        ENNReal.ofReal (gapRatioCostGap (ε / M)) := by
  let c := gapRatioCostGap (ε / M)
  have hc : 0 < c := gapRatioCostGap_pos (div_pos hε hM)
  have hf : Measurable (fun ω => ENNReal.ofReal (gapRatioCost (Y ω / X ω))) :=
    (measurable_gapRatioCost.comp (hY.div hX)).ennreal_ofReal
  have hsub : {ω | ε < |Y ω - X ω|} ≤ᵐ[μ]
      ({ω | M < X ω} ∪ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (gapRatioCost (Y ω / X ω))}) := by
    filter_upwards [hpos] with ω hω
    intro hd
    by_cases hlarge : M < X ω
    · exact Or.inl hlarge
    · apply Or.inr
      exact ENNReal.ofReal_le_ofReal
        (gapRatioCost_ge_of_coordinate_difference hω.1 hω.2 hε hM (le_of_not_gt hlarge) hd)
  calc
    _ ≤ μ ({ω | M < X ω} ∪ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (gapRatioCost (Y ω / X ω))}) :=
      measure_mono_ae hsub
    _ ≤ μ {ω | M < X ω} + μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (gapRatioCost (Y ω / X ω))} :=
      measure_union_le _ _
    _ ≤ _ := by
      gcongr 1
      exact meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top

/-- Tightness above along a filter, in exactly the form needed for the cutoff
argument. No lower-tail assumption is necessary for positive coordinates. -/
def UpperTailTightAlong {ι Ω : Type*} [MeasurableSpace Ω] (l : Filter ι)
    (μ : ι → Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, μ i {ω | M < X i ω} ≤ δ

/-- A common finite first-coordinate marginal supplies the needed uniform
tightness automatically. -/
theorem upperTailTightAlong_of_common_law {ι Ω : Type*} [MeasurableSpace Ω]
    (l : Filter ι) (μ : ι → Measure Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hlaw : ∀ i, (μ i).map (X i) = ν) : UpperTailTightAlong l μ X := by
  have hinter : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    linarith [hx n]
  have ht : Tendsto (fun n : ℕ => ν (Ioi (n : ℝ))) atTop (𝓝 0) := by
    have he := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Ioi (n : ℝ))
      (fun n => measurableSet_Ioi.nullMeasurableSet)
      (fun i j hij => Ioi_subset_Ioi (Nat.cast_le.mpr hij)) ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hinter, measure_empty] using he
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp ht δ hδ)
  refine ⟨((N + 1 : ℕ) : ℝ), by positivity, Eventually.of_forall (fun i => ?_)⟩
  change μ i ((X i) ⁻¹' Ioi ((N + 1 : ℕ) : ℝ)) ≤ δ
  rw [← Measure.map_apply (hX i) measurableSet_Ioi, hlaw i]
  exact hN (N + 1) (by omega)

/-- Vanishing ratio cost and tight first coordinates force convergence of the
coordinate difference in probability, even for varying coupling laws. -/
theorem tendsto_measure_coordinate_difference_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {μ : ι → Measure Ω} {X Y : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hpos : ∀ i, ∀ᵐ ω ∂μ i, 0 < X i ω ∧ 0 < Y i ω)
    (htight : UpperTailTightAlong l μ X)
    (hcost : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y i ω / X i ω)) ∂μ i) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ε < |Y i ω - X i ω|}) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨M, hM, htail⟩ := htight (δ / 2) hhalf
  have hc : ENNReal.ofReal (gapRatioCostGap (ε / M)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (gapRatioCostGap_pos (div_pos hε hM))
  have hd : Tendsto (fun i =>
      (∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y i ω / X i ω)) ∂μ i) /
        ENNReal.ofReal (gapRatioCostGap (ε / M))) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using
      ENNReal.Tendsto.mul_const (b := (ENNReal.ofReal (gapRatioCostGap (ε / M)))⁻¹)
        hcost (Or.inr (by simp [hc]))
  have hsmall := ENNReal.tendsto_nhds_zero.mp hd (δ / 2) hhalf
  filter_upwards [htail, hsmall] with i hiTail hiSmall
  exact (measure_coordinate_difference_le (μ i) (hX i) (hY i) (hpos i) hε hM).trans
    ((add_le_add hiTail hiSmall).trans_eq (ENNReal.add_halves δ))

/-- The finite-block union bound with the explicit ratio-cost cutoff. -/
theorem measure_finiteBlock_difference_le {κ Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset κ) {X Y : κ → Ω → ℝ}
    (hX : ∀ i ∈ I, Measurable (X i)) (hY : ∀ i ∈ I, Measurable (Y i))
    (hpos : ∀ i ∈ I, ∀ᵐ ω ∂μ, 0 < X i ω ∧ 0 < Y i ω)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    μ {ω | ∃ i ∈ I, ε < |Y i ω - X i ω|} ≤
      ∑ i ∈ I, (μ {ω | M < X i ω} +
        (∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y i ω / X i ω)) ∂μ) /
          ENNReal.ofReal (gapRatioCostGap (ε / M))) := by
  calc
    _ = μ (⋃ i ∈ I, {ω | ε < |Y i ω - X i ω|}) := by
      apply congrArg μ
      ext ω
      simp
    _ ≤ ∑ i ∈ I, μ {ω | ε < |Y i ω - X i ω|} := measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      measure_coordinate_difference_le μ (hX i hi) (hY i hi) (hpos i hi) hε hM)

/-- A fixed finite block converges in probability when its individual first
coordinates are tight and its individual ratio costs vanish. -/
theorem tendsto_measure_finiteBlock_difference_zero {ι κ Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {μ : ι → Measure Ω} (I : Finset κ) {X Y : κ → ι → Ω → ℝ}
    (hX : ∀ k ∈ I, ∀ i, Measurable (X k i)) (hY : ∀ k ∈ I, ∀ i, Measurable (Y k i))
    (hpos : ∀ k ∈ I, ∀ i, ∀ᵐ ω ∂μ i, 0 < X k i ω ∧ 0 < Y k i ω)
    (htight : ∀ k ∈ I, UpperTailTightAlong l μ (X k))
    (hcost : ∀ k ∈ I, Tendsto (fun i =>
      ∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y k i ω / X k i ω)) ∂μ i) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ∃ k ∈ I, ε < |Y k i ω - X k i ω|}) l (𝓝 0) := by
  have hs := tendsto_finsetSum I (fun k hk =>
    tendsto_measure_coordinate_difference_zero (hX k hk) (hY k hk) (hpos k hk)
      (htight k hk) (hcost k hk) hε)
  simp only [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun i => bot_le)
  intro i
  calc
    _ = μ i (⋃ k ∈ I, {ω | ε < |Y k i ω - X k i ω|}) := by
      apply congrArg (μ i)
      ext ω
      simp
    _ ≤ _ := measure_biUnion_finset_le _ _

/-- A vanishing total ratio cost on a fixed block suffices for blockwise
convergence in probability. -/
theorem tendsto_measure_finiteBlock_difference_zero_of_sum_cost
    {ι κ Ω : Type*} [MeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω}
    (I : Finset κ) {X Y : κ → ι → Ω → ℝ}
    (hX : ∀ k ∈ I, ∀ i, Measurable (X k i)) (hY : ∀ k ∈ I, ∀ i, Measurable (Y k i))
    (hpos : ∀ k ∈ I, ∀ i, ∀ᵐ ω ∂μ i, 0 < X k i ω ∧ 0 < Y k i ω)
    (htight : ∀ k ∈ I, UpperTailTightAlong l μ (X k))
    (hcost : Tendsto (fun i => ∑ k ∈ I,
      ∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y k i ω / X k i ω)) ∂μ i) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => μ i {ω | ∃ k ∈ I, ε < |Y k i ω - X k i ω|}) l (𝓝 0) := by
  apply tendsto_measure_finiteBlock_difference_zero I hX hY hpos htight (fun k hk => ?_) hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost
    (fun i => bot_le)
  intro i
  exact Finset.single_le_sum
    (f := fun k => ∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y k i ω / X k i ω)) ∂μ i)
    (fun j hj => bot_le) hk

end
end SineBetaDLR
end
