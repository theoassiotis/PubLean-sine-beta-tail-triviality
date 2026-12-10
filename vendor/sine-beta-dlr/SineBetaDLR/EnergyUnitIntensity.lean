module

public import SineBetaDLR.FieldDensity
public import SineBetaDLR.ProcessEnergySemantics
public import SineBetaDLR.Intensity
public import SineBetaDLR.PlanarCutoffComparison
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SineBetaDLR
noncomputable section

/-- A measurable version of density one, using only countably many radii. -/
def NaturalCountDensityOne (γ : Configuration) : Prop :=
  Tendsto (fun n : ℕ => symmetricCountDensity γ (n : ℝ)) atTop (𝓝 1)

theorem measurable_symmetricCountDensity (R : ℝ) :
    Measurable (fun γ : Configuration => symmetricCountDensity γ R) :=
  ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count measurableSet_Icc)).div_const (2 * R)

theorem measurableSet_naturalCountDensityOne : MeasurableSet {γ | NaturalCountDensityOne γ} :=
  measurableSet_tendsto (𝓝 (1 : ℝ)) (fun n : ℕ => measurable_symmetricCountDensity n)

theorem naturalCountDensityOne_of_pointEnergy_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {γ : Configuration} (hγ : pointEnergy q γ < ⊤) : NaturalCountDensityOne γ :=
  (tendsto_symmetricCountDensity_of_pointEnergy_lt_top hq hq₂ hγ).comp tendsto_natCast_atTop_atTop

/-- The measurable failure event lies entirely in the infinite-energy sector. -/
theorem pointEnergy_eq_top_of_not_naturalCountDensityOne {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {γ : Configuration} (hγ : ¬NaturalCountDensityOne γ) : pointEnergy q γ = ⊤ := by
  by_contra h
  exact hγ (naturalCountDensityOne_of_pointEnergy_lt_top hq hq₂ (lt_top_iff_ne_top.mpr h))

/-- Finite positive energy expectation makes the measurable density event full,
without assuming measurability of the point-energy function. -/
theorem ae_naturalCountDensityOne_of_positive_part_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess)
    (hfinite : (∫⁻ γ, (pointEnergy q γ).toENNReal ∂(P : Measure Configuration)) < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ := by
  let bad : Set Configuration := {γ | ¬NaturalCountDensityOne γ}
  have hbad : MeasurableSet bad := measurableSet_naturalCountDensityOne.compl
  have hbound : (∫⁻ γ, bad.indicator (fun _ => (⊤ : ℝ≥0∞)) γ ∂(P : Measure Configuration)) < ⊤ := by
    apply lt_of_le_of_lt (lintegral_mono (fun γ => ?_)) hfinite
    by_cases hγ : γ ∈ bad
    · rw [indicator_of_mem hγ, pointEnergy_eq_top_of_not_naturalCountDensityOne hq hq₂ hγ]
      simp
    · rw [indicator_of_notMem hγ]
      exact bot_le
  rw [lintegral_indicator_const hbad] at hbound
  have hzero : (P : Measure Configuration) bad = 0 := by
    by_contra h
    simp [h] at hbound
  exact hzero

/-- The exact signed process-energy definition supplies the finite positive part
once its independently proved universal lower bound is available. -/
theorem ae_naturalCountDensityOne_of_processEnergy_lt_top_of_comparison {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (C : ℝ)
    (hcomparison : ∀ (γ : Configuration) (E : Plane → Plane), LocallyLq q E →
      DivergenceCompatible γ E → PlanarCutoffComparison γ E C)
    (hfinite : processEnergy q P < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ := by
  apply ae_naturalCountDensityOne_of_positive_part_lt_top hq hq₂ P
  exact (processEnergy_lt_top_iff q P (electricCutoffLowerBound C)
    (fun γ => pointEnergy_ge_of_planarCutoffComparison q γ C (hcomparison γ))).mp hfinite

theorem ae_naturalCountDensityOne_of_processEnergy_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hfinite : processEnergy q P < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ := by
  apply ae_naturalCountDensityOne_of_positive_part_lt_top hq hq₂ P
  exact (processEnergy_lt_top_iff q P (electricCutoffLowerBound 4)
    (pointEnergy_ge_electricCutoffLowerBound hq hq₂)).mp hfinite

/-- Integer radii determine the full centered density because interval counts
are monotone. Floor and ceiling preserve the two closed endpoint conventions. -/
theorem NaturalCountDensityOne.tendsto_symmetricCountDensity {γ : Configuration}
    (hγ : NaturalCountDensityOne γ) : Tendsto (symmetricCountDensity γ) atTop (𝓝 1) := by
  have hcount {a b : ℝ} (hab : a ≤ b) :
      (γ.count (Icc (-a) a) : ℝ) ≤ (γ.count (Icc (-b) b) : ℝ) := by
    have hm := measure_mono (μ := γ.measure) (Icc_subset_Icc (neg_le_neg hab) hab)
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
      γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)] at hm
    exact_mod_cast hm
  have hscaled (a : ℝ → ℕ) (ha : Tendsto a atTop atTop)
      (hratio : Tendsto (fun R : ℝ => (a R : ℝ) / R) atTop (𝓝 1)) :
      Tendsto (fun R : ℝ => (γ.count (Icc (-(a R : ℝ)) (a R : ℝ)) : ℝ) / (2 * R))
        atTop (𝓝 1) := by
    have ht : Tendsto (fun R : ℝ => symmetricCountDensity γ (a R) * ((a R : ℝ) / R))
        atTop (𝓝 1) := by simpa using (hγ.comp ha).mul hratio
    apply ht.congr'
    filter_upwards [ha.eventually (eventually_ge_atTop (1 : ℕ))] with R hR
    have hnonzero : (a R : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt (Nat.zero_lt_of_lt hR)
    dsimp [symmetricCountDensity]
    field_simp
  have hlo := hscaled (fun R : ℝ => ⌊R⌋₊) tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop
  have hhi := hscaled (fun R : ℝ => ⌈R⌉₊) tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right (hcount (Nat.floor_le hR.le)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right (hcount (Nat.le_ceil R)) (by positivity)

theorem ae_tendsto_symmetricCountDensity_of_processEnergy_lt_top {q : ℝ}
    (hq : 1 ≤ q) (hq₂ : q < 2) (P : PointProcess) (hfinite : processEnergy q P < ⊤) :
    ∀ᵐ γ ∂(P : Measure Configuration), Tendsto (symmetricCountDensity γ) atTop (𝓝 1) :=
  (ae_naturalCountDensityOne_of_processEnergy_lt_top hq hq₂ P hfinite).mono
    (fun _ hγ => hγ.tendsto_symmetricCountDensity)

private def cappedBlock (K : ℕ) (t : ℝ) (γ : Configuration) : ℝ≥0∞ :=
  min (γ.measure (Ico t (t + 1))) K

private theorem measurable_cappedBlock (K : ℕ) (t : ℝ) : Measurable (cappedBlock K t) :=
  (Configuration.measurable_apply measurableSet_Ico).min measurable_const

private def cappedBlockAverage (K n : ℕ) (γ : Configuration) : ℝ≥0∞ :=
  (2 * ((n : ℝ≥0∞) + 1))⁻¹ *
    ∑ j ∈ Finset.range (2 * (n + 1)), cappedBlock K ((j : ℝ) - (n + 1)) γ

private theorem measurable_cappedBlockAverage (K n : ℕ) : Measurable (cappedBlockAverage K n) :=
  (Finset.measurable_fun_sum _ (fun _j _ => measurable_cappedBlock K _)).const_mul _

private theorem cappedBlockAverage_le_cap (K n : ℕ) (γ : Configuration) :
    cappedBlockAverage K n γ ≤ K := by
  unfold cappedBlockAverage
  have hsum : (∑ j ∈ Finset.range (2 * (n + 1)), cappedBlock K ((j : ℝ) - (n + 1)) γ) ≤
      (2 * ((n : ℝ≥0∞) + 1)) * K := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (2 * (n + 1)), (K : ℝ≥0∞) :=
        Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (2 * ((n : ℝ≥0∞) + 1))⁻¹ * ((2 * ((n : ℝ≥0∞) + 1)) * K) := by gcongr
    _ = K := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

private theorem cappedBlockAverage_le_density (K n : ℕ) (γ : Configuration) :
    cappedBlockAverage K n γ ≤ ENNReal.ofReal (symmetricCountDensity γ (n + 1)) := by
  let N : ℝ := n + 1
  let s : ℕ → Set ℝ := fun j => Ico ((j : ℝ) - N) ((j : ℝ) - N + 1)
  have hdisj : PairwiseDisjoint (Finset.range (2 * (n + 1)) : Set ℕ) s := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      change (i : ℝ) - N ≤ x ∧ x < (i : ℝ) - N + 1 at hxi
      change (j : ℝ) - N ≤ x ∧ x < (j : ℝ) - N + 1 at hxj
      linarith
    · have hji' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      change (i : ℝ) - N ≤ x ∧ x < (i : ℝ) - N + 1 at hxi
      change (j : ℝ) - N ≤ x ∧ x < (j : ℝ) - N + 1 at hxj
      linarith
  have hsub : (⋃ j ∈ Finset.range (2 * (n + 1)), s j) ⊆ Icc (-N) N := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
    have hj' : (j : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    change (j : ℝ) - N ≤ x ∧ x < (j : ℝ) - N + 1 at hx
    dsimp [N] at hx ⊢
    constructor <;> linarith
  have hsum : (∑ j ∈ Finset.range (2 * (n + 1)), cappedBlock K ((j : ℝ) - (n + 1)) γ) ≤
      γ.measure (Icc (-N) N) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (2 * (n + 1)), γ.measure (s j) :=
        Finset.sum_le_sum (fun _ _ => min_le_left _ _)
      _ = γ.measure (⋃ j ∈ Finset.range (2 * (n + 1)), s j) :=
        (measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)).symm
      _ ≤ _ := measure_mono hsub
  have hN : 0 < N := by dsimp [N]; positivity
  unfold cappedBlockAverage
  calc
    _ ≤ (2 * ((n : ℝ≥0∞) + 1))⁻¹ * γ.measure (Icc (-N) N) := by gcongr
    _ = _ := by
      rw [symmetricCountDensity, ENNReal.ofReal_div_of_pos (by positivity),
        γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
      have hcast : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
        simpa using ENNReal.ofReal_natCast (n + 1)
      simp [N, ENNReal.div_eq_inv_mul, hcast]

private theorem lintegral_cappedBlock_eq {P : PointProcess} (hS : IsStationary P)
    (K : ℕ) (t : ℝ) :
    (∫⁻ γ, cappedBlock K t γ ∂(P : Measure Configuration)) =
      ∫⁻ γ, cappedBlock K 0 γ ∂(P : Measure Configuration) := by
  have hset : (fun x : ℝ => x - t) ⁻¹' Ico 0 1 = Ico t (t + 1) := by
    ext x
    change (0 ≤ x - t ∧ x - t < 1) ↔ (t ≤ x ∧ x < t + 1)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have heq : cappedBlock K t = fun γ => cappedBlock K 0 (γ.translate t) := by
    ext γ
    simp only [cappedBlock, zero_add, Configuration.translate]
    have hf : Measurable (fun x : ℝ => x - t) := measurable_id.sub_const t
    rw [Measure.map_apply hf measurableSet_Ico, hset]
  rw [heq, ← lintegral_map (measurable_cappedBlock K 0) (Configuration.measurable_translate t), hS t]

private theorem lintegral_cappedBlockAverage_eq {P : PointProcess} (hS : IsStationary P)
    (K n : ℕ) :
    (∫⁻ γ, cappedBlockAverage K n γ ∂(P : Measure Configuration)) =
      ∫⁻ γ, cappedBlock K 0 γ ∂(P : Measure Configuration) := by
  unfold cappedBlockAverage
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun j _ => measurable_cappedBlock K _)),
    lintegral_finsetSum _ (fun j _ => measurable_cappedBlock K _)]
  simp_rw [lintegral_cappedBlock_eq hS]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc]
  have heq : ((2 * (n + 1) : ℕ) : ℝ≥0∞) = 2 * ((n : ℝ≥0∞) + 1) := by simp
  rw [heq, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_mul]

private theorem lintegral_cappedBlock_le_one {P : PointProcess} (hS : IsStationary P)
    (hDensity : ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ) (K : ℕ) :
    (∫⁻ γ, cappedBlock K 0 γ ∂(P : Measure Configuration)) ≤ 1 := by
  have hfatou := limsup_lintegral_le (μ := (P : Measure Configuration)) (fun _ => (K : ℝ≥0∞))
    (measurable_cappedBlockAverage K)
    (fun n => ae_of_all _ (cappedBlockAverage_le_cap K n)) (by simp)
  have hmajor : ∀ᵐ γ ∂(P : Measure Configuration),
      limsup (fun n => cappedBlockAverage K n γ) atTop ≤ 1 := by
    filter_upwards [hDensity] with γ hγ
    have hseq := hγ.comp (tendsto_add_atTop_nat 1)
    have hENN := ENNReal.continuous_ofReal.tendsto 1 |>.comp hseq
    have hlim : limsup (fun n : ℕ => ENNReal.ofReal (symmetricCountDensity γ ((n : ℝ) + 1))) atTop = 1 := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_one] using hENN.limsup_eq
    exact (limsup_le_limsup (Eventually.of_forall (fun n => cappedBlockAverage_le_density K n γ))).trans_eq hlim
  have hleft : limsup (fun n => ∫⁻ γ, cappedBlockAverage K n γ ∂(P : Measure Configuration)) atTop =
      ∫⁻ γ, cappedBlock K 0 γ ∂(P : Measure Configuration) := by
    simp_rw [lintegral_cappedBlockAverage_eq hS]
    exact limsup_const _
  rw [hleft] at hfatou
  exact hfatou.trans (by simpa using lintegral_mono_ae hmajor)

theorem intensityMeasure_Ico_unit_le_one_of_density {P : PointProcess} (hS : IsStationary P)
    (hDensity : ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ) :
    intensityMeasure P (Ico 0 1) ≤ 1 := by
  rw [intensityMeasure_apply P measurableSet_Ico]
  have hpoint (γ : Configuration) : γ.measure (Ico 0 1) = ⨆ K : ℕ, cappedBlock K 0 γ := by
    apply le_antisymm
    · obtain ⟨n, hn⟩ := γ.naturalMass (Ico 0 1) measurableSet_Ico (Metric.isBounded_Ico _ _)
      apply le_iSup_of_le n
      simp only [cappedBlock, zero_add, hn, min_self]
      exact le_rfl
    · apply iSup_le
      intro K
      simpa only [cappedBlock, zero_add] using min_le_left (γ.measure (Ico 0 1)) (K : ℝ≥0∞)
  simp_rw [hpoint]
  rw [lintegral_iSup (fun K => measurable_cappedBlock K 0)]
  · exact iSup_le (lintegral_cappedBlock_le_one hS hDensity)
  · intro i j hij γ
    exact min_le_min le_rfl (Nat.cast_le.mpr hij)

theorem intensityMeasure_eq_smul_volume_of_density {P : PointProcess} (hS : IsStationary P)
    (hDensity : ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ) :
    ∃ c : ℝ≥0, intensityMeasure P = c • (volume : Measure ℝ) ∧ c ≤ 1 := by
  let μ := intensityMeasure P
  have : Measure.IsAddLeftInvariant μ := intensityMeasure_isAddLeftInvariant hS
  have hfinite : μ (Ioo 0 1) ≠ ⊤ :=
    ((measure_mono Ioo_subset_Ico_self).trans (intensityMeasure_Ico_unit_le_one_of_density hS hDensity)).trans_lt
      (by norm_num : (1 : ℝ≥0∞) < ⊤) |>.ne
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_vaddInvariant ℝ isOpen_Ioo
    (show (Ioo (0 : ℝ) 1).Nonempty from ⟨1/2, by norm_num⟩) hfinite
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ volume
  have hc : μ = c • (volume : Measure ℝ) := Measure.isAddLeftInvariant_eq_smul μ volume
  refine ⟨c, hc, ?_⟩
  have hu := intensityMeasure_Ico_unit_le_one_of_density hS hDensity
  change μ (Ico 0 1) ≤ 1 at hu
  rw [hc, Measure.smul_apply, Real.volume_Ico] at hu
  simpa using hu

/-- Stationarity and a.e. centered density one imply exact unit intensity.
No moment or integrability premise on particle counts is needed. -/
theorem unitIntensity_of_stationary_naturalCountDensityOne {P : PointProcess}
    (hS : IsStationary P)
    (hDensity : ∀ᵐ γ ∂(P : Measure Configuration), NaturalCountDensityOne γ) : UnitIntensity P := by
  obtain ⟨c, hc, hc1⟩ := intensityMeasure_eq_smul_volume_of_density hS hDensity
  let f : ℕ → Configuration → ℝ≥0∞ := fun n γ => ENNReal.ofReal (symmetricCountDensity γ (n + 1))
  have hm (n : ℕ) : Measurable (f n) := (measurable_symmetricCountDensity (n + 1)).ennreal_ofReal
  have hmean (n : ℕ) : (∫⁻ γ, f n γ ∂(P : Measure Configuration)) = c := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    simp only [f, symmetricCountDensity, ENNReal.ofReal_div_of_pos (by positivity : 0 < 2*((n:ℝ)+1))]
    simp_rw [ENNReal.div_eq_inv_mul]
    have hmf : Measurable (fun γ : Configuration =>
        ENNReal.ofReal (γ.count (Icc (-((n:ℝ)+1)) ((n:ℝ)+1)) : ℝ)) :=
      (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (Configuration.measurable_count measurableSet_Icc)).ennreal_ofReal)
    rw [lintegral_const_mul _ hmf]
    have hcount : (∫⁻ γ : Configuration, ENNReal.ofReal (γ.count (Icc (-((n:ℝ)+1)) ((n:ℝ)+1)) : ℝ)
        ∂(P : Measure Configuration)) = intensityMeasure P (Icc (-((n:ℝ)+1)) ((n:ℝ)+1)) := by
      rw [intensityMeasure_apply P measurableSet_Icc]
      apply lintegral_congr
      intro γ
      rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
      simp
    rw [hcount, hc, Measure.smul_apply, Real.volume_Icc, ENNReal.smul_def, smul_eq_mul]
    have hlength : ((n : ℝ) + 1) - (-((n : ℝ) + 1)) = 2 * ((n : ℝ) + 1) := by ring
    rw [hlength]
    rw [mul_comm (c : ℝ≥0∞), ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  have hlim : ∀ᵐ γ ∂(P : Measure Configuration), liminf (fun n => f n γ) atTop = 1 := by
    filter_upwards [hDensity] with γ hγ
    have ht := ENNReal.continuous_ofReal.tendsto 1 |>.comp (hγ.comp (tendsto_add_atTop_nat 1))
    simpa only [f, Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_one] using ht.liminf_eq
  have hfatou := lintegral_liminf_le (μ := (P : Measure Configuration)) (u := atTop) hm
  rw [lintegral_congr_ae hlim] at hfatou
  simp_rw [hmean] at hfatou
  have hc_lower : (1 : ℝ≥0∞) ≤ c := by simpa using hfatou
  have hc_eq : c = 1 := le_antisymm hc1 (by exact_mod_cast hc_lower)
  intro B hB _
  rw [← intensityMeasure_apply P hB, hc, hc_eq, one_smul]

theorem unitIntensity_of_stationary_symmetricCountDensity {P : PointProcess}
    (hS : IsStationary P)
    (hDensity : ∀ᵐ γ ∂(P : Measure Configuration),
      Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) : UnitIntensity P := by
  apply unitIntensity_of_stationary_naturalCountDensityOne hS
  filter_upwards [hDensity] with γ hγ
  exact hγ.comp tendsto_natCast_atTop_atTop

theorem unitIntensity_of_stationary_processEnergy_lt_top_of_comparison {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (C : ℝ) (hS : IsStationary P)
    (hcomparison : ∀ (γ : Configuration) (E : Plane → Plane), LocallyLq q E →
      DivergenceCompatible γ E → PlanarCutoffComparison γ E C)
    (hfinite : processEnergy q P < ⊤) : UnitIntensity P :=
  unitIntensity_of_stationary_naturalCountDensityOne hS
    (ae_naturalCountDensityOne_of_processEnergy_lt_top_of_comparison hq hq₂ P C hcomparison hfinite)

theorem unitIntensity_of_stationary_processEnergy_lt_top {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hS : IsStationary P) (hfinite : processEnergy q P < ⊤) : UnitIntensity P :=
  unitIntensity_of_stationary_naturalCountDensityOne hS
    (ae_naturalCountDensityOne_of_processEnergy_lt_top hq hq₂ P hfinite)

end
end SineBetaDLR

end
