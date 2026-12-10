module

public import SineBetaDLR.MarkedConfigurationBorel
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

namespace SineBetaDLR
noncomputable section

local instance instVagueTopologyCountTightness : TopologicalSpace Configuration := Configuration.vagueTopology

/-- A compact continuous majorant of the indicator of `[-R,R]`. -/
def intervalCountMajorant (R x : ℝ) : ℝ :=
  (thickenedIndicator (show (0 : ℝ) < 1 by norm_num) (Icc (-R) R) x : ℝ)

theorem continuous_intervalCountMajorant (R : ℝ) : Continuous (intervalCountMajorant R) :=
  NNReal.continuous_coe.comp (thickenedIndicator (show (0 : ℝ) < 1 by norm_num)
    (Icc (-R) R)).continuous

theorem hasCompactSupport_intervalCountMajorant (R : ℝ) :
    HasCompactSupport (intervalCountMajorant R) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc (-R) R)).cthickening (r := 1))
  intro x hx
  by_contra h
  apply hx
  simp only [intervalCountMajorant, NNReal.coe_eq_zero]
  exact thickenedIndicator_zero (by norm_num) _
    (fun h' => h (Metric.thickening_subset_cthickening 1 (Icc (-R) R) h'))

theorem intervalCountMajorant_nonneg (R x : ℝ) : 0 ≤ intervalCountMajorant R x :=
  NNReal.coe_nonneg _

theorem intervalCountMajorant_eq_one {R x : ℝ} (hx : x ∈ Icc (-R) R) :
    intervalCountMajorant R x = 1 := by
  simp [intervalCountMajorant, thickenedIndicator_one _ _ hx]

/-- The integral of the continuous majorant dominates the actual interval count. -/
theorem count_Icc_le_integral_majorant (R : ℝ) (γ : Configuration) :
    (γ.count (Icc (-R) R) : ℝ) ≤ ∫ x, intervalCountMajorant R x ∂γ.measure := by
  have hnonneg : 0 ≤ᵐ[γ.measure] (Icc (-R) R).indicator (1 : ℝ → ℝ) := by
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Icc (-R) R <;> simp [hx]
  have hbound : (Icc (-R) R).indicator (1 : ℝ → ℝ) ≤ᵐ[γ.measure] intervalCountMajorant R := by
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Icc (-R) R
    · simp [hx, intervalCountMajorant_eq_one hx]
    · simp only [indicator_of_notMem hx]
      exact intervalCountMajorant_nonneg R x
  have he := integral_mono_of_nonneg hnonneg
    ((continuous_intervalCountMajorant R).integrable_of_hasCompactSupport
      (hasCompactSupport_intervalCountMajorant R)) hbound
  rw [integral_indicator_one measurableSet_Icc, measureReal_def,
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), ENNReal.toReal_natCast] at he
  exact he

/-- Every continuous real observable has uniformly small upper tails eventually
under weak convergence of probability laws. This uses Portmanteau for its closed
superlevel sets, equivalently the open sublevel-set formulation. -/
theorem eventually_measure_continuous_ge_lt
    {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {l : Filter ι} {P : ι → ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ω}
    (hweak : Tendsto P l (𝓝 Q)) (F : Ω → ℝ) (hF : Continuous F)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ i in l, (P i : Measure Ω) {ω | (k : ℝ) ≤ F ω} < ε := by
  have hinter : (⋂ k : ℕ, {ω | (k : ℝ) ≤ F ω}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨k, hk⟩ := exists_nat_gt (F ω)
    exact (not_le_of_gt hk) (h k)
  have ht : Tendsto (fun k : ℕ => (Q : Measure Ω) {ω | (k : ℝ) ≤ F ω}) atTop (𝓝 0) := by
    have he := tendsto_measure_iInter_atTop (μ := (Q : Measure Ω))
      (s := fun k : ℕ => {ω | (k : ℝ) ≤ F ω})
      (fun k => (isClosed_le continuous_const hF).measurableSet.nullMeasurableSet)
      (fun a b hab ω (hω : (b : ℝ) ≤ F ω) => (Nat.cast_le.mpr hab).trans hω)
      ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hinter, measure_empty] using he
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨k, eventually_lt_of_limsup_lt ?_⟩
  exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak
    (isClosed_le continuous_const hF)).trans_lt hk

/-- Vague weak convergence gives eventual tightness of the count in every
fixed compact interval. No moment assumption is required. -/
theorem eventually_count_Icc_lt_of_vagueWeakConvergence
    {ι : Type*} {l : Filter ι} {P : ι → PointProcess} {Q : PointProcess}
    (hweak : Tendsto P l (𝓝 Q)) (R : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ i in l,
      (P i : Measure Configuration) {γ | k < γ.count (Icc (-R) R)} < ε := by
  obtain ⟨k, hk⟩ := eventually_measure_continuous_ge_lt hweak
    (fun γ => ∫ x, intervalCountMajorant R x ∂γ.measure)
    (Configuration.continuous_integral_test _ (continuous_intervalCountMajorant R)
      (hasCompactSupport_intervalCountMajorant R)) hε
  refine ⟨k, hk.mono (fun i hi => ?_)⟩
  refine (measure_mono ?_).trans_lt hi
  intro γ hγ
  exact (Nat.cast_le.mpr hγ.le).trans (count_Icc_le_integral_majorant R γ)

/-- Real-probability-tolerance form of eventual local count tightness. -/
theorem eventually_count_Icc_lt_of_vagueWeakConvergence_real
    {ι : Type*} {l : Filter ι} {P : ι → PointProcess} {Q : PointProcess}
    (hweak : Tendsto P l (𝓝 Q)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ i in l,
      (P i : Measure Configuration) {γ | k < γ.count (Icc (-R) R)} < ENNReal.ofReal ε :=
  eventually_count_Icc_lt_of_vagueWeakConvergence hweak R (ENNReal.ofReal_pos.mpr hε)

end
end SineBetaDLR
end
