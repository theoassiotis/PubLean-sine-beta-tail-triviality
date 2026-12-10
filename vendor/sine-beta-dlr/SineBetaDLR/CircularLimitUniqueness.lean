module

public import SineBetaDLR.ConfigurationVague
public import SineBetaDLR.ConfigurationMeasurable
public import SineBetaDLR.MainStatement
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology
open scoped Classical ENNReal

namespace SineBetaDLR.Configuration

noncomputable section

local instance : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Compact continuous tests used to define the vague topology. -/
abbrev VagueTest := {f : ℝ → ℝ // Continuous f ∧ HasCompactSupport f}

def vagueCoordinates (γ : Configuration) (f : VagueTest) : ℝ :=
  ∫ x, f.val x ∂γ.measure

theorem measurable_vagueCoordinates : Measurable vagueCoordinates :=
  measurable_pi_iff.mpr fun f => measurable_integral_test f.val f.property.1 f.property.2

private def taperRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem taperRadius_pos (n : ℕ) : 0 < taperRadius n := by
  unfold taperRadius
  positivity

private theorem taperRadius_le_one (n : ℕ) : taperRadius n ≤ 1 := by
  unfold taperRadius
  exact (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) n; linarith)

private def intervalTaper (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (thickenedIndicator (taperRadius_pos n) (Icc a b) x : ℝ)

private theorem continuous_intervalTaper (a b : ℝ) (n : ℕ) :
    Continuous (intervalTaper a b n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (taperRadius_pos n) (Icc a b)).continuous

private theorem intervalTaper_zero (a b : ℝ) (n : ℕ) {x : ℝ}
    (hx : x ∉ Metric.cthickening 1 (Icc a b)) : intervalTaper a b n x = 0 := by
  have hx' : x ∉ Metric.thickening (taperRadius n) (Icc a b) :=
    fun h => hx (Metric.thickening_subset_cthickening_of_le (taperRadius_le_one n) (Icc a b) h)
  simp [intervalTaper, thickenedIndicator_zero (taperRadius_pos n) _ hx']

private theorem compactSupport_intervalTaper (a b : ℝ) (n : ℕ) :
    HasCompactSupport (intervalTaper a b n) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc : IsCompact (Icc a b)).cthickening (r := 1))
  intro x hx
  by_contra h
  exact hx (intervalTaper_zero a b n h)

private theorem tendsto_intervalTaper (a b x : ℝ) :
    Tendsto (fun n => intervalTaper a b n x) atTop
      (𝓝 ((Icc a b).indicator (fun _ => (1 : ℝ)) x)) := by
  have h := tendsto_pi_nhds.mp
    (thickenedIndicator_tendsto_indicator_closure taperRadius_pos
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)) (Icc a b)) x
  have hc := NNReal.continuous_coe.continuousAt.tendsto.comp h
  simpa [intervalTaper, Function.comp_def, IsClosed.closure_eq isClosed_Icc,
    NNReal.coe_indicator] using hc

private theorem tendsto_integral_intervalTaper (γ : Configuration) (a b : ℝ) :
    Tendsto (fun n => ∫ x, intervalTaper a b n x ∂γ.measure) atTop
      (𝓝 ((γ.measure (Icc a b)).toReal)) := by
  let D := Metric.cthickening 1 (Icc a b)
  have hDc : IsCompact D := isCompact_Icc.cthickening
  have hDm : MeasurableSet D := hDc.measurableSet
  have hBound : Integrable (D.indicator (fun _ => (1 : ℝ))) γ.measure := by
    apply IntegrableOn.integrable_indicator _ hDm
    exact integrableOn_const (γ.measure_ne_top_of_bounded hDm hDc.isBounded)
  have h := tendsto_integral_of_dominated_convergence (D.indicator (fun _ => (1 : ℝ)))
    (fun n => (continuous_intervalTaper a b n).measurable.aestronglyMeasurable)
    hBound (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => tendsto_intervalTaper a b x)
  · simpa only [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul, mul_one,
      measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
  · by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ intervalTaper a b n x from NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (taperRadius_pos n) (Icc a b) x
    · rw [indicator_of_notMem hx, intervalTaper_zero a b n hx, norm_zero]

/-- The continuous compact test integrals generate the configuration sigma-field.
The reverse inclusion follows by approximating closed interval counts. -/
theorem measurableSpace_eq_comap_vagueCoordinates :
    Configuration.instMeasurableSpace = .comap vagueCoordinates inferInstance := by
  apply le_antisymm _ measurable_vagueCoordinates.comap_le
  let m : MeasurableSpace Configuration := .comap vagueCoordinates inferInstance
  have hR : @Measurable Configuration ((ℚ × ℚ) → ℕ) m inferInstance
      rationalIntervalCounts := by
    let : MeasurableSpace Configuration := m
    apply measurable_pi_iff.mpr
    intro a
    have hI : Measurable (fun γ : Configuration =>
        (γ.measure (Icc (a.1 : ℝ) (a.2 : ℝ))).toReal) := by
      apply measurable_of_tendsto_metrizable
        (f := fun n γ => ∫ x, intervalTaper (a.1 : ℝ) (a.2 : ℝ) n x ∂γ.measure)
      · intro n
        let f : VagueTest := ⟨intervalTaper (a.1 : ℝ) (a.2 : ℝ) n,
          continuous_intervalTaper _ _ _, compactSupport_intervalTaper _ _ _⟩
        exact (measurable_pi_apply f).comp (comap_measurable vagueCoordinates)
      · exact tendsto_pi_nhds.mpr fun γ => tendsto_integral_intervalTaper γ _ _
    exact hI.nat_floor
  rw [measurableSpace_eq_comap_rationalIntervalCounts]
  exact hR.comap_le

/-- Bounded measurable functions continuous for the vague topology determine
finite measures on configuration space. -/
theorem measure_eq_of_integral_vague_continuous {μ ν : Measure Configuration}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ F : Configuration → ℝ, Continuous F → Measurable F →
      Bornology.IsBounded (range F) → (∫ γ, F γ ∂μ) = ∫ γ, F γ ∂ν) : μ = ν := by
  have hcoord : Continuous vagueCoordinates :=
    continuous_pi fun f => continuous_integral_test f.val f.property.1 f.property.2
  have hfin (I : Finset VagueTest) :
      μ.map (fun γ => I.restrict (vagueCoordinates γ)) =
        ν.map (fun γ => I.restrict (vagueCoordinates γ)) := by
    have hmeas : Measurable (fun γ => I.restrict (vagueCoordinates γ)) :=
      (Finset.measurable_restrict I).comp measurable_vagueCoordinates
    have hcont : Continuous (fun γ => I.restrict (vagueCoordinates γ)) :=
      (Finset.continuous_restrict I).comp hcoord
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map_of_stronglyMeasurable hmeas f.continuous.stronglyMeasurable,
      integral_map_of_stronglyMeasurable hmeas f.continuous.stronglyMeasurable]
    exact h _ (f.continuous.comp hcont) (f.continuous.measurable.comp hmeas)
      (f.isBounded_range.subset (range_comp_subset_range _ _))
  have hmap : μ.map vagueCoordinates = ν.map vagueCoordinates := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : VagueTest => ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro s hs
      obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
      have hI := congrArg (fun ρ : Measure (I → ℝ) => ρ S) (hfin I)
      have hmI : Measurable (fun γ : Configuration => I.restrict (vagueCoordinates γ)) :=
        (Finset.measurable_restrict I).comp measurable_vagueCoordinates
      rw [Measure.map_apply (f := fun γ => I.restrict (vagueCoordinates γ)) hmI hS,
        Measure.map_apply (f := fun γ => I.restrict (vagueCoordinates γ)) hmI hS] at hI
      change (μ.map vagueCoordinates) (I.restrict ⁻¹' S) =
        (ν.map vagueCoordinates) (I.restrict ⁻¹' S)
      rw [Measure.map_apply measurable_vagueCoordinates
          (hS.preimage (Finset.measurable_restrict I)),
        Measure.map_apply measurable_vagueCoordinates
          (hS.preimage (Finset.measurable_restrict I))]
      exact hI
    · simp only [Measure.map_apply measurable_vagueCoordinates MeasurableSet.univ,
        preimage_univ]
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ univ)
        (measure_ne_top ν univ)).mp
      simpa [measureReal_def] using h (fun _ => 1) continuous_const measurable_const
        (Bornology.isBounded_singleton.subset (fun x hx => by
          obtain ⟨γ, rfl⟩ := hx
          exact mem_singleton _))
  apply Measure.ext
  intro s hs
  rw [measurableSpace_eq_comap_vagueCoordinates] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply measurable_vagueCoordinates ht,
    ← Measure.map_apply measurable_vagueCoordinates ht, hmap]

end
end SineBetaDLR.Configuration

namespace SineBetaDLR

noncomputable section

/-- Probability laws agree if their expectations agree on every bounded,
measurable, vague-continuous real test. -/
theorem pointProcess_eq_of_integral_vague_continuous {P Q : PointProcess}
    (h : ∀ F : Configuration → ℝ,
      @Continuous Configuration ℝ Configuration.vagueTopology inferInstance F →
      Measurable F → Bornology.IsBounded (range F) →
      (∫ γ, F γ ∂(P : Measure Configuration)) = ∫ γ, F γ ∂(Q : Measure Configuration)) :
    P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Configuration.measure_eq_of_integral_vague_continuous h

/-- The circular weak-limit predicate identifies at most one probability law. -/
theorem IsSineBeta.unique {β : ℝ} {P Q : PointProcess}
    (hP : IsSineBeta β P) (hQ : IsSineBeta β Q) : P = Q := by
  apply pointProcess_eq_of_integral_vague_continuous
  intro F hFc hFm hFb
  exact tendsto_nhds_unique (hP F hFc hFm hFb) (hQ F hFc hFm hFb)

end
end SineBetaDLR

end
