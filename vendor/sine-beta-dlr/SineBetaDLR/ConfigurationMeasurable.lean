module

public import SineBetaDLR.Conditioning
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

open MeasureTheory MeasurableSpace Set
open scoped Classical ENNReal

namespace SineBetaDLR.Configuration

noncomputable section

/-- Counts in closed bounded intervals with rational endpoints generate the
evaluation sigma-field. -/
def rationalIntervalCounts (γ : Configuration) (a : ℚ × ℚ) : ℕ :=
  γ.count (Icc (a.1 : ℝ) (a.2 : ℝ))

theorem measurable_rationalIntervalCounts : Measurable rationalIntervalCounts :=
  measurable_pi_iff.mpr fun a => measurable_count (s := Icc (a.1 : ℝ) (a.2 : ℝ))
    measurableSet_Icc

theorem measurableSpace_eq_comap_rationalIntervalCounts :
    Configuration.instMeasurableSpace = .comap rationalIntervalCounts inferInstance := by
  apply le_antisymm _ measurable_rationalIntervalCounts.comap_le
  let m : MeasurableSpace Configuration := .comap rationalIntervalCounts inferInstance
  change @Measurable Configuration Configuration m Configuration.instMeasurableSpace id
  apply Configuration.measurable_of_bounded_evaluations
  intro B hB hBb
  let S : Set (Set ℝ) :=
    {U | ∃ a b : ℚ, (a : ℝ) ≤ (b : ℝ) ∧ Icc (a : ℝ) (b : ℝ) = U}
  have hgen : (inferInstance : MeasurableSpace ℝ) = .generateFrom S := by
    have hd : Dense (range (fun a : ℚ => (a : ℝ))) := Rat.denseRange_cast
    have hr := hd.borel_eq_generateFrom_Icc_mem
    rw [(BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ), hr]
    congr 1
    ext U
    simp [S, and_assoc, and_comm]
  have hpi : IsPiSystem S := isPiSystem_Icc (fun a : ℚ => (a : ℝ)) (fun b : ℚ => (b : ℝ))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hBb
  obtain ⟨j, hj⟩ := exists_nat_gt R
  let D : Set ℝ := Icc (-(j : ℝ)) (j : ℝ)
  have hD : MeasurableSet D := measurableSet_Icc
  have hDb : Bornology.IsBounded D := Metric.isBounded_Icc _ _
  have hSub : B ⊆ D := by
    intro x hx
    have hx := hR x hx
    rw [Real.norm_eq_abs] at hx
    exact abs_le.mp (hx.trans hj.le)
  let μ := fun γ : Configuration => γ.measure.restrict D
  have (γ : Configuration) : IsFiniteMeasure (μ γ) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact (γ.measure_ne_top_of_bounded hD hDb).lt_top⟩
  have hEval (a b : ℚ) : @Measurable Configuration ℝ≥0∞ m inferInstance
      (fun γ => γ.measure (Icc (a : ℝ) (b : ℝ))) := by
    have hCount : @Measurable Configuration ℕ m inferInstance
        (fun γ => rationalIntervalCounts γ (a, b)) :=
      (measurable_pi_apply (a, b)).comp (comap_measurable rationalIntervalCounts)
    simp_rw [fun γ : Configuration => γ.measure_eq_count (s := Icc (a : ℝ) (b : ℝ))
      measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hCount
  have hMass : @Measurable Configuration ℝ≥0∞ m inferInstance
      (fun γ => μ γ univ) := by
    simpa [μ, D, Measure.restrict_apply MeasurableSet.univ] using hEval (-(j : ℚ)) (j : ℚ)
  have hInt : ∀ T ∈ S, @Measurable Configuration ℝ≥0∞ m inferInstance
      (fun γ => μ γ T) := by
    rintro _ ⟨a, b, _, rfl⟩
    simp only [μ, Measure.restrict_apply measurableSet_Icc, D, Icc_inter_Icc]
    simpa only [Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_natCast] using
      hEval (max a (-(j : ℚ))) (min b (j : ℚ))
  have hμ : @Measurable Configuration (Measure ℝ) m inferInstance μ :=
    @Measurable.measure_of_isPiSystem _ _ m _ μ _ S hgen hpi hInt hMass
  have hEvalB := (Measure.measurable_coe hB).comp hμ
  exact (show (fun γ : Configuration => (id γ).measure B) = (fun γ => μ γ B) from
    funext fun γ => (Measure.restrict_eq_self γ.measure hSub).symm) ▸ hEvalB

instance countablyGenerated : CountablyGenerated Configuration := by
  rw [measurableSpace_eq_comap_rationalIntervalCounts]
  exact CountablyGenerated.comap rationalIntervalCounts

end

end SineBetaDLR.Configuration

end
