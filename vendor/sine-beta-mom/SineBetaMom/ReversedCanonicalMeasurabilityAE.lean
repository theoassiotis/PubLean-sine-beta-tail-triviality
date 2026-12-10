module

public import SineBetaMom.ReversedCanonicalMeasurabilitySolution

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost-sure integrability is enough for almost-everywhere measurable
dependence. No integrability or equation is imposed on exceptional samples,
and the underlying measure need not be complete. -/
theorem aemeasurable_reversedCanonical_solution_of_ae_fixedPoint {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) {μ : Measure Ω}
    {A : Ω → ℝ → ReversedCanonicalCoefficient}
    (hAm : Measurable (Function.uncurry A))
    {u : Ω → ReversedCanonicalPath T} (hum : Measurable u)
    {z : Ω → ℝ} (hzm : Measurable z) (g : Ω → ReversedCanonicalPath T)
    (hgood : ∀ᵐ ω ∂μ, ∃ hA : IntervalIntegrable (A ω) volume 0 T,
      g ω = u ω + z ω • reversedCanonicalVolterra ha hT hA (g ω)) :
    AEMeasurable g μ := by
  let Good (ω : Ω) := ∃ hA : IntervalIntegrable (A ω) volume 0 T,
    g ω = u ω + z ω • reversedCanonicalVolterra ha hT hA (g ω)
  have hbad : μ {ω | ¬Good ω} = 0 := ae_iff.mp hgood
  let S : Set Ω := (toMeasurable μ {ω | ¬Good ω})ᶜ
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSgood (ω : S) : Good ω := by
    by_contra hn
    exact ω.2 (subset_toMeasurable μ {ω | ¬Good ω} hn)
  have hSae : ∀ᵐ ω ∂μ, ω ∈ S := by
    rw [ae_iff]
    simpa only [S, mem_compl_iff, not_not, setOf_mem_eq, measure_toMeasurable] using hbad
  let hAS (ω : S) : IntervalIntegrable (A ω) volume 0 T := (hSgood ω).choose
  have hAmS : Measurable (fun x : S × ℝ ↦ A x.1 x.2) :=
    hAm.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hgmS : Measurable (fun ω : S ↦ g ω) := by
    apply measurable_reversedCanonical_solution_of_fixedPoint ha hT hAmS hAS
      (hum.comp measurable_subtype_coe) (hzm.comp measurable_subtype_coe)
    intro ω
    exact (hSgood ω).choose_spec
  have hgm := aemeasurable_restrict_of_measurable_subtype hSm hgmS (μ := μ)
  rwa [Measure.restrict_eq_self_of_ae_mem hSae] at hgm

end SineBetaMom

end
