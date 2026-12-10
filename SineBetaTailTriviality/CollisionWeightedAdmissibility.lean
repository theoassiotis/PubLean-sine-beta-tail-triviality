module

public import SineBetaTailTriviality.WeightedCollisionTrace

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaTailTriviality

theorem lintegral_weighted_failureIndicator_eq_zero_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) {A : Set X} (hA : MeasurableSet A) :
    (∫⁻ x, A.indicator w x ∂μ) = 0 ↔ ∀ᵐ x ∂μ.withDensity w, x ∉ A := by
  rw [lintegral_indicator hA, ← withDensity_apply _ hA, ae_iff]
  simp

/-- A marked failure integral on the full gap interval gives admissibility
on any smaller interval contained in the marked set. -/
theorem ae_collisionWeight_ge_one_small_of_marked_failure_integral_zero
    {β ε δ : ℝ} (hβ : 0 ≤ β) (hδε : δ ≤ ε) {f : ℝ → ℝ} (hf : Measurable f)
    {U : Set ℝ} (hU : MeasurableSet U) (hInside : Icc 0 δ ⊆ U)
    (hZero : (∫⁻ t in Icc 0 ε,
      (U ∩ {t | f t < 1}).indicator (fun s => ENNReal.ofReal (s ^ β)) t) = 0) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 δ)).withDensity
      (fun s => ENNReal.ofReal (s ^ β)), 1 ≤ f t := by
  have hA : MeasurableSet (U ∩ {t | f t < 1}) :=
    hU.inter (measurableSet_lt hf measurable_const)
  have hAvoid := (lintegral_weighted_failureIndicator_eq_zero_iff
    ((volume : Measure ℝ).restrict (Icc 0 ε)) _ hA).1 hZero
  have hAvoidLeb := (ae_collisionWeight_iff hβ).1 hAvoid
  have hSub : Icc (0 : ℝ) δ ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hδε
  have hSmaller := hAvoidLeb.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl))
  apply (ae_collisionWeight_iff hβ).2
  filter_upwards [hSmaller, ae_restrict_mem measurableSet_Icc] with t ht htδ
  exact le_of_not_gt fun hlt => ht ⟨hInside htδ, hlt⟩

/-- Slice-wise admissibility from a vanishing joint marked failure integral.
Only the existence of a positive interval inside the mark for each slice
is required, so its radius may depend on the parameter. -/
theorem ae_collisionWeight_profile_ge_one_of_integral_markedFailure_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {β ε : ℝ} (hβ : 0 ≤ β)
    {f : X → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {U : Set (X × ℝ)} (hU : MeasurableSet U)
    (hNear : ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ t ∈ Icc 0 δ, (x,t) ∈ U)
    (hZero : (∫⁻ x, (∫⁻ t in Icc (0 : ℝ) ε,
      (U ∩ {q | f q.1 q.2 < 1}).indicator
        (fun q => ENNReal.ofReal (q.2 ^ β)) (x,t)) ∂μ) = 0) :
    ∀ᵐ x ∂μ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 δ)).withDensity
        (fun t => ENNReal.ofReal (t ^ β)), 1 ≤ f x t := by
  let w : X × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (q.2 ^ β)
  let A : Set (X × ℝ) := U ∩ {q | f q.1 q.2 < 1}
  have hA : MeasurableSet A := hU.inter (measurableSet_lt hf measurable_const)
  have hw : Measurable w :=
    ((Real.continuous_rpow_const hβ).measurable.comp measurable_snd).ennreal_ofReal
  have hF : Measurable (fun x => ∫⁻ t in Icc 0 ε, A.indicator w (x,t)) :=
    (hw.indicator hA).lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Icc 0 ε))
  have hZ := (lintegral_eq_zero_iff hF).1 hZero
  filter_upwards [hNear, hZ] with x hx hz
  obtain ⟨δ, hδ, hδε, hInside⟩ := hx
  let Ux : Set ℝ := (fun t => (x,t)) ⁻¹' U
  have hSlice : Measurable (fun t : ℝ => (x,t)) := measurable_const.prodMk measurable_id
  have hUx : MeasurableSet Ux := hU.preimage hSlice
  have hfSlice : Measurable (f x) := hf.comp hSlice
  have hInside' : Icc 0 δ ⊆ Ux := fun t ht => hInside t ht
  have hEq (t : ℝ) : A.indicator w (x,t) =
      (Ux ∩ {s | f x s < 1}).indicator (fun s => ENNReal.ofReal (s ^ β)) t := by
    by_cases ht : (x,t) ∈ A
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Ux ∩ {s | f x s < 1} from ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (show t ∉ Ux ∩ {s | f x s < 1} from ht)]
  have hz' : (∫⁻ t in Icc 0 ε,
      (Ux ∩ {s | f x s < 1}).indicator (fun s => ENNReal.ofReal (s ^ β)) t) = 0 := by
    simpa only [hEq, Pi.zero_apply] using hz
  exact ⟨δ, hδ, hδε, ae_collisionWeight_ge_one_small_of_marked_failure_integral_zero
    hβ hδε hfSlice hUx hInside' hz'⟩

end SineBetaTailTriviality

end
