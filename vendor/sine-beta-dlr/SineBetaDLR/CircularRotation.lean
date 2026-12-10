module

public import SineBetaDLR.CircularLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Angles modulo `2π`, in radians. -/
abbrev CircularAngle := AddCircle (2 * Real.pi)

instance circularAnglePeriodPositive : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Haar probability on the circle of circumference `2π`. Mathlib's `volume`
on this quotient has total mass `2π`, hence the explicit normalization. -/
def circularAngleHaar : Measure CircularAngle :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume

                                                                            
                                                                               
theorem uniform_angles_map_quotient :
    (uniformOn (Ico (-Real.pi) Real.pi)).map (fun x : ℝ => (x : CircularAngle)) =
      circularAngleHaar := by
  have hmk := (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).map_eq
  have hright : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hright] at hmk
  rw [uniformOn, Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable,
    Real.volume_Ico, show Real.pi - -Real.pi = 2 * Real.pi by ring,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, hmk]
  rfl

instance circularAngleHaar_probability : IsProbabilityMeasure circularAngleHaar := by
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) :=
    uniformOn_probability circularAngleWindow
  rw [← uniform_angles_map_quotient]
  infer_instance

instance circularAngleHaar_addInvariant : Measure.IsAddLeftInvariant circularAngleHaar := by
  unfold circularAngleHaar
  infer_instance

def circularTorusHaar (N : ℕ) : Measure (Fin N → CircularAngle) :=
  Measure.pi (fun _ => circularAngleHaar)

instance circularTorusHaar_probability (N : ℕ) : IsProbabilityMeasure (circularTorusHaar N) := by
  unfold circularTorusHaar
  infer_instance

def circularQuotientTuple (N : ℕ) (θ : Fin N → ℝ) : Fin N → CircularAngle :=
  fun i => (θ i : CircularAngle)

theorem measurable_circularQuotientTuple (N : ℕ) : Measurable (circularQuotientTuple N) :=
  measurable_pi_iff.mpr (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))

theorem measurePreserving_circularQuotientTuple (N : ℕ) :
    MeasurePreserving (circularQuotientTuple N)
      (independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))) (circularTorusHaar N) := by
  exact measurePreserving_pi (fun _ => uniformOn (Ico (-Real.pi) Real.pi))
    (fun _ => circularAngleHaar) (fun _ => ⟨AddCircle.measurable_mk', uniform_angles_map_quotient⟩)

theorem independent_angles_map_quotient (N : ℕ) :
    (independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))).map
      (circularQuotientTuple N) = circularTorusHaar N :=
  (measurePreserving_circularQuotientTuple N).map_eq

def circularTorusWeight {N : ℕ} (β : ℝ) (θ : Fin N → CircularAngle) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin N, ∏ j : Fin N,
    if i < j then ‖(AddCircle.toCircle (θ i) : ℂ) -
      (AddCircle.toCircle (θ j) : ℂ)‖ ^ β else 1)

private theorem circular_toCircle_quotient (x : ℝ) :
    (AddCircle.toCircle (x : CircularAngle) : ℂ) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [AddCircle.toCircle_apply_mk]
  simp only [div_self (ne_of_gt Real.two_pi_pos), one_mul, Circle.coe_exp]
  rw [mul_comm]

theorem circularTorusWeight_quotient {N : ℕ} (β : ℝ) (θ : Fin N → ℝ) :
    circularTorusWeight β (circularQuotientTuple N θ) = labelledCircularWeight β θ := by
  simp only [circularTorusWeight, circularQuotientTuple, circular_toCircle_quotient,
    labelledCircularWeight]

theorem measurable_circularTorusWeight {N : ℕ} (β : ℝ) :
    Measurable (@circularTorusWeight N β) := by
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro i _
  apply Finset.measurable_fun_prod
  intro j _
  split_ifs <;> fun_prop

/-- A common rotation in radians, modulo `2π`, in every coordinate. -/
def rotateCircularAngles {N : ℕ} (t : CircularAngle) (θ : Fin N → CircularAngle) :
    Fin N → CircularAngle := fun i => t + θ i

theorem measurePreserving_rotateCircularAngles (N : ℕ) (t : CircularAngle) :
    MeasurePreserving (rotateCircularAngles (N := N) t) (circularTorusHaar N)
      (circularTorusHaar N) := by
  exact measurePreserving_pi (fun _ => circularAngleHaar) (fun _ => circularAngleHaar)
    (fun _ => measurePreserving_add_left circularAngleHaar t)

theorem circularTorusWeight_rotate {N : ℕ} (β : ℝ) (t : CircularAngle)
    (θ : Fin N → CircularAngle) :
    circularTorusWeight β (rotateCircularAngles t θ) = circularTorusWeight β θ := by
  simp only [circularTorusWeight, rotateCircularAngles, AddCircle.toCircle_add,
    Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

private theorem map_withDensity_comp_of_measurePreserving {α δ : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] {μ : Measure α} {ν : Measure δ}
    {f : α → δ} (hf : MeasurePreserving f μ ν) {g : δ → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  calc
    (∫⁻ x in f ⁻¹' s, (g ∘ f) x ∂μ) = ∫⁻ x, (s.indicator g) (f x) ∂μ := by
      rw [← lintegral_indicator (hf.measurable hs)]
      apply lintegral_congr
      intro x
      rfl
    _ = ∫⁻ y, s.indicator g y ∂ν := hf.lintegral_comp (hg.indicator hs)
    _ = _ := lintegral_indicator hs g

                                                                                  
def circularAngleLaw (β : ℝ) (N : ℕ) : Measure (Fin N → CircularAngle) :=
  (labelledCircularLaw β N).map (circularQuotientTuple N)

theorem circularAngleLaw_eq_density (β : ℝ) (N : ℕ) :
    circularAngleLaw β N =
      (∫⁻ θ, labelledCircularWeight β θ
        ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)))⁻¹ •
      (circularTorusHaar N).withDensity (circularTorusWeight β) := by
  rw [circularAngleLaw, labelledCircularLaw,
    Measure.map_smul _ (measurable_circularQuotientTuple N).aemeasurable]
  congr 1
  have hweight : labelledCircularWeight (N := N) β =
      circularTorusWeight β ∘ circularQuotientTuple N := by
    funext θ
    exact (circularTorusWeight_quotient β θ).symm
  rw [hweight]
  exact map_withDensity_comp_of_measurePreserving (measurePreserving_circularQuotientTuple N)
    (measurable_circularTorusWeight β)

theorem circularPartition_eq_torusPartition (β : ℝ) (N : ℕ) :
    (∫⁻ θ, labelledCircularWeight β θ
      ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))) =
      ∫⁻ θ, circularTorusWeight β θ ∂circularTorusHaar N := by
  calc
    _ = ∫⁻ θ, circularTorusWeight β (circularQuotientTuple N θ)
        ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)) := by
      apply lintegral_congr
      intro θ
      exact (circularTorusWeight_quotient β θ).symm
    _ = _ := (measurePreserving_circularQuotientTuple N).lintegral_comp
      (measurable_circularTorusWeight β)

theorem circularAngleLaw_eq_normalized_density (β : ℝ) (N : ℕ) :
    circularAngleLaw β N =
      (∫⁻ θ, circularTorusWeight β θ ∂circularTorusHaar N)⁻¹ •
        (circularTorusHaar N).withDensity (circularTorusWeight β) := by
  rw [circularAngleLaw_eq_density, circularPartition_eq_torusPartition]

theorem circularAngleLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (circularAngleLaw β N) := by
  have := labelledCircularLaw_probability hβ N
  unfold circularAngleLaw
  infer_instance

/-- Section 5.1's common-rotation invariance of the exact circular law on the
angle quotient. The quotient has period `2π`, so `t` is measured in radians. -/
theorem circularAngleLaw_rotation_invariant (β : ℝ) (N : ℕ) (t : CircularAngle) :
    (circularAngleLaw β N).map (rotateCircularAngles t) = circularAngleLaw β N := by
  have hrot := measurePreserving_rotateCircularAngles N t
  have hweight : circularTorusWeight (N := N) β ∘ rotateCircularAngles t =
      circularTorusWeight β := by
    funext θ
    exact circularTorusWeight_rotate β t θ
  have hdensity := map_withDensity_comp_of_measurePreserving hrot
    (measurable_circularTorusWeight β)
  rw [hweight] at hdensity
  rw [circularAngleLaw_eq_normalized_density,
    Measure.map_smul _ hrot.measurable.aemeasurable, hdensity]

theorem measurePreserving_circularAngleLaw_rotation (β : ℝ) (N : ℕ) (t : CircularAngle) :
    MeasurePreserving (rotateCircularAngles t) (circularAngleLaw β N) (circularAngleLaw β N) :=
  ⟨(measurePreserving_rotateCircularAngles N t).measurable,
    circularAngleLaw_rotation_invariant β N t⟩

end
end SineBetaDLR

end
