module

public import CollisionNoncollision.Disintegration
public import SineBetaDLR.DilationMoments

/-! The endpoint comparison for the unit-intensity canonical DLR inputs in §4. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

/-- A unit-intensity law has the same joint exterior/interior split for the
closed interval in the DLR input and the paper's open window. -/
theorem splitLaw_eq_closedWindow_of_unitIntensity {μ : Law} (hI : SineBetaDLR.UnitIntensity μ)
    (r : ℝ) : splitLaw μ r = (μ : Measure Configuration).map (fun θ =>
      (θ.restrict (Icc (-r) r)ᶜ measurableSet_Icc.compl, θ.restrict (Icc (-r) r) measurableSet_Icc)) := by
  unfold splitLaw
  apply Measure.map_congr
  filter_upwards [SineBetaDLR.ae_measure_singleton_eq_zero hI (-r),
    SineBetaDLR.ae_measure_singleton_eq_zero hI r] with θ h₁ h₂
  have hopen : window r =ᵐ[θ.measure] Icc (-r) r := Ioo_ae_eq_Icc' h₁ h₂
  have hclosed : (window r)ᶜ =ᵐ[θ.measure] (Icc (-r) r)ᶜ := by
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [Filter.eventuallyEqSet_iff.mp hopen] with x hx
    exact not_congr hx
  apply Prod.ext
  · apply SineBetaDLR.Configuration.ext_measure
    exact Measure.restrict_congr_set hclosed
  · apply SineBetaDLR.Configuration.ext_measure
    exact Measure.restrict_congr_set hopen

/-- The labelled Lebesgue reference measure also agrees for open and closed
windows, including the empty tuple. -/
theorem windowVolume_eq_closedWindow (r : ℝ) (n : ℕ) : windowVolume r n =
    (volume : Measure (Tuple n)).restrict (univ.pi (fun _ : Fin n => Icc (-r) r)) := by
  change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
    (univ.pi (fun _ : Fin n => Ioo (-r) r)) = _
  rw [Measure.restrict_pi_pi]
  change _ = (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
    (univ.pi (fun _ : Fin n => Icc (-r) r))
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- A finite DLR kernel supplying the closed-window split law also gives the
canonical open-window conditional kernel, exterior-almost everywhere. -/
theorem ae_eq_insideGivenOutside_of_closedWindow {μ : Law} (hI : SineBetaDLR.UnitIntensity μ)
    {r : ℝ} (κ : Kernel Configuration Configuration) [IsFiniteKernel κ]
    (hκ : (μ : Measure Configuration).map (fun θ =>
        (θ.restrict (Icc (-r) r)ᶜ measurableSet_Icc.compl, θ.restrict (Icc (-r) r) measurableSet_Icc)) =
      (exteriorLaw μ r) ⊗ₘ κ) :
    κ =ᵐ[exteriorLaw μ r] insideGivenOutside μ r :=
  ae_eq_insideGivenOutside κ ((splitLaw_eq_closedWindow_of_unitIntensity hI r).trans hκ)

end

end CollisionNoncollision

end
