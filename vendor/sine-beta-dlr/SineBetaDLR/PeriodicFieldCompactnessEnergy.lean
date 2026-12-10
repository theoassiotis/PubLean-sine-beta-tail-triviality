module

public import SineBetaDLR.PeriodicCircularFieldLimit
public import SineBetaDLR.PeriodicFieldCompactnessLimit

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The raw expected square of the actual truncation equals the Hilbert
coordinate moment when the joint weak code represents that same field. -/
theorem expected_periodicField_unitCell_sq_eq {Q : ProbabilityMeasure PeriodicFieldSample}
    {E : PeriodicFieldSample → Plane → Plane} (k : ℕ)
    (hRange : ∀ᵐ z ∂Q.toMeasure, z.2 (k,0) ∈ range (hilbertWeakCoordinates : PeriodicFieldCellL2 → ℕ → ℝ))
    (hLink : ∀ᵐ z ∂Q.toMeasure, truncatedField z.1 (E z) (periodicFieldLimitCutoff k) =ᵐ[volume]
      fun X => periodicTruncatedFieldOfCode k (z,X)) :
    (∫⁻ z, (∫⁻ X in periodicFieldCell 0, ENNReal.ofReal
      (‖truncatedField z.1 (E z) (periodicFieldLimitCutoff k) X‖ ^ 2)) ∂Q.toMeasure) =
        ∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,0)) ∂Q.toMeasure := by
  apply lintegral_congr_ae
  filter_upwards [hRange, hLink] with z hz he
  rw [← lintegral_sq_periodicTruncatedFieldOfCode k 0 z hz]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with X hX
  rw [hX]

/-- A stationary common field with the weak limiting cell moments satisfies
finite process energy, using the actual truncation at each cutoff. -/
theorem processEnergy_le_of_periodicFieldLimit {q β : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    {Q : ProbabilityMeasure PeriodicFieldSample} (P : PointProcess)
    (hMarg : Q.map Prod.fst = P)
    (hStat : ∀ j : ℤ, Q.map (translatePeriodicFieldSample j) = Q)
    {E : PeriodicFieldSample → Plane → Plane} (hE : Measurable (Function.uncurry E))
    (hCompat : ∀ᵐ z ∂Q.toMeasure, LocallyLq q (E z) ∧ DivergenceCompatible z.1 (E z))
    (hCov : ∀ j z X, E (translatePeriodicFieldSample j z) X = E z (X + onAxis (j : ℝ)))
    (hRange : ∀ k, ∀ᵐ z ∂Q.toMeasure,
      z.2 (k,0) ∈ range (hilbertWeakCoordinates : PeriodicFieldCellL2 → ℕ → ℝ))
    (hLink : ∀ k, ∀ᵐ z ∂Q.toMeasure, truncatedField z.1 (E z) (periodicFieldLimitCutoff k) =ᵐ[volume]
      fun X => periodicTruncatedFieldOfCode k (z,X))
    (hMom : ∀ k, (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,0)) ∂Q.toMeasure) ≤
      periodicCircularFieldMomentBound β (periodicFieldLimitCutoff k)) :
    processEnergy q P ≤ ((circularPeriodicEnergyExpectationConstant β + 1 : ℝ) : EReal) := by
  let μ := Q.toMeasure
  have hLaw : μ.map Prod.fst = (P : Measure Configuration) := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hMarg
  have hInv (j : ℤ) : μ.map (translatePeriodicFieldSample j) = μ := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure (hStat j)
  refine processEnergy_le_of_integerStationaryCutoffBudgets hq hq₂ P measurable_fst hLaw hE
    hCompat tendsto_periodicFieldLimitCutoff translatePeriodicFieldSample measurable_translatePeriodicFieldSample
    translatePeriodicFieldSample_zero translatePeriodicFieldSample_add hInv ?_ ?_
  · intro k j
    apply ae_of_all
    rintro ⟨z, X⟩
    have he : E (translatePeriodicFieldSample j z) = translateField (j : ℝ) (E z) :=
      funext (hCov j z)
    change ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal
      (‖truncatedField (z.1.translate (j : ℝ)) (E (translatePeriodicFieldSample j z))
        (periodicFieldLimitCutoff k) X‖ ^ 2) = _
    rw [he, truncatedField_translate]
    rfl
  · have hLog := (Real.tendsto_log_nhdsGT_zero.comp tendsto_periodicFieldLimitCutoff).eventually
      (eventually_le_atBot (circularPeriodicEnergyExpectationConstant β))
    filter_upwards [hLog] with k hk
    let ε := periodicFieldLimitCutoff k
    let F (p : PeriodicFieldSample × Plane) := ENNReal.ofReal (‖truncatedField p.1.1 (E p.1) ε p.2‖ ^ 2)
    have hScale : (∫⁻ z, horizontalCellMass (scaledCutoffSquareField Prod.fst E ε) z 0 1 ∂μ) =
        ENNReal.ofReal ((2 * Real.pi)⁻¹) *
          ∫⁻ z, (∫⁻ X in periodicFieldCell 0, F (z,X)) ∂μ := by
      unfold horizontalCellMass scaledCutoffSquareField
      rw [← show periodicFieldCell 0 = {X : Plane | X 0 ∈ Ico 0 1} by
        simp only [periodicFieldCell, Int.cast_zero, zero_add]]
      change (∫⁻ z, (∫⁻ X in periodicFieldCell 0, ENNReal.ofReal ((2 * Real.pi)⁻¹) * F (z,X)) ∂μ) = _
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hp := Real.two_pi_pos
    have he := periodicFieldLimitCutoff_pos k
    have hε : ε ≤ 1/4 := by
      refine (periodicFieldLimitCutoff_le_initial k).trans ?_
      norm_num [periodicFieldLimitCutoff]
    have hb : 0 ≤ circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε := by
      change Real.log ε ≤ circularPeriodicEnergyExpectationConstant β at hk
      linarith
    change ((∫⁻ z, horizontalCellMass (scaledCutoffSquareField Prod.fst E ε) z 0 1 ∂μ) : EReal) +
      (Real.log ε : EReal) ≤ _
    rw [hScale]
    have hRaw : (∫⁻ z, (∫⁻ X in periodicFieldCell 0, F (z,X)) ∂μ) ≤ periodicCircularFieldMomentBound β ε :=
      (expected_periodicField_unitCell_sq_eq k (hRange k) (hLink k)).le.trans (hMom k)
    have hBound : ENNReal.ofReal ((2 * Real.pi)⁻¹) *
        (∫⁻ z, (∫⁻ X in periodicFieldCell 0, F (z,X)) ∂μ) ≤
        ENNReal.ofReal ((2 * Real.pi)⁻¹) * periodicCircularFieldMomentBound β ε := by
      gcongr
    unfold periodicCircularFieldMomentBound at hBound
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ← mul_assoc,
      inv_mul_cancel₀ hp.ne', one_mul] at hBound
    calc
      _ ≤ (ENNReal.ofReal (circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε) : EReal) +
          (Real.log ε : EReal) :=
        add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hBound) le_rfl
      _ = ((circularPeriodicEnergyExpectationConstant β + 4 * ε : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hb, ← EReal.coe_add, sub_add_cancel]
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (by linarith)

end

end SineBetaDLR

end
