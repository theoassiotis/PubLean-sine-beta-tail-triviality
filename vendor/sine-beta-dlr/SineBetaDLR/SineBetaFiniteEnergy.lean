module

public import SineBetaDLR.PeriodicFieldCompactnessEnergy

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

local instance sineBetaFiniteEnergy_configurationTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- Every period-cell truncation has a finite area square integral. -/
theorem integrableOn_sq_periodicElectricTruncatedField {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun X => ‖periodicElectricTruncatedField hN u ε X‖ ^ 2) (periodicElectricCell N) := by
  have hSub : periodicElectricCell N ⊆ strip (N : ℝ) := by
    intro X hX
    change (0 : ℝ) ≤ X 0 ∧ X 0 < (N : ℝ) at hX
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) N, hX.1], hX.2.le⟩
  have hL : MemLp (periodicElectricTruncatedField hN u ε) 2 (volume.restrict (periodicElectricCell N)) :=
    (memLp_two_periodicPlanarTruncatedField_strip hN u hε (N : ℝ)).mono_measure
      (Measure.restrict_mono_set _ hSub)
  exact (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL

/-- Turn the exact finite periodic cell identity into the energy inequality
of the circular weak limit. The common field is recovered before the limits
in the definition of process energy. -/
theorem IsSineBeta.processEnergy_le_of_periodicCellEnergy {β q : ℝ} (hβ : 0 < β)
    (hq : 1 ≤ q) (hq₂ : q < 2) {P : PointProcess} (hP : IsSineBeta β P)
    (hCellEnergy : ∀ {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}, PeriodicElectricSmallCutoff u ε →
      (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖periodicElectricTruncatedField hN u ε X‖ ^ 2) +
        (N : ℝ) * Real.log ε = periodicEnergyValue N u + 4 * (N : ℝ) * ε) :
    processEnergy q P ≤ ((circularPeriodicEnergyExpectationConstant β + 1 : ℝ) : EReal) := by
  let laws (n : ℕ) := periodicCircularFieldSampleLaw β hβ (n+1) (Nat.succ_pos n)
  let B (i : PeriodicFieldCoordinateIndex) := periodicCircularFieldMomentBound β (periodicFieldLimitCutoff i.1)
  have hMarg : Tendsto (fun n => (laws n).map Prod.fst) atTop (𝓝 P) := by
    simpa only [laws, periodicCircularFieldSampleLaw_fst] using hP.tendsto_periodicCircularProcess hβ
  have hMom (n : ℕ) (i : PeriodicFieldCoordinateIndex) :
      (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 i) ∂(laws n).toMeasure) ≤ B i := by
    obtain ⟨k, j⟩ := i
    let hN := Nat.succ_pos n
    refine (periodicCircularFieldSampleLaw_moment_eq hβ (n+1) hN k j).le.trans ?_
    exact expected_periodicCircular_cutoffSquareCell_le_of_cellIdentity hβ (n+1) hN
      (fun {u ε} hε => integrableOn_sq_periodicElectricTruncatedField hN u hε.positive)
      (hCellEnergy hN) (periodicFieldLimitCutoff_pos k) j
  have hStat (n : ℕ) (j : ℤ) : (laws n).map (translatePeriodicFieldSample j) = laws n :=
    periodicCircularFieldSampleLaw_translate β hβ (n+1) (Nat.succ_pos n) j
  have hDiv (n : ℕ) : ∀ᵐ z ∂(laws n).toMeasure,
      SmearedDivergenceCompatible (periodicFieldLimitCutoff 0) z.1
      (fun X => periodicTruncatedFieldOfCode 0 (z,X)) := by
    let N := n+1
    let hN : 0 < N := Nat.succ_pos n
    let μ : ProbabilityMeasure (Fin N → CircularAngle) :=
      ⟨circularAngleLaw β N, circularAngleLaw_probability hβ N⟩
    apply periodicFieldSampleLaw_ae_smearedDivergenceCompatible μ
      (periodicCircularLift N hN) (measurable_periodicCircularLift N hN)
      (periodicCircularTruncations N hN) (measurable_periodicCircularTruncations N hN)
      (memLp_periodicCircularTruncations N hN) (periodicFieldLimitCutoff_pos 0) 0
    apply ae_of_all
    intro θ
    obtain ⟨hL, hD⟩ := periodicCircularField_compatible (q := q) (zero_lt_one.trans_le hq) hq₂ N hN θ
    exact hD.truncated hL hq hq₂ (periodicFieldLimitCutoff_pos 0)
  have hLink (n k : ℕ) : ∀ᵐ z ∂(laws n).toMeasure,
      PeriodicFieldCutoffLink (periodicFieldLimitCutoff k) (periodicFieldLimitCutoff 0) k z := by
    let N := n+1
    let hN : 0 < N := Nat.succ_pos n
    let μ : ProbabilityMeasure (Fin N → CircularAngle) :=
      ⟨circularAngleLaw β N, circularAngleLaw_probability hβ N⟩
    apply periodicFieldSampleLaw_ae_cutoffLink μ (periodicCircularLift N hN)
      (measurable_periodicCircularLift N hN) (periodicCircularTruncations N hN)
      (measurable_periodicCircularTruncations N hN) (memLp_periodicCircularTruncations N hN)
      (periodicFieldLimitCutoff k) (periodicFieldLimitCutoff 0) k
    apply ae_of_all
    intro θ
    apply ae_of_all
    intro X
    change periodicCircularField N hN θ X - cutoffCorrection (periodicCircularLift N hN θ)
        (periodicFieldLimitCutoff k) X =
      periodicCircularField N hN θ X - cutoffCorrection (periodicCircularLift N hN θ)
        (periodicFieldLimitCutoff 0) X +
        (cutoffCorrection (periodicCircularLift N hN θ) (periodicFieldLimitCutoff 0) X -
          cutoffCorrection (periodicCircularLift N hN θ) (periodicFieldLimitCutoff k) X)
    abel
  obtain ⟨Q, hQm, hQs, hQc, hQk, hQb, hQr⟩ := exists_stationary_periodicFieldLimit laws P hMarg
    periodicFieldLimitCutoff periodicFieldLimitCutoff_pos periodicFieldLimitCutoff_le_initial
    B (fun i => periodicCircularFieldMomentBound_lt_top β _) hMom hStat hDiv hLink hq hq₂
  let E (z : PeriodicFieldSample) (X : Plane) := periodicOriginalFieldOfCode (periodicFieldLimitCutoff 0) (z,X)
  have hE : Measurable (Function.uncurry E) := measurable_periodicOriginalFieldOfCode _
  refine processEnergy_le_of_periodicFieldLimit (β := β) hq hq₂ P hQm hQs hE hQc
    (periodicOriginalFieldOfCode_translate _) (fun k => hQr.mono fun z h => h (k,0)) ?_
    (fun k => hQb (k,0))
  exact fun k => Measure.ae_ae_of_ae_prod (hQk k)

end

end SineBetaDLR

end
