module

public import SineBetaDLR.PeriodicFieldCompactnessPairing
public import SineBetaDLR.PeriodicFieldCompactnessConstraints

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

local instance periodicFieldDivergence_configurationTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- Adjoin the exact cutoff correction at the reference cutoff to recover
the original point-charge field. -/
def periodicOriginalFieldOfCode (η : ℝ) (p : PeriodicFieldSample × Plane) : Plane :=
  periodicTruncatedFieldOfCode 0 p + cutoffCorrection p.1.1 η p.2

theorem measurable_periodicOriginalFieldOfCode (η : ℝ) :
    Measurable (periodicOriginalFieldOfCode η) :=
  (measurable_periodicTruncatedFieldOfCode 0).add
    ((measurable_cutoffCorrection η).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem periodicOriginalFieldOfCode_translate (η : ℝ) (t : ℤ) (z : PeriodicFieldSample) (X : Plane) :
    periodicOriginalFieldOfCode η (translatePeriodicFieldSample t z, X) =
      periodicOriginalFieldOfCode η (z, X + onAxis (t : ℝ)) := by
  rw [periodicOriginalFieldOfCode, periodicTruncatedFieldOfCode_translate, periodicOriginalFieldOfCode]
  exact congrArg (_ + ·) (cutoffCorrection_translate_horizontal z.1 η (t : ℝ) X)

theorem locallyLq_le_two_of_locallyLq_two {q : ℝ} {F : Plane → Plane} (hq : q ≤ 2)
    (hF : LocallyLq 2 F) : LocallyLq q F := by
  intro R hR
  let μ := (volume : Measure Plane).restrict (Metric.closedBall 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact (hF R hR).mono_exponent (ENNReal.ofReal_le_ofReal hq)

theorem locallyLq_periodicOriginalFieldOfCode {q η : ℝ} (hq : 0 < q) (hq₂ : q < 2)
    (z : PeriodicFieldSample) : LocallyLq q (fun X => periodicOriginalFieldOfCode η (z,X)) := by
  intro R hR
  exact ((locallyLq_le_two_of_locallyLq_two hq₂.le
    (locallyLq_two_periodicTruncatedFieldOfCode 0 z)) R hR).add
    (locallyLq_cutoffCorrection z.1 η hq hq₂ R hR)

theorem measurableSet_smearedDivergenceCompatible_periodicFieldCode (η : ℝ) (hη : 0 < η) (k : ℕ) :
    MeasurableSet {z : PeriodicFieldSample | SmearedDivergenceCompatible η z.1
      (fun X => periodicTruncatedFieldOfCode k (z,X))} := by
  have hEq : {z : PeriodicFieldSample | SmearedDivergenceCompatible η z.1
      (fun X => periodicTruncatedFieldOfCode k (z,X))} = ⋂ n : ℕ, ⋂ i : ℕ,
      {z : PeriodicFieldSample | (∫ X, fderiv ℝ (determiningBallTest n i).toFun X
        (periodicTruncatedFieldOfCode k (z,X))) = smearedChargeRHS η (determiningBallTest n i) z.1} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    exact smearedDivergenceCompatible_iff_determiningBallTest η hη z.1 _
      ((locallyLq_two_periodicTruncatedFieldOfCode k z).locallyIntegrable (by norm_num))
  rw [hEq]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro i
  let t := determiningBallTest n i
  have ht : Continuous (fderiv ℝ t.toFun) := t.smooth.continuous_fderiv (by norm_num)
  have hm : Measurable (fun p : PeriodicFieldSample × Plane =>
      fderiv ℝ t.toFun p.2 (periodicTruncatedFieldOfCode k p)) :=
    (show Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp
        ((ht.measurable.comp measurable_snd).prodMk (measurable_periodicTruncatedFieldOfCode k))
  exact measurableSet_eq_fun hm.stronglyMeasurable.integral_prod_right'.measurable
    ((measurable_smearedChargeRHS η t.smooth.continuous.measurable).comp measurable_fst)

theorem periodicFieldSampleLaw_ae_smearedDivergenceCompatible {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (Γ : Ω → Configuration) (hΓ : Measurable Γ)
    (F : ℕ → Ω × Plane → Plane) (hF : ∀ k, Measurable (F k))
    (hL : ∀ k (j : ℤ) ω, MemLp (fun X => F k (ω, X + onAxis (j : ℝ)))
      2 (volume.restrict (periodicFieldCell 0))) {η : ℝ} (hη : 0 < η) (k : ℕ)
    (hD : ∀ᵐ ω ∂μ.toMeasure, SmearedDivergenceCompatible η (Γ ω) (fun X => F k (ω,X))) :
    ∀ᵐ z ∂(periodicFieldSampleLaw F hL μ Γ).toMeasure,
      SmearedDivergenceCompatible η z.1 (fun X => periodicTruncatedFieldOfCode k (z,X)) := by
  apply (ae_map_iff (measurable_periodicFieldSampleCode F hL hΓ hF).aemeasurable
    (measurableSet_smearedDivergenceCompatible_periodicFieldCode η hη k)).mpr
  filter_upwards [hD] with ω hω
  intro φ hφ hc
  refine (integral_congr_ae ?_).trans (hω φ hφ hc)
  filter_upwards [periodicTruncatedFieldOfCode_sample_ae F hL Γ ω k] with X hX
  rw [hX]

/-- The weak-law limit satisfies the smeared divergence with the same charge test. -/
theorem ae_smearedDivergenceCompatible_periodicFieldCode_of_tendsto
    {P : ℕ → ProbabilityMeasure PeriodicFieldSample} {Q : ProbabilityMeasure PeriodicFieldSample}
    (h : Tendsto P atTop (𝓝 Q)) (B : PeriodicFieldCoordinateIndex → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 i) ∂(P n).toMeasure) ≤ B i)
    {η : ℝ} (hη : 0 < η) (k : ℕ)
    (hD : ∀ n, ∀ᵐ z ∂(P n).toMeasure, SmearedDivergenceCompatible η z.1
      (fun X => periodicTruncatedFieldOfCode k (z,X))) :
    ∀ᵐ z ∂Q.toMeasure, SmearedDivergenceCompatible η z.1
      (fun X => periodicTruncatedFieldOfCode k (z,X)) := by
  have hTests (m i : ℕ) : ∀ᵐ z ∂Q.toMeasure, (∫ X, fderiv ℝ (determiningBallTest m i).toFun X
      (periodicTruncatedFieldOfCode k (z,X))) = smearedChargeRHS η (determiningBallTest m i) z.1 := by
    let t := determiningBallTest m i
    have ht : ContDiff ℝ 1 t.toFun := t.smooth.of_le (by norm_num)
    have hc : HasCompactSupport t.toFun := t.hasCompactSupport
    obtain ⟨T, hT⟩ := exists_periodicDivergenceCellTest_finset hc
    let e : ℤ ↪ PeriodicFieldCoordinateIndex := ⟨fun j => (k,j), fun _ _ h => congrArg Prod.snd h⟩
    let v (i : PeriodicFieldCoordinateIndex) := periodicDivergenceCellTest t.toFun ht hc i.2
    have hId (z : PeriodicFieldSample) : (∫ X, fderiv ℝ t.toFun X (periodicTruncatedFieldOfCode k (z,X))) =
        ∑ i ∈ T.map e, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i)) (v i) := by
      simp only [Finset.sum_map, e, v]
      have hMeas : Measurable (fun X => periodicTruncatedFieldOfCode k (z,X)) :=
        (measurable_periodicTruncatedFieldOfCode k).comp (measurable_const.prodMk measurable_id)
      exact integral_fderiv_eq_sum_periodicDivergenceCellTest ht hc T hT
        hMeas (fun j => hilbertWeakCoordinateDecode (z.2 (k,j)))
        (periodicFieldOfRows_shift (fun j => hilbertWeakCoordinateDecode (z.2 (k,j))))
    have hCont := continuous_smearedChargeRHS hη t.smooth.continuous hc
    have hEq := ae_configuration_hilbertCoordinate_pairing_eq_of_tendsto h B hB hInt (T.map e) v hCont
      (fun n => (hD n).mono fun z hz => (hId z).symm.trans (hz _ t.smooth hc) |>.symm)
    filter_upwards [hEq] with z hz
    exact (hId z).trans hz.symm
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (hTests m)] with z hz
  exact (smearedDivergenceCompatible_iff_determiningBallTest η hη z.1 _
    ((locallyLq_two_periodicTruncatedFieldOfCode k z).locallyIntegrable (by norm_num))).mpr hz

end

end SineBetaDLR

end
