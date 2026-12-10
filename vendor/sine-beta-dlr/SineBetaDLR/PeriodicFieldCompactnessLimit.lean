module

public import SineBetaDLR.PeriodicFieldCompactnessCutoffLink

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

local instance periodicFieldLimit_configurationTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

theorem PeriodicFieldCutoffLink.ae_truncated_original {α η : ℝ} {k : ℕ} {z : PeriodicFieldSample}
    (h : PeriodicFieldCutoffLink α η k z) :
    (fun X => truncatedField z.1 (fun Y => periodicOriginalFieldOfCode η (z,Y)) α X) =ᵐ[volume]
      fun X => periodicTruncatedFieldOfCode k (z,X) := by
  filter_upwards [h] with X hX
  change (periodicTruncatedFieldOfCode 0 (z,X) + cutoffCorrection z.1 η X -
    cutoffCorrection z.1 α X) = periodicTruncatedFieldOfCode k (z,X)
  rw [hX]
  abel

theorem lintegral_sq_periodicTruncatedFieldOfCode (k : ℕ) (j : ℤ) (z : PeriodicFieldSample)
    (hz : z.2 (k,j) ∈ range (hilbertWeakCoordinates : PeriodicFieldCellL2 → ℕ → ℝ)) :
    (∫⁻ X in periodicFieldCell j, ENNReal.ofReal (‖periodicTruncatedFieldOfCode k (z,X)‖ ^ 2)) =
      hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 (k,j)) := by
  let v : PeriodicFieldCellL2 := hilbertWeakCoordinateDecode (z.2 (k,j))
  have hShift : (fun X => periodicTruncatedFieldOfCode k (z, X + onAxis (j : ℝ))) =ᵐ[
      volume.restrict (periodicFieldCell 0)] v :=
    periodicFieldOfRows_shift (fun j' => hilbertWeakCoordinateDecode (z.2 (k,j'))) j
  have hMem := (Lp.memLp v).ae_eq hShift.symm
  have hEq : hMem.toLp (fun X => periodicTruncatedFieldOfCode k (z, X + onAxis (j : ℝ))) = v :=
    Lp.ext ((hMem.coeFn_toLp).trans hShift)
  have hMeas : Measurable (fun X => ENNReal.ofReal (‖periodicTruncatedFieldOfCode k (z,X)‖ ^ 2)) :=
    (((measurable_periodicTruncatedFieldOfCode k).comp (measurable_const.prodMk measurable_id)).norm.pow_const
      2).ennreal_ofReal
  have hCode : hilbertWeakCoordinates v = z.2 (k,j) := hilbertWeakCoordinates_decode hz
  calc
    _ = ∫⁻ X, ENNReal.ofReal (‖periodicTruncatedFieldOfCode k (z, X + onAxis (j : ℝ))‖ ^ 2)
          ∂volume.restrict (periodicFieldCell 0) := by
        rw [← (measurePreserving_periodicFieldCell_shift j).map_eq,
          lintegral_map hMeas (measurePreserving_periodicFieldCell_shift j).measurable]
    _ = ENNReal.ofReal (‖v‖ ^ 2) := (ofReal_sq_norm_toLp_eq_lintegral hMem).symm.trans (by rw [hEq])
    _ = _ := by rw [← hCode, hilbertWeakCoordinateSq_coordinates]

/-- Compactness of stationary periodic field laws. All sampled cutoffs share the
same compatible original field in the limit, and each cutoff keeps its expected
cell budget. The local marginal is the prescribed vague limit of configurations. -/
theorem exists_stationary_periodicFieldLimit
    (P : ℕ → ProbabilityMeasure PeriodicFieldSample) (Pinf : PointProcess)
    (hPinf : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 Pinf))
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεle : ∀ k, ε k ≤ ε 0)
    (B : PeriodicFieldCoordinateIndex → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hMom : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 i) ∂(P n).toMeasure) ≤ B i)
    (hStat : ∀ n t, (P n).map (translatePeriodicFieldSample t) = P n)
    (hDiv : ∀ n, ∀ᵐ z ∂(P n).toMeasure, SmearedDivergenceCompatible (ε 0) z.1
      (fun X => periodicTruncatedFieldOfCode 0 (z,X)))
    (hLink : ∀ n k, ∀ᵐ z ∂(P n).toMeasure, PeriodicFieldCutoffLink (ε k) (ε 0) k z)
    {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) :
    ∃ Q : ProbabilityMeasure PeriodicFieldSample,
      Q.map Prod.fst = Pinf ∧
      (∀ t, Q.map (translatePeriodicFieldSample t) = Q) ∧
      (∀ᵐ z ∂Q.toMeasure, LocallyLq q (fun X => periodicOriginalFieldOfCode (ε 0) (z,X)) ∧
        DivergenceCompatible z.1 (fun X => periodicOriginalFieldOfCode (ε 0) (z,X))) ∧
      (∀ k, ∀ᵐ p ∂Q.toMeasure.prod (volume : Measure Plane),
        truncatedField p.1.1 (fun Y => periodicOriginalFieldOfCode (ε 0) (p.1,Y)) (ε k) p.2 =
          periodicTruncatedFieldOfCode k p) ∧
      (∀ i, (∫⁻ z, hilbertWeakCoordinateSq (H := PeriodicFieldCellL2) (z.2 i) ∂Q.toMeasure) ≤ B i) ∧
      (∀ᵐ z ∂Q.toMeasure, ∀ i, z.2 i ∈
        range (hilbertWeakCoordinates : PeriodicFieldCellL2 → ℕ → ℝ)) := by
  obtain ⟨Q, s, _, hsQ, hm, hQ, hRange⟩ :=
    exists_configuration_weakSubsequence_of_hilbert_coordinate_bounds P Pinf hPinf B hB hMom
  refine ⟨Q, hm, fun t => ?_, ?_, fun k => ?_, hQ, hRange⟩
  · exact probability_map_eq_self_of_configuration_weak_limit hsQ
      (continuous_translatePeriodicFieldSample t) (fun n => hStat (s n) t)
  · have hSD := ae_smearedDivergenceCompatible_periodicFieldCode_of_tendsto hsQ B hB
      (fun n i => hMom (s n) i) (hε 0) 0 (fun n => hDiv (s n))
    filter_upwards [hSD] with z hz
    exact ⟨locallyLq_periodicOriginalFieldOfCode (zero_lt_one.trans_le hq) hq₂ z,
      hz.original (locallyLq_le_two_of_locallyLq_two hq₂.le
        (locallyLq_two_periodicTruncatedFieldOfCode 0 z)) hq hq₂ (hε 0)⟩
  · have hLK := ae_periodicFieldCutoffLink_of_tendsto hsQ B hB (fun n i => hMom (s n) i) hε hεle k
      (fun n => hLink (s n) k)
    have hMeas : Measurable (fun p : PeriodicFieldSample × Plane =>
        truncatedField p.1.1 (fun Y => periodicOriginalFieldOfCode (ε 0) (p.1,Y)) (ε k) p.2) :=
      (measurable_periodicOriginalFieldOfCode (ε 0)).sub
        ((measurable_cutoffCorrection (ε k)).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMeas (measurable_periodicTruncatedFieldOfCode k))).mpr
      (hLK.mono fun _ hz => hz.ae_truncated_original)

end

end SineBetaDLR

end
