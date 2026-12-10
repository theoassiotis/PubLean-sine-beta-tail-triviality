module

public import SineBetaDLR.RigidityFromLinearStatisticLogarithmic
public import SineBetaDLR.CircularArcFourierVariance
public import SineBetaDLR.CircularLimitVariance
public import SineBetaDLR.CircularLimitUniqueness
public import SineBetaDLR.HuaPickrellNativeLimit

@[expose] public section

open MeasureTheory OrbitalBetaRandomEntire

namespace SineBetaDLR

noncomputable section

/-- The pinned angular cumulative estimate gives a logarithmic interval-count
bound for the native Hua–Pickrell limit. -/
theorem nativeHuaPickrellSineBeta_logarithmicCountDiscrepancy (β : ℝ) (hβ : 0 < β)
    (hVar : LogarithmicCircularCumulativeBound β) :
    LogarithmicCountDiscrepancy (nativeHuaPickrellSineBeta β hβ) := by
  let P := nativeHuaPickrellSineBeta β hβ
  let μ := nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter
  have hI : UnitIntensity P := (isSineBeta_nativeHuaPickrell β hβ).unitIntensity_of_linearCircularArcCountBound
    hβ (hVar.linearCircularArcCountBound hβ)
  have hY : (μ : Measure OV.InterlacingArray).map nativeHuaPickrellCayleyBoundary =
      (P : Measure Configuration) := by
    unfold P nativeHuaPickrellSineBeta
    rw [ProbabilityMeasure.toMeasure_map]
  exact countDiscrepancySecondMoment_le_log_of_coupled_circular_limit
    (μ : Measure OV.InterlacingArray) hβ hVar hI measurable_nativeHuaPickrellCayleyRow
    measurable_nativeHuaPickrellCayleyBoundary (nativeHuaPickrellCayleyRow_law β hβ) hY
    (nativeHuaPickrellCayleyRow_ae_tendsto β hβ)

/-- The native Hua–Pickrell limit is number rigid under the angular cumulative estimate. -/
theorem nativeHuaPickrellSineBeta_numberRigid (β : ℝ) (hβ : 0 < β)
    (hVar : LogarithmicCircularCumulativeBound β) :
    NumberRigid (nativeHuaPickrellSineBeta β hβ) := by
  have hP := isSineBeta_nativeHuaPickrell β hβ
  have hI := hP.unitIntensity_of_linearCircularArcCountBound hβ (hVar.linearCircularArcCountBound hβ)
  exact numberRigid_of_logarithmicCountDiscrepancy (hP.isStationary hβ) hI
    (nativeHuaPickrellSineBeta_logarithmicCountDiscrepancy β hβ hVar)

/-- Every circular weak-limit witness satisfies number rigidity under the angular cumulative estimate. -/
theorem IsSineBeta.numberRigid_of_logarithmicCircularCumulativeBound {β : ℝ} (hβ : 0 < β)
    (hVar : LogarithmicCircularCumulativeBound β) {P : PointProcess}
    (hP : IsSineBeta β P) : NumberRigid P := by
  rw [hP.unique (isSineBeta_nativeHuaPickrell β hβ)]
  exact nativeHuaPickrellSineBeta_numberRigid β hβ hVar

/-- Every Sine beta process for positive β is number rigid. -/
theorem IsSineBeta.numberRigid {β : ℝ} (hβ : 0 < β) {P : PointProcess}
    (hP : IsSineBeta β P) : NumberRigid P :=
  hP.numberRigid_of_logarithmicCircularCumulativeBound hβ
    ((angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ)

theorem nativeHuaPickrellSineBeta_numberRigid_of_pos (β : ℝ) (hβ : 0 < β) :
    NumberRigid (nativeHuaPickrellSineBeta β hβ) :=
  (isSineBeta_nativeHuaPickrell β hβ).numberRigid hβ

end

end SineBetaDLR

end
