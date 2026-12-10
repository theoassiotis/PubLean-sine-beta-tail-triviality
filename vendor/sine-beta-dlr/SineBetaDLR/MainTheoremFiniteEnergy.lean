module

public import SineBetaDLR.MainTheoremExistenceInputs
public import SineBetaDLR.DLRCircularLimit
public import SineBetaDLR.RigidityFromLinearStatisticSineBeta

@[expose] public section

namespace SineBetaDLR

/-- The circular weak limit has unit intensity for every positive inverse temperature. -/
theorem IsSineBeta.unitIntensity {β : ℝ} (hβ : 0 < β) {P : PointProcess}
    (hP : IsSineBeta β P) : UnitIntensity P :=
  hP.unitIntensity_of_linearCircularArcCountBound hβ
    (((angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ).linearCircularArcCountBound hβ)

/-- Every solution is the circular weak limit, independently of the
finite-energy existence proof for that limit. -/
theorem theorem_1_1_identification : theorem_1_1_uniqueness := by
  intro q β hq hq₂ hβ S P hS hP
  exact hP.eq_sineBeta_of_exteriorCountInputs hq.le hq₂
    ((angularCircularVarianceBound_cbeta hβ).logarithmicCircularCumulativeBound hβ)
    (circularGapBregmanTransport_of_finitePotentialAboveTangent hβ
      (fun n _ => finitePotentialAboveTangent_of_triangular (gapTangentSpace n)))
    hS (hS.canonicalDLR hβ)

/-- The exact Theorem 1.1 with the remaining finite-energy existence input. -/
theorem theorem_1_1_of_finite_energy
    (hEnergy : ∀ (β : ℝ) (hβ : 0 < β),
      processEnergy (3 / 2) (nativeHuaPickrellSineBeta β hβ) < ⊤) :
    theorem_1_1 :=
  theorem_1_1_of_existence_inputs hEnergy canonicalDLR_nativeHuaPickrell

/-- Number rigidity is a consequence of the solution hypotheses. -/
theorem IsSolution.numberRigid {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P)
    (hq : 1 < q) (hq₂ : q < 2) : NumberRigid P := by
  have hβ := hP.2.2.1
  let S := nativeHuaPickrellSineBeta β hβ
  have hS : IsSineBeta β S := isSineBeta_nativeHuaPickrell β hβ
  have hPS := theorem_1_1_identification q β hq hq₂ hβ S P hS hP
  rw [hPS]
  exact hS.numberRigid hβ

end SineBetaDLR

end
