module

public import SineBetaDLR.MainTheoremFiniteEnergy
public import SineBetaDLR.SineBetaFiniteEnergy
public import SineBetaDLR.PeriodicElectricEnergyIdentityStrip

@[expose] public section

namespace SineBetaDLR

/-- The circular weak limit has finite divergence-compatible energy. -/
theorem IsSineBeta.processEnergy_lt_top {β q : ℝ} (hβ : 0 < β)
    (hq : 1 ≤ q) (hq₂ : q < 2) {P : PointProcess} (hP : IsSineBeta β P) :
    processEnergy q P < ⊤ :=
  (hP.processEnergy_le_of_periodicCellEnergy hβ hq hq₂
    (fun {_} hN {_ _} hε => periodicElectricCellEnergy_eq hN hε)).trans_lt (EReal.coe_lt_top _)

/-- The existence half of Theorem 1.1, for the exact circular weak limit. -/
theorem theorem_1_1_existence_proof : theorem_1_1_existence := by
  intro q β hq hq₂ hβ
  have hS := isSineBeta_nativeHuaPickrell β hβ
  exact ⟨_, hS, hS.isSolution_of_finiteEnergy_canonicalDLR hβ
    (hS.processEnergy_lt_top hβ hq.le hq₂) (hS.canonicalDLR hβ)⟩

/-- Assiotis, arXiv:2609.06832v1, Theorem 1.1. -/
theorem theorem_1_1_proof : theorem_1_1 :=
  theorem_1_1_of_finite_energy (fun β hβ =>
    (isSineBeta_nativeHuaPickrell β hβ).processEnergy_lt_top hβ (by norm_num) (by norm_num))

end SineBetaDLR

end
