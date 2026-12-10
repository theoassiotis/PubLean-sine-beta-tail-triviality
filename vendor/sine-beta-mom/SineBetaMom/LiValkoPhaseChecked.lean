module

public import SineBetaMom.LiValkoPhaseReduction
import SineBetaMom.ReversedCanonicalLogFrameDataResidual

@[expose] public section

open Filter MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- The canonical phase on the actual reversed Brownian source satisfies the
compact-interval probability residual required by the count comparison. -/
theorem reversedCanonicalCountResidualReference_checked {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    ReversedCanonicalCountResidualReference μ := by
  intro β δ hβ hδ X hX h₀ hLeft
  let P := phaseModelWithDriverPath (reversedCanonicalCountSourceLaw μ δ)
    reversedCanonicalCountSourceDriver (fun _ _ _ => 0) reversedCanonicalCountSourceTerminal
  have hProb : IsProbabilityMeasure P.law :=
    isProbabilityMeasure_reversedCanonicalCountSourceLaw hB hδ
  have hNoise : IsBrownianNoise P := isBrownianNoise_reversedCanonicalCountSource hB hδ _
  have hPast : MeasurePreserving reversedCanonicalCountSourcePast P.law (μ.prod μ) :=
    measurePreserving_reversedCanonicalCountSourcePast hB hδ
  have hDriver : ∀ᵐ ω ∂P.law, ∀ t ≤ 0, P.noise t ω =
      reversedCanonicalSignedSwap (negativeBrownianDriver (reversedCanonicalCountSourcePast ω) t) :=
    Eventually.of_forall fun ω _ ht => reversedCanonicalCountSourceDriver_eq_source ω ht
  exact tendstoInMeasure_reversedCanonicalUpwardLogPhase_residual hB β δ hβ hδ X hX h₀ hLeft
    P hProb hNoise reversedCanonicalCountSourcePast hPast hDriver

/-- The joint spectrum-to-phase count law for the Brownian Dirac operators. -/
theorem brownianPhaseCountReference_checked {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ) :
    BrownianPhaseCountReference μ μ :=
  brownianPhaseCountReference_of_canonicalResidual hB
    (reversedCanonicalCountResidualReference_checked hB)

/-- The simultaneous phase process exists at every nonnegative real tilt. -/
theorem phaseExistence_checked : phaseExistence := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  intro β δ hβ hδ
  obtain ⟨P, hP, _⟩ := brownianPhaseCountReference_checked hB β δ hβ hδ
  exact ⟨P, hP⟩

/-- The positive-tilt operator coupling and phase counts of the pre-product
limit in Proposition 2.7. -/
theorem liValkoOperatorAndPhaseReference_checked : LiValkoOperatorAndPhaseReference := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  have hPhase := brownianPhaseCountReference_checked hB
  exact liValkoOperatorAndPhaseReference_of_BrownianDiracCouplings hB hB
    (fun _ _ hβ hδ => exists_jacobiBrownianArrayCoupling_checked hβ hδ.le hB hB)
    (fun β δ hβ hδ => hPhase β δ hβ hδ.le)

/-- The normalized stochastic zeta exists as the locally uniform symmetric
product of the real phase points. -/
theorem zetaExistence_checked : zetaExistence :=
  zetaExistence_of_liValkoSecularReference
    (liValkoSecularReference_of_pointwiseDeterminant
      (liValkoPointwiseDeterminantReference_of_sharp
        (liValkoPointwiseSecularReference_of_operatorAndPhase liValkoOperatorAndPhaseReference_checked)
        prove_theorem2_11))
    realZeroCartwrightFactorization_checked prove_theorem2_11

/-- The zero-tilt operator coupling and identification with the Sine phase
counts needed for the local factorial limit. -/
theorem sineReciprocalOperatorAndPhaseReference_checked : SineReciprocalOperatorAndPhaseReference := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  apply sineReciprocalOperatorAndPhaseReference_of_BrownianDiracCouplings hB hB _
    (brownianPhaseCountReference_checked hB)
  intro β hβ
  obtain ⟨C, _⟩ := exists_jacobiBrownianArrayCoupling_checked hβ (show 0 ≤ (0 : ℝ) by rfl) hB hB
  exact ⟨C⟩

/-- The Sine local limit for ordered factorial tests in any phase model. -/
theorem sineBetaFactorialLocalLimitExistence_checked : sineBetaFactorialLocalLimitExistence := by
  apply sineBetaFactorialLocalLimitExistence_of_reference _ prove_phaseCountLawUnique
  intro β hβ
  obtain ⟨S, O, hS, hLaw⟩ := sineReciprocalOperatorAndPhaseReference_checked β hβ
  exact ⟨S, hS, sineSpectralCoupling_of_reciprocalOperator hS O hLaw⟩

/-- Both supercritical moment limits and the correlation theorem of the paper. -/
theorem mainTheorems_checked : theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  exact mainTheorems_of_BrownianPhaseCountReference hB hB (brownianPhaseCountReference_checked hB)

theorem theorem1_7_integer_checked : theorem1_7_integer := mainTheorems_checked.1

theorem theorem1_7_real_checked : theorem1_7_real := mainTheorems_checked.2.1

theorem theorem1_8_checked : theorem1_8 := mainTheorems_checked.2.2

end SineBetaMom

end
