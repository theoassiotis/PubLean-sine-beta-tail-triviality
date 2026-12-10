module

public import SineBetaMom.CartwrightCheckedResults
public import SineBetaMom.SineReciprocalReference

@[expose] public section

open MeasureTheory

namespace SineBetaMom

/-- The zero-tilt reciprocal spectrum and a phase realization, connected
only by the law of their joint rational interval counts. -/
def SineReciprocalOperatorAndPhaseReference : Prop :=
  ∀ β : ℝ, 0 < β → ∃ (S : PhaseModel) (O : SineReciprocalOperatorReference β),
    IsPhaseModel S β 0 ∧ S.law.map (phaseRationalIntervalCounts S) = O.law.map O.rationalCounts

/-- Both moment branches and the correlation formula from the operator and
phase references, using the equivalent padded reciprocal local limit. -/
theorem mainTheorems_of_JacobiAndReciprocalReferences (hJacobi : LiValkoOperatorAndPhaseReference)
    (hSine : SineReciprocalOperatorAndPhaseReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  have hSpectral : ValkoViragSpectralReference := by
    intro β hβ
    obtain ⟨S,O,hS,hLaw⟩ := hSine β hβ
    exact ⟨S,hS,sineSpectralCoupling_of_reciprocalOperator hS O hLaw⟩
  exact mainTheorems_of_sourceInputs killipNenciuMonicFiniteEvaluations
    (liValkoPointwiseDeterminantReference_of_sharp
      (liValkoPointwiseSecularReference_of_operatorAndPhase hJacobi) prove_theorem2_11)
    realZeroCartwrightFactorization_checked terminalPhaseArrayLawUnique hSpectral

end SineBetaMom

end
