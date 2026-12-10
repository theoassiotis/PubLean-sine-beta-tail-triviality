module

public import SineBetaMom.CartwrightFactorization
public import SineBetaMom.ReferenceMainResults

@[expose] public section

namespace SineBetaMom

/-- Both moment limits with the Jacobi reference and the two classical
Cartwright asymptotics. The symmetric factorization itself is checked. -/
theorem momentTheorems_of_JacobiReference_and_cartwrightAsymptotics
    (hJacobi : LiValkoOperatorAndPhaseReference)
    (hIndicator : RealZeroCartwrightIndicatorAsymptotics) (hDensity : RealZeroCartwrightBalancedDensities) :
    theorem1_7_integer ∧ theorem1_7_real :=
  momentTheorems_of_JacobiReference hJacobi
    (realZeroCartwrightFactorization_of_asymptotics hIndicator hDensity)

/-- Both branches of Theorem 1.7 and Theorem 1.8 retain the two operator
references and the indicator and zero-density asymptotics from Levin. -/
theorem mainTheorems_of_operatorReferences_and_cartwrightAsymptotics
    (hJacobi : LiValkoOperatorAndPhaseReference) (hSine : ValkoViragOperatorAndPhaseReference)
    (hIndicator : RealZeroCartwrightIndicatorAsymptotics) (hDensity : RealZeroCartwrightBalancedDensities) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_operatorReferences hJacobi
    (realZeroCartwrightFactorization_of_asymptotics hIndicator hDensity) hSine

end SineBetaMom

end
