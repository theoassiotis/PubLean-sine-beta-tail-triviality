module

public import SineBetaMom.CartwrightCircleConvergence
public import SineBetaMom.ReferenceMainResults

@[expose] public section

namespace SineBetaMom

/-- Both moment limits from the remaining positive-tilt stochastic reference. -/
theorem momentTheorems_of_JacobiOperatorReference
    (hJacobi : LiValkoOperatorAndPhaseReference) :
    theorem1_7_integer ∧ theorem1_7_real :=
  momentTheorems_of_JacobiReference hJacobi realZeroCartwrightFactorization_checked

/-- Both branches of Theorem 1.7 and Theorem 1.8 from the two stochastic
operator and phase references. The real-zero Cartwright product is checked. -/
theorem mainTheorems_of_stochasticOperatorReferences
    (hJacobi : LiValkoOperatorAndPhaseReference) (hSine : ValkoViragOperatorAndPhaseReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_operatorReferences hJacobi realZeroCartwrightFactorization_checked hSine

end SineBetaMom

end
