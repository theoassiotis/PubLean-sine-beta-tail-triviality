module

public import SineBetaMom.CJGaussianDiracCoupling
public import SineBetaMom.HyperbolicReflectedUpwardAssemblyCount

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- The exact upward joint law and deterministic spectrum comparison reduce
the Brownian phase-count reference to the source canonical phase equation. -/
theorem brownianPhaseCountReference_of_canonicalResidual
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hPhase : ReversedCanonicalCountResidualReference μ) :
    BrownianPhaseCountReference μ μ :=
  brownianPhaseCountReference_of_reversedCanonicalJointLaw hB
    (reversedCanonicalUpwardJointLaw_of_brownian hB) hPhase

/-- Both moment limits and the Sine correlation theorem from the remaining
compact-interval canonical phase equation in probability. -/
theorem mainTheorems_of_canonicalResidual
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hPhase : ReversedCanonicalCountResidualReference μ) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_BrownianPhaseCountReference hB hB
    (brownianPhaseCountReference_of_canonicalResidual hB hPhase)

end SineBetaMom

end
