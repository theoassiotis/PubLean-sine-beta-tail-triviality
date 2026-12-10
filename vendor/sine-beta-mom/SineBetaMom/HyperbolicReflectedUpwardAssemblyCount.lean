module

public import SineBetaMom.HyperbolicReflectedUpwardAssemblyFull
public import SineBetaMom.ReversedCanonicalCountReference
import Mathlib.Tactic.Linarith

@[expose] public section

open ProbabilityTheory

namespace SineBetaMom

/-- The constructed reflected diffusion supplies the exact independent
upward geometry and Pearson boundary reference in the phase-count proof. -/
theorem reversedCanonicalUpwardJointLaw_of_brownian
    {μ : MeasureTheory.Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ) :
    ReversedCanonicalUpwardJointLaw μ := by
  intro δ hδ
  exact map_hyperbolicEndpointClockEndpoint_reflected_eq_prod hμ hμ (by linarith)

/-- The same reference law at every deterministic cutoff. -/
theorem reversedCanonicalUpwardStoppedJointLaw_of_brownian
    {μ : MeasureTheory.Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ) :
    ReversedCanonicalUpwardStoppedJointLaw μ := by
  intro δ hδ T
  exact map_hyperbolicEndpointClockEndpoint_reflected_stopped_eq_prod_of_brownian hμ hμ (by linarith) T

end SineBetaMom

end
