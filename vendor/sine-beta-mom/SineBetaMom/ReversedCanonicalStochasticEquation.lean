module

public import SineBetaMom.ReversedCanonicalStochasticResidual
public import SineBetaMom.ReversedCanonicalRawPastEquation

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- The checked moving-frame residual uses exactly the project's source
left Brownian sums, with no time or noise renormalization. -/
theorem reversedCanonicalStochasticPhaseResidual_eq_phaseNoiseSum
    (P : PhaseModel) (β δ spectral a b : ℝ) (Φ : ℝ → ℝ → P.Sample → ℝ)
    (n : ℕ) (ω : P.Sample) :
    reversedCanonicalStochasticPhaseResidual P β δ spectral a b (Φ spectral) n ω =
      Φ spectral b ω-Φ spectral a ω-
        (∫ t in Icc a b, phaseDrift β δ spectral t (Φ spectral t ω))-
        phaseNoiseSum (phaseWithSameNoise P Φ) spectral a b n ω := by
  rfl

end SineBetaMom

end
