module

public import SineBetaDLR.CyclicGapAffineTransport
public import SineBetaDLR.CyclicGapGibbsMeasure

@[expose] public section

namespace SineBetaDLR

/-- The above-tangent bound (75) for the actual circular gap law follows
from the finite convex C¹ transport inequality in the tangent spaces. -/
theorem circularGapBregmanTransport_of_finitePotentialAboveTangent {β : ℝ} (hβ : 0 < β)
    (hTransport : ∀ n : ℕ, 3 ≤ n → FinitePotentialAboveTangent (gapTangentSpace n)) :
    CircularGapBregmanTransport β :=
  circularGapBregmanTransport_of_finitePotential hβ hTransport
    (fun n _ _ => circularCyclicGapLaw_eq_affineGapGibbsLaw_map hβ n)

end SineBetaDLR

end
