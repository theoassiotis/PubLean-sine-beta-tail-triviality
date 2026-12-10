module

public import SineBetaDLR.MainTheoremHuaPickrell
public import SineBetaDLR.AboveTangentTriangular

@[expose] public section

namespace SineBetaDLR

/-- The exact Theorem 1.1 from circular count variance and the two
existence inputs for the constructed circular limit. -/
theorem theorem_1_1_of_three_literature_inputs
    (hCircular : ∀ β : ℝ, 0 < β → AngularCircularVarianceBound β)
    (hEnergy : ∀ (β : ℝ) (S : PointProcess), 0 < β →
      IsSineBeta β S → processEnergy (3 / 2) S < ⊤)
    (hDLR : ∀ (β : ℝ) (S : PointProcess), 0 < β → IsSineBeta β S → CanonicalDLR β S) :
    theorem_1_1 :=
  theorem_1_1_of_four_literature_inputs hCircular
    (fun n _ => finitePotentialAboveTangent_of_triangular (gapTangentSpace n)) hEnergy hDLR

end SineBetaDLR

end
