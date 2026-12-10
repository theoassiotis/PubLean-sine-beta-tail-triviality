module

public import SineBetaDLR.HuaPickrellNativeLimit
public import SineBetaDLR.MainTheoremExteriorCount

@[expose] public section

namespace SineBetaDLR

/-- The exact Theorem 1.1 with the circular weak limit already constructed. -/
theorem theorem_1_1_of_four_literature_inputs
    (hCircular : ∀ β : ℝ, 0 < β → AngularCircularVarianceBound β)
    (hTransport : ∀ n : ℕ, 3 ≤ n → FinitePotentialAboveTangent (gapTangentSpace n))
    (hEnergy : ∀ (β : ℝ) (S : PointProcess), 0 < β →
      IsSineBeta β S → processEnergy (3 / 2) S < ⊤)
    (hDLR : ∀ (β : ℝ) (S : PointProcess), 0 < β → IsSineBeta β S → CanonicalDLR β S) :
    theorem_1_1 :=
  theorem_1_1_of_five_literature_inputs hCircular hTransport exists_isSineBeta hEnergy hDLR

end SineBetaDLR

end
