module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- Real log G(1 + u) on u > -1, via the Barnes Weierstrass product. -/
noncomputable def logBarnesGOneAdd (u : ℝ) : ℝ :=
  u / 2 * Real.log (2 * Real.pi) -
    ((1 + Real.eulerMascheroniConstant) * u ^ (2 : ℕ) + u) / 2 +
      (∑' n : ℕ, (((n : ℝ) + 1) * Real.log (1 + u / ((n : ℝ) + 1)) -
        u + u ^ (2 : ℕ) / (2 * ((n : ℝ) + 1))))

/-- The function in §1.3. Its uses here have β > 0 and z > -β/2. -/
noncomputable def specialY (β z : ℝ) : ℝ :=
  β / 2 * logBarnesGOneAdd (2 * z / β) -
      (z - 1 / 2) * Real.log (Real.Gamma (1 + 2 * z / β)) +
    (∫ x in Ioi (0 : ℝ),
      (1 / (2 * x) - 1 / x ^ (2 : ℕ) + 1 / (x * (Real.exp x - 1))) *
        ((Real.exp (-x * z) - 1) / (Real.exp (x * β / 2) - 1))) +
    z ^ (2 : ℕ) / β + z / 2

noncomputable def onePointConstant (β r : ℝ) : ℝ :=
  Real.exp (specialY β (1 + 2 * r - β / 2) -
    2 * specialY β (1 + r - β / 2) + specialY β (1 - β / 2))

/-- Equation (10). -/
noncomputable def momentConstant (β k s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (1 - k) * onePointConstant β (k * s)

/-- Equation (12) as printed in arXiv:2602.08739v1. -/
noncomputable def correlationConstant (β : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) * (β / 2 - 1)) /
      (Real.pi ^ m * β ^ (β * (m : ℝ) / 2)) *
    Real.exp (specialY β (1 + β * ((m : ℝ) - 1 / 2)) -
      2 * specialY β (1 + β / 2 * ((m : ℝ) - 1)) + specialY β (1 - β / 2))

                                                                   
                                                                         
noncomputable def correlationConstantDysonProposal (β : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + β / 2) ^ m * correlationConstant β m

end SineBetaMom

end
