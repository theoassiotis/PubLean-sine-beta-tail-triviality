/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CoefficientComparison
public import CBetaE.CoefficientPositivity
public import CBetaE.Proposition12

/-! # The main asymptotic throughout the interval 0 < beta <= 2 -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE.Continuous

/-- The full conclusion of Theorem 1.1 for beta <= 2, including coefficient
positivity and finiteness, retaining only the explicit Matsumoto hypothesis. -/
theorem moment_limit_of_le_two (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ)
    (hb : 0 < beta) (hb2 : beta ≤ 2)
    (hM : ∀ N : ℕ, 0 < N → ∀ t : Fin k → CBetaE.Angle,
      (CBetaE.mixedMoment (N := N) q beta hb t : ℂ) =
        CBetaE.jackMomentIntegrand N k q beta hb t) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        CBetaE.cbetaMoment N k q beta hb)
      atTop (𝓝 (leadingCoefficient k q beta hb).toReal) ∧
    0 < leadingCoefficient k q beta hb ∧ leadingCoefficient k q beta hb < ⊤ := by
  have ha := mem_admissible_of_le_two k q hb hb2
  exact ⟨proposition_1_2 k q hk hq beta ha hM, leadingCoefficient_pos k q hb, ha.choose_spec⟩

end CBetaE.Continuous

end
