/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Lemma36
public import CBetaE.Proposition12
public import CBetaE.CoefficientPositivity

/-! # The complete k=2 range in Proposition 1.3 and Theorem 1.1 -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace CBetaE.Continuous

theorem admissible_two {q : ℕ} (hq : 0 < q) : admissible 2 q = Ioo 0 (4 * (q : ℝ) ^ 2) :=
  lemma_3_6 hq

/-- The full k=2 moment limit throughout the exact admissible interval, with
strictly positive finite coefficient and only the explicit Matsumoto hypothesis. -/
theorem moment_limit_two (q : ℕ) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hcrit : beta < 4 * (q : ℝ) ^ 2)
    (hM : ∀ N : ℕ, 0 < N → ∀ t : Fin 2 → CBetaE.Angle,
      (CBetaE.mixedMoment (N := N) q beta hb t : ℂ) =
        CBetaE.jackMomentIntegrand N 2 q beta hb t) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (2 * q : ℕ) ^ 2 - (2 - 1 : ℕ))) *
        CBetaE.cbetaMoment N 2 q beta hb) atTop (𝓝 (leadingCoefficient 2 q beta hb).toReal) ∧
      0 < leadingCoefficient 2 q beta hb ∧ leadingCoefficient 2 q beta hb < ⊤ := by
  have ha : beta ∈ admissible 2 q := by
    rw [admissible_two hq]
    exact ⟨hb, hcrit⟩
  exact ⟨proposition_1_2 2 q (by omega) hq beta ha hM, leadingCoefficient_pos 2 q hb, ha.choose_spec⟩

end CBetaE.Continuous

end
