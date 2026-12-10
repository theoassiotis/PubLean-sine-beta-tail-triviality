/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OneCoefficientConsequences
public import CBetaE.TwoCoefficientConsequences
public import CBetaE.SmallBetaLimit

/-! # Theorem 1.1 in its complete stated parameter ranges -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CBetaE.Continuous

                                                                  
                                                                         
                                                        
theorem theorem_1_1 (k q : ℕ) (hk : 0 < k) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (h₂ : k = 2 → beta < 4 * (q : ℝ) ^ 2) (h₃ : 3 ≤ k → beta ≤ 2)
    (hM : ∀ N : ℕ, 0 < N → ∀ t : Fin k → CBetaE.Angle,
      (CBetaE.mixedMoment (N := N) q beta hb t : ℂ) =
        CBetaE.jackMomentIntegrand N k q beta hb t) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (k * q : ℕ) ^ 2 - (k - 1 : ℕ))) *
        CBetaE.cbetaMoment N k q beta hb) atTop (𝓝 (leadingCoefficient k q beta hb).toReal) ∧
      0 < leadingCoefficient k q beta hb ∧ leadingCoefficient k q beta hb < ⊤ := by
  have ha : beta ∈ admissible k q := by
    by_cases hk1 : k = 1
    · subst k
      rw [admissible_one]
      exact hb
    · by_cases hk2 : k = 2
      · subst k
        rw [admissible_two hq]
        exact ⟨hb, h₂ rfl⟩
      · exact mem_admissible_of_le_two k q hb (h₃ (by omega))
  exact ⟨proposition_1_2 k q hk hq beta ha hM, leadingCoefficient_pos k q hb, ha.choose_spec⟩

end CBetaE.Continuous

end
