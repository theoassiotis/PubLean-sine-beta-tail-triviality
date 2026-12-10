/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Lemma37
public import CBetaE.OneCoefficientConsequences
public import CBetaE.TwoCoefficientConsequences
public import CBetaE.CoefficientComparison

/-! # Proposition 1.3: all stated admissibility ranges -/

@[expose] public section

open Set

namespace CBetaE.Continuous

/-- All three assertions of Proposition 1.3, with the unchanged source integral.
No Matsumoto or other external analytic hypothesis is needed for this result. -/
theorem proposition_1_3 {q : ℕ} (hq : 0 < q) :
    admissible 1 q = Ioi 0 ∧
    admissible 2 q = Ioo 0 (4 * (q : ℝ) ^ 2) ∧
    ∀ k : ℕ, 3 ≤ k → Ioc (0 : ℝ) 2 ⊆ admissible k q ∧
      Ici (2 * (k : ℝ) * (q : ℝ) ^ 2) ∩ admissible k q = ∅ := by
  refine ⟨admissible_one q, admissible_two hq, ?_⟩
  intro k hk
  refine ⟨?_, lemma_3_7 (by omega) hq⟩
  intro beta hb
  exact mem_admissible_of_le_two k q hb.1 hb.2

end CBetaE.Continuous

end
