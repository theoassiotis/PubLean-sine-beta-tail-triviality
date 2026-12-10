/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Lemma35
public import CBetaE.Proposition12
public import CBetaE.CoefficientPositivity

/-! # The unrestricted k=1 parts of Proposition 1.3 and Theorem 1.1 -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace CBetaE.Continuous

/-- The k=1 admissible range is all positive beta. -/
theorem admissible_one (q : ℕ) : admissible 1 q = Ioi 0 := by
  ext beta
  constructor
  · rintro ⟨hb, _⟩
    exact hb
  · intro hb
    change 0 < beta at hb
    refine ⟨hb, ?_⟩
    rw [leadingCoefficient_one_gammaProduct]
    exact ENNReal.ofReal_lt_top

/-- Theorem 1.1 for k=1 and every beta>0, with its explicit leading constant.
The Matsumoto identity is an explicit hypothesis. -/
theorem moment_limit_one (q : ℕ) (hq : 0 < q) (beta : ℝ) (hb : 0 < beta)
    (hM : ∀ N : ℕ, 0 < N → ∀ t : Fin 1 → CBetaE.Angle,
      (CBetaE.mixedMoment (N := N) q beta hb t : ℂ) =
        CBetaE.jackMomentIntegrand N 1 q beta hb t) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (-(2 / beta * (1 * q : ℕ) ^ 2 - (1 - 1 : ℕ))) *
        CBetaE.cbetaMoment N 1 q beta hb) atTop
      (𝓝 (∏ i : Fin q, Real.Gamma (((i.val : ℝ) + 1) * (2 / beta)) /
        Real.Gamma (((q : ℝ) + i.val + 1) * (2 / beta)))) ∧
      0 < leadingCoefficient 1 q beta hb ∧ leadingCoefficient 1 q beta hb < ⊤ := by
  have ha : beta ∈ admissible 1 q := by rw [admissible_one]; exact hb
  have hd : 0 < 2 / beta := div_pos (by norm_num) hb
  have hP : 0 ≤ ∏ i : Fin q, Real.Gamma (((i.val : ℝ) + 1) * (2 / beta)) /
      Real.Gamma (((q : ℝ) + i.val + 1) * (2 / beta)) := by
    exact Finset.prod_nonneg fun i _ => (div_pos
      (Real.Gamma_pos_of_pos (mul_pos (by positivity) hd))
      (Real.Gamma_pos_of_pos (mul_pos (by positivity) hd))).le
  refine ⟨?_, leadingCoefficient_pos 1 q hb, ha.choose_spec⟩
  have h := proposition_1_2 1 q (by omega) hq beta ha hM
  rw [leadingCoefficient_one_gammaProduct, ENNReal.toReal_ofReal hP] at h
  exact h

end CBetaE.Continuous

end
