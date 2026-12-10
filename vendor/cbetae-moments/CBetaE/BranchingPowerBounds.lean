/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform regularised power bounds for branching factors -/

@[expose] public section

namespace CBetaE

noncomputable def regularisedGap (delta : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (delta - 1)

theorem regularisedGap_pos (delta : ℝ) (n : ℕ) : 0 < regularisedGap delta n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem gammaGap_two_sided {delta : ℝ} (hd : 0 < delta) (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      c * regularisedGap delta n ≤ gammaGap delta s n ∧
      gammaGap delta s n ≤ C * regularisedGap delta n := by
  obtain ⟨c, hc, C, hC, h⟩ := gamma_ratio_two_sided
    (by positivity : 0 < delta * (s : ℝ) + delta)
    (by positivity : 0 < delta * (s : ℝ) + 1)
  refine ⟨c, hc, C, hC, fun n => ?_⟩
  have he : delta * (s : ℝ) + delta - (delta * s + 1) = delta - 1 := by ring
  have h' := h n
  rw [he, show delta * (s : ℝ) + delta + n = (n : ℝ) + delta * s + delta by ring,
    show delta * (s : ℝ) + 1 + n = (n : ℝ) + delta * s + 1 by ring] at h'
  exact h'

noncomputable def regularisedBranchFactor (delta : ℝ) (a b c d : ℕ) : ℝ :=
  (regularisedGap delta (b - d) / regularisedGap delta (b - c)) *
    (regularisedGap delta (a - c) / regularisedGap delta (a - d))

theorem regularisedBranchFactor_pos (delta : ℝ) (a b c d : ℕ) :
    0 < regularisedBranchFactor delta a b c d :=
  mul_pos (div_pos (regularisedGap_pos _ _) (regularisedGap_pos _ _))
    (div_pos (regularisedGap_pos _ _) (regularisedGap_pos _ _))

/-- Constants are selected before every quadruple of entries, and cover gap zero. -/
theorem branchFactor_regularised_bounds {delta : ℝ} (hd : 0 < delta) (s : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧ ∀ a b c d : ℕ,
      c ≤ a → c ≤ b → d ≤ c →
      L * regularisedBranchFactor delta a b c d ≤ branchFactor delta a b c d s ∧
      branchFactor delta a b c d s ≤ U * regularisedBranchFactor delta a b c d := by
  obtain ⟨c₀, hc₀, C₀, hC₀, h⟩ := gammaGap_two_sided hd s
  have hlow (u v : ℕ) :
      (c₀ / C₀) * (regularisedGap delta u / regularisedGap delta v) ≤
        gammaGap delta s u / gammaGap delta s v := by
    calc
      _ = (c₀ * regularisedGap delta u) / (C₀ * regularisedGap delta v) := by ring
      _ ≤ _ := div_le_div₀ (gammaGap_pos hd s u).le (h u).1
        (gammaGap_pos hd s v) (h v).2
  have hupp (u v : ℕ) :
      gammaGap delta s u / gammaGap delta s v ≤
        (C₀ / c₀) * (regularisedGap delta u / regularisedGap delta v) := by
    have hpu := regularisedGap_pos delta u
    have hpv := regularisedGap_pos delta v
    calc
      _ ≤ (C₀ * regularisedGap delta u) / (c₀ * regularisedGap delta v) :=
        div_le_div₀ (by positivity) (h u).2 (by positivity) (h v).1
      _ = _ := by ring
  refine ⟨(c₀ / C₀) ^ 2, by positivity, (C₀ / c₀) ^ 2, by positivity, ?_⟩
  intro a b c d ha hb hc
  rw [branchFactor_eq_gammaGap hd ha hb hc]
  have hp1 := regularisedGap_pos delta (b - d)
  have hp2 := regularisedGap_pos delta (b - c)
  have hp3 := regularisedGap_pos delta (a - c)
  have hp4 := regularisedGap_pos delta (a - d)
  constructor
  · calc
      _ = ((c₀ / C₀) * (regularisedGap delta (b - d) / regularisedGap delta (b - c))) *
          ((c₀ / C₀) * (regularisedGap delta (a - c) / regularisedGap delta (a - d))) := by
        unfold regularisedBranchFactor
        ring
      _ ≤ _ := mul_le_mul (hlow _ _) (hlow _ _) (by positivity)
        (div_pos (gammaGap_pos hd s _) (gammaGap_pos hd s _)).le
  · calc
      _ ≤ ((C₀ / c₀) * (regularisedGap delta (b - d) / regularisedGap delta (b - c))) *
          ((C₀ / c₀) * (regularisedGap delta (a - c) / regularisedGap delta (a - d))) :=
        mul_le_mul (hupp _ _) (hupp _ _)
          (div_pos (gammaGap_pos hd s _) (gammaGap_pos hd s _)).le (by positivity)
      _ = _ := by unfold regularisedBranchFactor; ring

end CBetaE

end
