/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingWeights
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Gamma identities and integer-gap ratio limits

Euler's limit formula supplies the Gamma-ratio limit required by the branching
weights without assuming an asymptotic estimate as an additional input.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CBetaE

theorem rising_succ (x : ℝ) (n : ℕ) :
    rising x (n + 1) = rising x n * (x + n) := by
  rw [rising_eq_prod, Finset.prod_range_succ, ← rising_eq_prod]

theorem gamma_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = rising x n * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity : x + (n : ℝ) ≠ 0), ih, rising_succ]
    ring

theorem rising_eq_gamma_ratio {x : ℝ} (hx : 0 < x) (n : ℕ) :
    rising x n = Real.Gamma (x + n) / Real.Gamma x := by
  rw [gamma_add_nat hx, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hx).ne']

/-- Euler's normalised Gamma sequence, expressed directly in Gamma functions. -/
noncomputable def gammaEuler (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ a * (n.factorial : ℝ) / Real.Gamma (a + n + 1)

theorem gammaSeq_eq_gammaEuler {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.GammaSeq a n = Real.Gamma a * gammaEuler a n := by
  have hg : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hp : rising a (n + 1) ≠ 0 := (rising_pos ha _).ne'
  have he : Real.Gamma (a + n + 1) = rising a (n + 1) * Real.Gamma a := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using gamma_add_nat ha (n + 1)
  unfold Real.GammaSeq gammaEuler
  rw [← rising_eq_prod, he]
  field_simp

theorem tendsto_gammaEuler {a : ℝ} (ha : 0 < a) :
    Tendsto (gammaEuler a) atTop (𝓝 1) := by
  have hg : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h := (Real.GammaSeq_tendsto_Gamma a).div_const (Real.Gamma a)
  simp only [div_self hg] at h
  apply h.congr
  intro n
  rw [gammaSeq_eq_gammaEuler ha, mul_div_cancel_left₀ _ hg]

/-- The ratio estimate with positive shifts; `n` is the discrete gap. -/
theorem tendsto_gamma_ratio_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      (Real.Gamma (a + n + 1) / Real.Gamma (b + n + 1)) /
        (n : ℝ) ^ (a - b)) atTop (𝓝 1) := by
  have h := (tendsto_gammaEuler hb).div (tendsto_gammaEuler ha) one_ne_zero
  simp only [div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpa := (Real.rpow_pos_of_pos hn' a).ne'
  have hpb := (Real.rpow_pos_of_pos hn' b).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hga := (Real.Gamma_pos_of_pos (by positivity : 0 < a + (n : ℝ) + 1)).ne'
  have hgb := (Real.Gamma_pos_of_pos (by positivity : 0 < b + (n : ℝ) + 1)).ne'
  change gammaEuler b n / gammaEuler a n = _
  unfold gammaEuler
  rw [Real.rpow_sub hn']
  field_simp

/-- The discrete-gap Gamma-ratio limit for arbitrary positive shifts. -/
theorem tendsto_gamma_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      (Real.Gamma (a + n) / Real.Gamma (b + n)) /
        (n : ℝ) ^ (a - b)) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => (b + n) / (a + n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_mul, div_one] using
      (tendsto_add_mul_div_add_mul_atTop_nhds b a (1 : ℝ) one_ne_zero)
  have h := (tendsto_gamma_ratio_succ ha hb).mul hr
  simp only [one_mul] at h
  apply h.congr
  intro n
  have hna : a + (n : ℝ) ≠ 0 := by positivity
  have hnb : b + (n : ℝ) ≠ 0 := by positivity
  have hga := (Real.Gamma_pos_of_pos (by positivity : 0 < a + (n : ℝ))).ne'
  have hgb := (Real.Gamma_pos_of_pos (by positivity : 0 < b + (n : ℝ))).ne'
  rw [Real.Gamma_add_one hna, Real.Gamma_add_one hnb]
  field_simp

/-- A regularised normalisation which is positive even at gap zero. -/
theorem tendsto_gamma_ratio_regularised {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ =>
      (Real.Gamma (a + n) / Real.Gamma (b + n)) /
        ((n : ℝ) + 1) ^ (a - b)) atTop (𝓝 1) := by
  have hr := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const
    (p := a - b) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hr
  have h := (tendsto_gamma_ratio ha hb).mul hr
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.div_rpow hn'.le (by positivity)]
  have hp := (Real.rpow_pos_of_pos hn' (a - b)).ne'
  field_simp

/-- A single constant bounds every discrete gap, including collisions. -/
theorem gamma_ratio_upper_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Real.Gamma (a + n) / Real.Gamma (b + n) ≤ C * ((n : ℝ) + 1) ^ (a - b) := by
  have h := Metric.isBounded_range_of_tendsto _ (tendsto_gamma_ratio_regularised ha hb)
  obtain ⟨C, hC⟩ := (isBounded_iff_bddBelow_bddAbove.mp h).2
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
  have hn := le_trans (hC (Set.mem_range_self n)) (le_max_left C 1)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) (a - b))).mp hn

/-- Two-sided power comparison, uniform over all nonnegative integer gaps. -/
theorem gamma_ratio_two_sided {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      c * ((n : ℝ) + 1) ^ (a - b) ≤ Real.Gamma (a + n) / Real.Gamma (b + n) ∧
      Real.Gamma (a + n) / Real.Gamma (b + n) ≤ C * ((n : ℝ) + 1) ^ (a - b) := by
  obtain ⟨C, hC, hupper⟩ := gamma_ratio_upper_bound ha hb
  obtain ⟨B, hB, hlower⟩ := gamma_ratio_upper_bound hb ha
  refine ⟨1 / B, by positivity, C, hC, fun n => ⟨?_, hupper n⟩⟩
  have hga := Real.Gamma_pos_of_pos (by positivity : 0 < a + (n : ℝ))
  have hgb := Real.Gamma_pos_of_pos (by positivity : 0 < b + (n : ℝ))
  have hp := Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ) + 1) (a - b)
  have h := hlower n
  rw [show b - a = -(a - b) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv] at h
  have hh := (div_le_div_iff₀ hga hp).mp h
  calc
    (1 / B) * ((n : ℝ) + 1) ^ (a - b) =
        (Real.Gamma (b + n) * ((n : ℝ) + 1) ^ (a - b)) /
          (B * Real.Gamma (b + n)) := by field_simp
    _ ≤ (B * Real.Gamma (a + n)) / (B * Real.Gamma (b + n)) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = Real.Gamma (a + n) / Real.Gamma (b + n) := by field_simp

end CBetaE

end
