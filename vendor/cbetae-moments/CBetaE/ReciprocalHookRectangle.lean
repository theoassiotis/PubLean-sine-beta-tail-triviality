/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriStripInsertion
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Reciprocal-parameter branching factors as rectangular hook products -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem prod_Ico_crossRatio (f g : ℕ → ℝ) {b a : ℕ} (hba : b ≤ a)
    (hf : ∀ q, b ≤ q → f q ≠ 0) (hg : ∀ q, b ≤ q → g q ≠ 0) :
    (∏ q ∈ Ico b a, (f q * g (q + 1)) / (f (q + 1) * g q)) =
      (f b * g a) / (f a * g b) := by
  induction a, hba using Nat.le_induction with
  | base => simp [hf b le_rfl, hg b le_rfl]
  | succ a hba ih =>
    rw [prod_Ico_succ_top hba, ih]
    field_simp [hf a hba, hg a hba, hf (a + 1) (by omega), hg (a + 1) (by omega), hg b le_rfl]

theorem hookGapFactor_reciprocal {theta : ℝ} (ht : 0 < theta) (s p q : ℕ) (hpq : p < q) :
    hookGapFactor theta⁻¹ ((s + 1 : ℕ) + theta⁻¹ * ((q : ℝ) - p)) =
      (((q : ℝ) - p - 1 + theta * (s + 1)) * ((q : ℝ) - p + 1 + theta * s)) /
        (((q : ℝ) - p + theta * (s + 1)) * ((q : ℝ) - p + theta * s)) := by
  have hpqR : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hs : 0 ≤ theta * s := mul_nonneg ht.le (Nat.cast_nonneg s)
  have h1 : 0 < (q : ℝ) - p + theta * (s + 1) := by nlinarith
  have h2 : 0 < (q : ℝ) - p + theta * s := by linarith
  have h3 : 0 < (s + 1 : ℕ) + theta⁻¹ * ((q : ℝ) - p) :=
    add_pos (by positivity) (mul_pos (inv_pos.mpr ht) (by linarith))
  have h4 : 0 < (s + 1 : ℕ) + theta⁻¹ * ((q : ℝ) - p) - 1 := by
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hi : 0 < theta⁻¹ * ((q : ℝ) - p) := mul_pos (inv_pos.mpr ht) (by linarith)
    push_cast
    linarith
  unfold hookGapFactor
  push_cast
  push_cast at h3 h4
  field_simp [ht.ne', h1.ne', h2.ne', h3.ne', h4.ne']
  ring

theorem prod_hookGapFactor_row {theta : ℝ} (ht : 0 < theta) (s p b a : ℕ)
    (hpb : p < b) (hba : b ≤ a) :
    (∏ q ∈ Ico b a, hookGapFactor theta⁻¹ ((s + 1 : ℕ) + theta⁻¹ * ((q : ℝ) - p))) =
      (((b : ℝ) - p - 1 + theta * (s + 1)) * ((a : ℝ) - p + theta * s)) /
        (((a : ℝ) - p - 1 + theta * (s + 1)) * ((b : ℝ) - p + theta * s)) := by
  let f : ℕ → ℝ := fun q => (q : ℝ) - p - 1 + theta * (s + 1)
  let g : ℕ → ℝ := fun q => (q : ℝ) - p + theta * s
  have hp (q : ℕ) (hq : b ≤ q) : (p : ℝ) + 1 ≤ q := by exact_mod_cast (show p + 1 ≤ q by omega)
  have hf (q : ℕ) (hq : b ≤ q) : f q ≠ 0 := by
    have := hp q hq
    have hs : 0 < theta * (s + 1) := mul_pos ht (by positivity)
    dsimp only [f]
    linarith
  have hg (q : ℕ) (hq : b ≤ q) : g q ≠ 0 := by
    have := hp q hq
    have hs : 0 ≤ theta * s := mul_nonneg ht.le (Nat.cast_nonneg s)
    dsimp only [g]
    linarith
  calc
    _ = ∏ q ∈ Ico b a, (f q * g (q + 1)) / (f (q + 1) * g q) := by
      apply prod_congr rfl
      intro q hq
      rw [hookGapFactor_reciprocal ht s p q (by have := (mem_Ico.mp hq).1; omega)]
      simp only [f, g, Nat.cast_add, Nat.cast_one]
      congr 2 <;> ring
    _ = _ := prod_Ico_crossRatio f g hba hf hg

/-- A pair of constant-part blocks telescopes to one source Pochhammer
branching factor at the reciprocal parameter. Empty blocks are included. -/
theorem branchFactor_eq_hookRectangle {delta : ℝ} (hd : 0 < delta)
    (a b c d s : ℕ) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    branchFactor delta⁻¹ a b c d s =
      ∏ p ∈ Ico d c, ∏ q ∈ Ico b a,
        hookGapFactor delta ((s + 1 : ℕ) + delta * ((q : ℝ) - p)) := by
  have ht : 0 < delta⁻¹ := inv_pos.mpr hd
  have hrow (p : ℕ) (hp : p ∈ Ico d c) :
      (∏ q ∈ Ico b a, hookGapFactor delta ((s + 1 : ℕ) + delta * ((q : ℝ) - p))) =
        (((b : ℝ) - p - 1 + delta⁻¹ * (s + 1)) * ((a : ℝ) - p + delta⁻¹ * s)) /
          (((a : ℝ) - p - 1 + delta⁻¹ * (s + 1)) * ((b : ℝ) - p + delta⁻¹ * s)) := by
    simpa only [inv_inv] using prod_hookGapFactor_row ht s p b a (by have := (mem_Ico.mp hp).2; omega) hba
  simp_rw [prod_congr rfl hrow]
  simp only [branchFactor, rising_eq_prod, ← prod_mul_distrib, ← prod_div_distrib]
  apply prod_bij (fun t _ => c - 1 - t)
  · intro t ht
    have := mem_range.mp ht
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro t ht u hu he
    have := mem_range.mp ht
    have := mem_range.mp hu
    omega
  · intro p hp
    have := mem_Ico.mp hp
    refine ⟨c - 1 - p, mem_range.mpr (by omega), by omega⟩
  · intro t ht
    have ht' := mem_range.mp ht
    rw [Nat.cast_sub (by omega : t ≤ c - 1), Nat.cast_sub (by omega : 1 ≤ c)]
    push_cast
    congr 1 <;> ring

end CBetaE

end
