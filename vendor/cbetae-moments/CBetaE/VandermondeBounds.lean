/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OrbitalBranchingIntegral

/-! # Homogeneous bounds for the Vandermonde at endpoint clusters -/

@[expose] public section

open Finset

namespace CBetaE

theorem absoluteVandermonde_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ absoluteVandermonde x := by
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    split_ifs <;> positivity

/-- Bounding every pair gap by L bounds the squared Vandermonde with its exact
homogeneous degree n(n-1), including zero-length and single-entry rows. -/
theorem absoluteVandermonde_sq_le {n : ℕ} (x : Fin n → ℝ) {L : ℝ}
    (_hL : 0 ≤ L) (hx : ∀ i j, |x i - x j| ≤ L) :
    (absoluteVandermonde x) ^ 2 ≤ L ^ (n * (n - 1)) := by
  rw [← prod_abs_differences_erase]
  calc
    _ ≤ ∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, L := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.prod_nonneg fun _ _ => abs_nonneg _
      · intro i _
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hx i j)
    _ = L ^ (n * (n - 1)) := by
      simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [Nat.mul_comm]

/-- The repulsion exponent contributes n(n-1)delta to the radial degree. -/
theorem absoluteVandermonde_rpow_le {n : ℕ} (x : Fin n → ℝ) {L delta : ℝ}
    (hL : 0 ≤ L) (hx : ∀ i j, |x i - x j| ≤ L) (hd : 0 ≤ delta) :
    (absoluteVandermonde x) ^ (2 * delta) ≤ L ^ ((n * (n - 1) : ℕ) * delta) := by
  have htwo : (absoluteVandermonde x) ^ (2 * delta) = ((absoluteVandermonde x) ^ 2) ^ delta := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (absoluteVandermonde_nonneg x) 2 delta
  rw [htwo, Real.rpow_natCast_mul hL (n * (n - 1)) delta]
  exact Real.rpow_le_rpow (sq_nonneg _) (absoluteVandermonde_sq_le x hL hx) hd

theorem pair_gap_le_sum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (i j : Fin n) :
    |x i - x j| ≤ ∑ k, x k := by
  have hi : x i ≤ ∑ k, x k := Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ i)
  have hj : x j ≤ ∑ k, x k := Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ j)
  exact abs_sub_le_iff.mpr ⟨by linarith [hx j], by linarith [hx i]⟩

theorem absoluteVandermonde_rpow_le_sum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    {delta : ℝ} (hd : 0 ≤ delta) :
    (absoluteVandermonde x) ^ (2 * delta) ≤ (∑ i, x i) ^ ((n * (n - 1) : ℕ) * delta) :=
  absoluteVandermonde_rpow_le x (Finset.sum_nonneg fun i _ => hx i) (pair_gap_le_sum x hx) hd

/-- All pair differences in a unit cube have absolute value at most one. -/
theorem absoluteVandermonde_rpow_le_one {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {delta : ℝ} (hd : 0 ≤ delta) :
    (absoluteVandermonde x) ^ (2 * delta) ≤ 1 := by
  have hgap (i j : Fin n) : |x i - x j| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [(hx i).2, (hx j).1], by linarith [(hx j).2, (hx i).1]⟩
  simpa only [Real.one_rpow] using absoluteVandermonde_rpow_le x zero_le_one hgap hd

end CBetaE

end
