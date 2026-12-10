/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.VandermondeBounds

/-! # Exact homogeneity and endpoint reflection of the Vandermonde -/

@[expose] public section

open Finset

namespace CBetaE

theorem absoluteVandermonde_sq_smul {n : ℕ} (x : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (absoluteVandermonde (s • x)) ^ 2 = s ^ (n * (n - 1)) * (absoluteVandermonde x) ^ 2 := by
  rw [← prod_abs_differences_erase, ← prod_abs_differences_erase]
  have hgap (i j : Fin n) : |(s • x) i - (s • x) j| = s * |x i - x j| := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hs]
  simp_rw [hgap, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [Nat.mul_comm]

theorem absoluteVandermonde_rpow_smul {n : ℕ} (x : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) (delta : ℝ) :
    (absoluteVandermonde (s • x)) ^ (2 * delta) =
      s ^ ((n * (n - 1) : ℕ) * delta) * (absoluteVandermonde x) ^ (2 * delta) := by
  have htwo (y : Fin n → ℝ) : (absoluteVandermonde y) ^ (2 * delta) = ((absoluteVandermonde y) ^ 2) ^ delta := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul (absoluteVandermonde_nonneg y) 2 delta
  rw [htwo,
    absoluteVandermonde_sq_smul x hs, Real.mul_rpow (pow_nonneg hs _) (sq_nonneg _),
    ← Real.rpow_natCast_mul hs, ← htwo]

theorem absoluteVandermonde_const_sub {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    absoluteVandermonde (fun i => c - x i) = absoluteVandermonde x := by
  unfold absoluteVandermonde
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i < j
  · rw [ite_eq_left h, ite_eq_left h, show c - x i - (c - x j) = -(x i - x j) by ring, abs_neg]
  · rw [ite_eq_right h, ite_eq_right h]

end CBetaE

end
