/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SecondDifferentialSpectralCoefficient

/-! # Euler homogeneity and the second-order pair decomposition -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_double_eq_diagonal_add_pairs {R : Type*} [CommRing R] (n : ℕ)
    (f : Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) = (∑ i : Fin n, f i i) +
      (∑ ij ∈ circularPairs n, f ij.1 ij.2) + ∑ ij ∈ circularPairs n, f ij.2 ij.1 := by
  have hd : (∑ i : Fin n, f i i) = ∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0 := by simp
  rw [hd, sum_circularPairs, sum_circularPairs]
  have hs : (∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by rw [sum_comm]
  rw [hs, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]

theorem square_sum_eq_diagonal_add_pairs {R : Type*} [CommRing R] (n : ℕ) (f : Fin n → R) :
    (∑ i, f i) ^ 2 = (∑ i, f i ^ 2) + 2 * ∑ ij ∈ circularPairs n, f ij.1 * f ij.2 := by
  have hexpand : (∑ i, f i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f i * f j := by
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
  rw [hexpand, sum_double_eq_diagonal_add_pairs]
  have hs : (∑ ij ∈ circularPairs n, f ij.2 * f ij.1) = ∑ ij ∈ circularPairs n, f ij.1 * f ij.2 := by
    apply sum_congr rfl
    intro ij _
    ring
  rw [hs]
  simp only [pow_two]
  ring

theorem jackEuler_comm {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    jackEuler i (jackEuler j p) = jackEuler j (jackEuler i p) := by
  by_cases he : i = j
  · rw [he]
  · unfold jackEuler
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_of_ne (Ne.symm he), MvPolynomial.pderiv_X_of_ne he, zero_mul, zero_mul, zero_add, zero_add,
      MvPolynomial.pderiv_comm i j p]
    ring

theorem jackEuler_total_squared {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (∑ i, jackEuler i (∑ j, jackEuler j p)) =
      (∑ i, jackEuler i (jackEuler i p)) + 2 * ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 p) := by
  simp_rw [jackEuler_finsetSum]
  rw [sum_double_eq_diagonal_add_pairs]
  have hs : (∑ ij ∈ circularPairs n, jackEuler ij.2 (jackEuler ij.1 p)) =
      ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 p) :=
    sum_congr rfl (fun ij _ => jackEuler_comm _ _ p)
  rw [hs]
  ring

theorem sum_jackEuler_source {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    (∑ i, jackEuler i (jackPolynomial delta hd top)) =
      MvPolynomial.C (rowSum top.val : ℝ) * jackPolynomial delta hd top := by
  have he := (isHomogeneous_jackPolynomial delta hd top).sum_X_mul_pderiv
  simpa only [jackEuler, nsmul_eq_mul, map_natCast] using he

theorem sum_jackEuler_source_squared {n : ℕ} {delta : ℝ} (hd : 0 < delta) (top : Signature n) :
    (∑ i, jackEuler i (∑ j, jackEuler j (jackPolynomial delta hd top))) =
      MvPolynomial.C ((rowSum top.val : ℝ) ^ 2) * jackPolynomial delta hd top := by
  rw [sum_jackEuler_source hd top]
  simp_rw [jackEuler_C_mul]
  rw [← mul_sum, sum_jackEuler_source hd top, pow_two, map_mul]
  ring

theorem isSymmetric_sum_jackEuler_squared {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) : (∑ i, jackEuler i (jackEuler i p)).IsSymmetric := by
  intro e
  rw [map_sum]
  simp_rw [← jackEuler_rename, hp e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

end CBetaE

end
