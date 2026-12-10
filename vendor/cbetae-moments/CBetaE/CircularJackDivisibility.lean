/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularJackOperator
public import CBetaE.JackSymmetry

/-! # Removing the circular operator's apparent collision singularities

For a symmetric polynomial, E_i p-E_j p is divisible by X_i-X_j. The exact
quotient therefore defines the ordinary circular operator as a polynomial,
and agrees with the independently defined cleared expression.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem X_sub_X_dvd_sub_swap {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.X i - MvPolynomial.X j) ∣ p - MvPolynomial.rename (Equiv.swap i j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.rename_C, sub_self, dvd_zero]
  | add p q hp hq =>
    rw [map_add]
    have he : p + q - (MvPolynomial.rename (Equiv.swap i j) p + MvPolynomial.rename (Equiv.swap i j) q) =
        (p - MvPolynomial.rename (Equiv.swap i j) p) + (q - MvPolynomial.rename (Equiv.swap i j) q) := by ring
    rw [he]
    exact dvd_add hp hq
  | mul_X p k hp =>
    have hx : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ∣
        MvPolynomial.X k - MvPolynomial.X (Equiv.swap i j k) := by
      by_cases hki : k = i
      · subst k
        simp only [Equiv.swap_apply_left, dvd_refl]
      · by_cases hkj : k = j
        · subst k
          rw [Equiv.swap_apply_right]
          exact ⟨-1, by ring⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]
          exact dvd_zero _
    rw [map_mul, MvPolynomial.rename_X]
    have he : p * MvPolynomial.X k - MvPolynomial.rename (Equiv.swap i j) p * MvPolynomial.X (Equiv.swap i j k) =
        (p - MvPolynomial.rename (Equiv.swap i j) p) * MvPolynomial.X k +
          MvPolynomial.rename (Equiv.swap i j) p * (MvPolynomial.X k - MvPolynomial.X (Equiv.swap i j k)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

theorem jackEuler_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    jackEuler (e i) (MvPolynomial.rename e p) = MvPolynomial.rename e (jackEuler i p) := by
  unfold jackEuler
  rw [MvPolynomial.pderiv_rename e.injective, map_mul, MvPolynomial.rename_X]

/-- Symmetry, already proved for the actual source Jack polynomials, removes
each individual collision denominator algebraically. -/
theorem X_sub_X_dvd_jackEuler_sub {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsSymmetric) : (MvPolynomial.X i - MvPolynomial.X j) ∣ jackEuler i p - jackEuler j p := by
  let e := Equiv.swap i j
  have he (k : Fin n) : MvPolynomial.rename e (jackEuler k p) = jackEuler (e k) p := by
    rw [← jackEuler_rename, hp e]
  have ha : MvPolynomial.rename e (jackEuler i p - jackEuler j p) = -(jackEuler i p - jackEuler j p) := by
    rw [map_sub, he, he]
    simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  obtain ⟨q, hq⟩ := X_sub_X_dvd_sub_swap i j (jackEuler i p - jackEuler j p)
  change (jackEuler i p - jackEuler j p) - MvPolynomial.rename e (jackEuler i p - jackEuler j p) = _ at hq
  rw [ha, sub_neg_eq_add] at hq
  refine ⟨MvPolynomial.C (1 / 2 : ℝ) * q, ?_⟩
  have hc : (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) : MvPolynomial (Fin n) ℝ) = 1 := by
    rw [← map_add]
    norm_num
  calc
    _ = (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ)) * (jackEuler i p - jackEuler j p) := by
      rw [hc, one_mul]
    _ = MvPolynomial.C (1 / 2 : ℝ) * ((jackEuler i p - jackEuler j p) + (jackEuler i p - jackEuler j p)) := by ring
    _ = _ := by rw [hq]; ring

noncomputable def circularJackPairQuotient {n : ℕ}
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) (ij : {ij // ij ∈ circularPairs n}) :
    MvPolynomial (Fin n) ℝ :=
  Classical.choose (X_sub_X_dvd_jackEuler_sub ij.val.1 ij.val.2 p.val p.property)

theorem circularJackPairQuotient_spec {n : ℕ} (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) :
    jackEuler ij.val.1 p.val - jackEuler ij.val.2 p.val =
      (MvPolynomial.X ij.val.1 - MvPolynomial.X ij.val.2) * circularJackPairQuotient p ij :=
  Classical.choose_spec (X_sub_X_dvd_jackEuler_sub ij.val.1 ij.val.2 p.val p.property)

theorem circularJackPairQuotient_unique {n : ℕ} (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ)
    (ij : {ij // ij ∈ circularPairs n}) (q : MvPolynomial (Fin n) ℝ)
    (hq : jackEuler ij.val.1 p.val - jackEuler ij.val.2 p.val =
      (MvPolynomial.X ij.val.1 - MvPolynomial.X ij.val.2) * q) : q = circularJackPairQuotient p ij := by
  apply mul_left_cancel₀ (show (MvPolynomial.X ij.val.1 - MvPolynomial.X ij.val.2 : MvPolynomial (Fin n) ℝ) ≠ 0 from
    sub_ne_zero.mpr (fun h => (ne_of_lt (mem_filter.mp ij.property).2) (MvPolynomial.X_injective h)))
  exact hq.symm.trans (circularJackPairQuotient_spec p ij)

/-- The circular Laplace-Beltrami operator as an exact polynomial on its
symmetric domain. No default value at collisions is assigned. -/
noncomputable def circularJackOperator {n : ℕ} (delta : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  (∑ i, jackEuler i (jackEuler i p.val)) + MvPolynomial.C delta *
    ∑ ij : {ij // ij ∈ circularPairs n},
      (MvPolynomial.X ij.val.1 + MvPolynomial.X ij.val.2) * circularJackPairQuotient p ij

theorem clearedCircularJackOperator_eq_mul {n : ℕ} (delta : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    clearedCircularJackOperator delta p.val = circularVandermonde n * circularJackOperator delta p := by
  have hpair (ij : {ij // ij ∈ circularPairs n}) :
      (∏ kl ∈ (circularPairs n).erase ij.val, (MvPolynomial.X kl.1 - MvPolynomial.X kl.2)) *
        (MvPolynomial.X ij.val.1 + MvPolynomial.X ij.val.2) * (jackEuler ij.val.1 p.val - jackEuler ij.val.2 p.val) =
      circularVandermonde n * ((MvPolynomial.X ij.val.1 + MvPolynomial.X ij.val.2) * circularJackPairQuotient p ij) := by
    rw [circularJackPairQuotient_spec]
    unfold circularVandermonde
    rw [← prod_erase_mul (circularPairs n) (fun kl => MvPolynomial.X kl.1 - MvPolynomial.X kl.2) ij.property]
    ring
  unfold clearedCircularJackOperator circularJackOperator
  rw [mul_add]
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [← Finset.sum_coe_sort (circularPairs n)]
  rw [mul_sum]
  apply sum_congr rfl
  intro ij _
  exact hpair ij

/-- The already proved source symmetry supplies the actual operator domain. -/
noncomputable def symmetricJackPolynomial {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℝ :=
  ⟨jackPolynomial delta hd top, isSymmetric_jackPolynomial hd top⟩

theorem circularJackOperator_eigen_iff_cleared {n : ℕ} (delta epsilon : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    circularJackOperator delta p = MvPolynomial.C epsilon * p.val ↔
      clearedCircularJackOperator delta p.val = circularVandermonde n * MvPolynomial.C epsilon * p.val := by
  rw [clearedCircularJackOperator_eq_mul, mul_assoc]
  exact ⟨congrArg (fun q => circularVandermonde n * q),
    fun h => mul_left_cancel₀ (circularVandermonde_ne_zero n) h⟩

theorem circularJackOperator_rectangle {n : ℕ} {delta : ℝ} (hd : 0 < delta) (L : ℕ) :
    circularJackOperator delta (symmetricJackPolynomial delta hd (constantSignature n L)) =
      MvPolynomial.C (jackCircularEigenvalue delta (constantSignature n L)) *
        jackPolynomial delta hd (constantSignature n L) := by
  rw [jackCircularEigenvalue_rectangle]
  apply (circularJackOperator_eigen_iff_cleared delta ((n : ℝ) * (L : ℝ) ^ 2) _).mpr
  exact clearedCircularJackOperator_rectangle hd L

end CBetaE

end
