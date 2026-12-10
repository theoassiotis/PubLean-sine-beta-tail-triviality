/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MixedPartialPrincipalSymbol

/-! # Subleading translated powers and the differential row factors -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem totalDegree_translatedPower_sub_le {n : ℕ} (i : Fin n) (c : ℝ) (k : ℕ) :
    ((MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k - MvPolynomial.X i ^ k).totalDegree ≤ k - 1 := by
  have hpow : ((MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k).totalDegree ≤ k := by
    simpa using (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left k (totalDegree_X_add_C_le i c))
  have htop := homogeneousComponent_pow_of_degree_le (MvPolynomial.X i + MvPolynomial.C c) 1 k (totalDegree_X_add_C_le i c)
  simp only [mul_one, homogeneousComponent_X_add_C] at htop
  apply totalDegree_le_pred_of_homogeneousComponent_eq_zero
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hpow (by rw [MvPolynomial.totalDegree_X_pow]))
  · rw [map_sub, htop, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow i k), sub_self]

theorem homogeneousComponent_translatedPower_sub {n : ℕ} (i : Fin n) (c : ℝ) (k : ℕ) :
    MvPolynomial.homogeneousComponent (k - 1)
        ((MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ k - MvPolynomial.X i ^ k) =
      MvPolynomial.C ((k : ℝ) * c) * MvPolynomial.X i ^ (k - 1) := by
  induction k with
  | zero => simp only [pow_zero, sub_self, map_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simp only [Nat.zero_add, Nat.sub_self, pow_one, add_sub_cancel_left, Nat.cast_one, one_mul, pow_zero, mul_one]
      exact MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_C (Fin n) c)
    · have he : (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) ℝ) ^ (k + 1) - MvPolynomial.X i ^ (k + 1) =
          (MvPolynomial.X i + MvPolynomial.C c) * ((MvPolynomial.X i + MvPolynomial.C c) ^ k - MvPolynomial.X i ^ k) +
            MvPolynomial.C c * MvPolynomial.X i ^ k := by rw [pow_succ, pow_succ]; ring
      have hpow : MvPolynomial.X i * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (k - 1) = MvPolynomial.X i ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hmul := homogeneousComponent_mul_of_degree_le (MvPolynomial.X i + MvPolynomial.C c)
        ((MvPolynomial.X i + MvPolynomial.C c) ^ k - MvPolynomial.X i ^ k) 1 (k - 1)
        (totalDegree_X_add_C_le i c) (totalDegree_translatedPower_sub_le i c k)
      rw [show 1 + (k - 1) = k by omega, homogeneousComponent_X_add_C, ih] at hmul
      rw [Nat.add_sub_cancel, he, map_add, hmul, MvPolynomial.homogeneousComponent_C_mul,
        MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow i k)]
      calc
        _ = (MvPolynomial.C ((k : ℝ) * c) + MvPolynomial.C c) * MvPolynomial.X i ^ k := by rw [← hpow]; ring
        _ = _ := by rw [← map_add]; congr 2; push_cast; ring

noncomputable def sekiguchiDifferentialRow {n : ℕ} (delta t : ℝ) (i : Fin n) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (t + delta * (n - 1 - i.val : ℕ)) * MvPolynomial.X i ^ (n - 1 - i.val)

theorem homogeneousComponent_sekiguchiRowDifference {n : ℕ} (delta t : ℝ) (i : Fin n) :
    MvPolynomial.homogeneousComponent (n - 1 - i.val) (sekiguchiRowBase delta t i - sekiguchiRowShift i) =
      sekiguchiDifferentialRow delta t i := by
  let k := n - 1 - i.val
  change MvPolynomial.homogeneousComponent k
      ((MvPolynomial.X i + MvPolynomial.C t) * (MvPolynomial.X i + MvPolynomial.C delta) ^ k - MvPolynomial.X i ^ (k + 1)) =
    MvPolynomial.C (t + delta * (k : ℝ)) * MvPolynomial.X i ^ k
  have he : (MvPolynomial.X i + MvPolynomial.C t) * (MvPolynomial.X i + MvPolynomial.C delta) ^ k -
      (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (k + 1) =
    MvPolynomial.C t * (MvPolynomial.X i + MvPolynomial.C delta) ^ k +
      MvPolynomial.X i * ((MvPolynomial.X i + MvPolynomial.C delta) ^ k - MvPolynomial.X i ^ k) := by
    rw [pow_succ]
    ring
  have htop := homogeneousComponent_pow_of_degree_le
    (MvPolynomial.X i + MvPolynomial.C delta) 1 k (totalDegree_X_add_C_le i delta)
  simp only [mul_one, homogeneousComponent_X_add_C] at htop
  rw [he, map_add, MvPolynomial.homogeneousComponent_C_mul, htop]
  by_cases hk : k = 0
  · simp only [hk, pow_zero, sub_self, mul_zero, map_zero, add_zero, Nat.cast_zero, mul_zero]
  · have hmul := homogeneousComponent_mul_of_degree_le (MvPolynomial.X i)
      ((MvPolynomial.X i + MvPolynomial.C delta) ^ k - MvPolynomial.X i ^ k) 1 (k - 1)
      (by rw [MvPolynomial.totalDegree_X]) (totalDegree_translatedPower_sub_le i delta k)
    rw [show 1 + (k - 1) = k by omega,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℝ i),
      homogeneousComponent_translatedPower_sub] at hmul
    rw [hmul]
    have hpow : MvPolynomial.X i * (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (k - 1) = MvPolynomial.X i ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc
      _ = (MvPolynomial.C t + MvPolynomial.C ((k : ℝ) * delta)) * MvPolynomial.X i ^ k := by rw [← hpow]; ring
      _ = _ := by rw [← map_add, mul_comm (k : ℝ) delta]

end CBetaE

end
