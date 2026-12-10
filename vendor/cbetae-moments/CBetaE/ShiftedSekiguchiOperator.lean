/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.WeightedSubsetAlternation

/-! # Polynomial shifted Sekiguchi operators and their degree filtration -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def sekiguchiRowBase {n : ℕ} (delta t : ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.X i + MvPolynomial.C t) * (MvPolynomial.X i + MvPolynomial.C delta) ^ (n - 1 - i.val)

noncomputable def sekiguchiRowShift {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.X i ^ (n - 1 - i.val + 1)

noncomputable def shiftedSekiguchiSeed {n : ℕ} (delta t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  weightedShiftSum (sekiguchiRowBase delta t) sekiguchiRowShift (fun s => subsetShift s p) univ

noncomputable def shiftedSekiguchiOperator {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℝ :=
  ⟨alternationQuotient (shiftedSekiguchiSeed delta t p.val), isSymmetric_alternationQuotient _⟩

theorem shiftedSekiguchiOperator_spec {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    polynomialAlternation (shiftedSekiguchiSeed delta t p.val) =
      circularVandermonde n * (shiftedSekiguchiOperator delta t p).val := alternationQuotient_spec _

theorem totalDegree_sekiguchiRowShift (n : ℕ) (i : Fin n) :
    (sekiguchiRowShift i).totalDegree = n - 1 - i.val + 1 := by
  exact MvPolynomial.totalDegree_X_pow _ _

theorem totalDegree_sekiguchiRowBase_le {n : ℕ} (delta t : ℝ) (i : Fin n) :
    (sekiguchiRowBase delta t i).totalDegree ≤ (n - 1 - i.val) + 1 := by
  unfold sekiguchiRowBase
  have hpow : ((MvPolynomial.X i + MvPolynomial.C delta : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)).totalDegree ≤ n - 1 - i.val := by
    simpa using (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (totalDegree_X_add_C_le i delta))
  exact (MvPolynomial.totalDegree_mul _ _).trans (by have := totalDegree_X_add_C_le i t; omega)

theorem homogeneousComponent_sekiguchiRowBase {n : ℕ} (delta t : ℝ) (i : Fin n) :
    MvPolynomial.homogeneousComponent (n - 1 - i.val + 1) (sekiguchiRowBase delta t i) =
      sekiguchiRowShift i := by
  have hpow : ((MvPolynomial.X i + MvPolynomial.C delta : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)).totalDegree ≤ n - 1 - i.val := by
    simpa using (MvPolynomial.totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (totalDegree_X_add_C_le i delta))
  have htop := homogeneousComponent_pow_of_degree_le
    (MvPolynomial.X i + MvPolynomial.C delta) 1 (n - 1 - i.val) (totalDegree_X_add_C_le i delta)
  simp only [mul_one, homogeneousComponent_X_add_C] at htop
  rw [sekiguchiRowBase, Nat.add_comm _ 1, homogeneousComponent_mul_of_degree_le _ _ _ _
    (totalDegree_X_add_C_le i t) hpow, homogeneousComponent_X_add_C, htop]
  simp only [sekiguchiRowShift, pow_succ]
  ring

theorem totalDegree_sekiguchiRowDifference_le {n : ℕ} (delta t : ℝ) (i : Fin n) :
    (sekiguchiRowBase delta t i - sekiguchiRowShift i).totalDegree ≤ n - 1 - i.val := by
  have hbound : (sekiguchiRowBase delta t i - sekiguchiRowShift i).totalDegree ≤ (n - 1 - i.val) + 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (totalDegree_sekiguchiRowBase_le delta t i) (totalDegree_sekiguchiRowShift n i).le)
  have hz : MvPolynomial.homogeneousComponent ((n - 1 - i.val) + 1)
      (sekiguchiRowBase delta t i - sekiguchiRowShift i) = 0 := by
    rw [map_sub, homogeneousComponent_sekiguchiRowBase]
    have hs : MvPolynomial.homogeneousComponent ((n - 1 - i.val) + 1) (sekiguchiRowShift i) =
        sekiguchiRowShift i := MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow i _)
    rw [hs, sub_self]
  simpa only [Nat.add_sub_cancel] using totalDegree_le_pred_of_homogeneousComponent_eq_zero _ hbound hz

theorem shiftedSekiguchiSeed_differences {n : ℕ} (delta t : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    shiftedSekiguchiSeed delta t p =
      ∑ s : Finset (Fin n), (∏ i ∈ s, sekiguchiRowShift i) *
        (∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i)) * subsetDifference s p := by
  rw [shiftedSekiguchiSeed, ← weightedDifferenceSum_eq_weightedShiftSum, weightedDifferenceSum]
  have he (s : Finset (Fin n)) : subsetAlternation (fun u => subsetShift u p) s = subsetDifference s p := by
    unfold subsetAlternation subsetDifference
    apply sum_congr rfl
    intro u _
    simp only [map_pow, map_neg, map_one]
  simp_rw [he]
  have hu : (univ : Finset (Fin n)).powerset = univ := by ext s; simp
  rw [hu]

theorem totalDegree_shiftedSekiguchiSeed_le {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    (shiftedSekiguchiSeed delta t p).totalDegree ≤ (∑ i : Fin n, (n - 1 - i.val)) + d := by
  rw [shiftedSekiguchiSeed_differences]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s _
  have hd := subsetDifference_degree_control s p d hp
  by_cases hsmall : d < s.card
  · rw [hd.1 hsmall, mul_zero, MvPolynomial.totalDegree_zero]
    omega
  · have hsel : (∏ i ∈ s, sekiguchiRowShift i).totalDegree ≤ (∑ i ∈ s, (n - 1 - i.val)) + s.card := by
      calc
        _ ≤ ∑ i ∈ s, (sekiguchiRowShift i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
        _ = _ := by simp only [totalDegree_sekiguchiRowShift, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    have hother : (∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i)).totalDegree ≤
        ∑ i ∈ univ \ s, (n - 1 - i.val) :=
      totalDegree_prod_le _ _ _ (fun i _ => totalDegree_sekiguchiRowDifference_le delta t i)
    have hsum := sum_sdiff (subset_univ s) (f := fun i : Fin n => n - 1 - i.val)
    have hb := MvPolynomial.totalDegree_mul
      ((∏ i ∈ s, sekiguchiRowShift i) * ∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i))
      (subsetDifference s p)
    have hab := MvPolynomial.totalDegree_mul (∏ i ∈ s, sekiguchiRowShift i)
      (∏ i ∈ univ \ s, (sekiguchiRowBase delta t i - sekiguchiRowShift i))
    omega

theorem totalDegree_shiftedSekiguchiOperator_le {n : ℕ} (delta t : ℝ)
    (p : MvPolynomial.symmetricSubalgebra (Fin n) ℝ) :
    (shiftedSekiguchiOperator delta t p).val.totalDegree ≤ p.val.totalDegree := by
  by_cases hz : (shiftedSekiguchiOperator delta t p).val = 0
  · rw [hz, MvPolynomial.totalDegree_zero]
    omega
  have hb := (totalDegree_polynomialAlternation_le _).trans
    (totalDegree_shiftedSekiguchiSeed_le delta t p.val p.val.totalDegree le_rfl)
  rw [shiftedSekiguchiOperator_spec, MvPolynomial.totalDegree_mul_of_isDomain
    (circularVandermonde_ne_zero n) hz, totalDegree_circularVandermonde] at hb
  omega

end CBetaE

end
