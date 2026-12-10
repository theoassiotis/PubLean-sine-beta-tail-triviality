/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ShiftedSekiguchiEigenfunction
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # The highest surviving coordinate difference is a partial derivative -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem subsetShift_singleton_X {n : ℕ} (i j : Fin n) :
    subsetShift {i} (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.X j - if j = i then 1 else 0 := by
  simp only [subsetShift, MvPolynomial.aeval_X, mem_singleton]

theorem difference_mul_X {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    p * MvPolynomial.X j - subsetShift {i} (p * MvPolynomial.X j) =
      (p - subsetShift {i} p) * MvPolynomial.X j + if j = i then subsetShift {i} p else 0 := by
  rw [map_mul, subsetShift_singleton_X]
  by_cases he : j = i <;> simp only [he, ite_true, ite_false] <;> ring

theorem difference_principal_mul_X {n : ℕ} (i j : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (ih : ∀ d : ℕ, p.totalDegree ≤ d →
      MvPolynomial.homogeneousComponent (d - 1) (p - subsetShift {i} p) =
        MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d p))
    (d : ℕ) (hp : (p * MvPolynomial.X j).totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent (d - 1) (p * MvPolynomial.X j - subsetShift {i} (p * MvPolynomial.X j)) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d (p * MvPolynomial.X j)) := by
  by_cases hz : p = 0
  · simp only [hz, zero_mul, map_zero, sub_self]
  have hd : p.totalDegree + 1 ≤ d := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hz (MvPolynomial.X_ne_zero j), MvPolynomial.totalDegree_X] at hp
    exact hp
  let a := d - 1
  have he : d = a + 1 := by omega
  have hpa : p.totalDegree ≤ a := by dsimp only [a]; omega
  have hprod : MvPolynomial.homogeneousComponent d (p * MvPolynomial.X j) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.X j := by
    rw [he, homogeneousComponent_mul_of_degree_le _ _ _ _ hpa (by rw [MvPolynomial.totalDegree_X]),
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℝ j)]
  have hfirst : MvPolynomial.homogeneousComponent a ((p - subsetShift {i} p) * MvPolynomial.X j) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent a p) * MvPolynomial.X j := by
    by_cases ha : a = 0
    · have hdiff := sub_subsetShift_eq_zero_of_degree_zero {i} p (by simpa only [ha] using hpa)
      rw [hdiff, zero_mul, map_zero, ha, MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C, zero_mul]
    · have hai : (a - 1) + 1 = a := by omega
      have hb := homogeneousComponent_mul_of_degree_le (p - subsetShift {i} p) (MvPolynomial.X j)
        (a - 1) 1 (totalDegree_sub_subsetShift_le_pred {i} p a hpa) (by rw [MvPolynomial.totalDegree_X])
      rw [hai, ih a hpa, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℝ j)] at hb
      exact hb
  have hsecond : MvPolynomial.homogeneousComponent a (if j = i then subsetShift {i} p else 0) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.pderiv i (MvPolynomial.X j) := by
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj, MvPolynomial.pderiv_X_self, mul_one, homogeneousComponent_subsetShift {i} p a hpa]
    · rw [ite_eq_right hj, map_zero, MvPolynomial.pderiv_X_of_ne hj, mul_zero]
  rw [difference_mul_X, map_add, hprod, MvPolynomial.pderiv_mul]
  change MvPolynomial.homogeneousComponent a ((p - subsetShift {i} p) * MvPolynomial.X j) +
    MvPolynomial.homogeneousComponent a (if j = i then subsetShift {i} p else 0) = _
  rw [hfirst, hsecond]

theorem difference_principal_monomial {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) (c : ℝ)
    (d : ℕ) (hp : (MvPolynomial.monomial m c).totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent (d - 1)
        (MvPolynomial.monomial m c - subsetShift {i} (MvPolynomial.monomial m c)) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m c)) := by
  have hm := MvPolynomial.induction_on_monomial
    (motive := fun p : MvPolynomial (Fin n) ℝ => ∀ d : ℕ, p.totalDegree ≤ d →
      MvPolynomial.homogeneousComponent (d - 1) (p - subsetShift {i} p) =
        MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d p))
    (fun c d _ => by
      have hc : MvPolynomial.C c - subsetShift {i} (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = 0 := by
        simp [subsetShift]
      rw [hc, map_zero, MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) c)]
      split_ifs <;> simp only [MvPolynomial.pderiv_C, map_zero])
    (fun p j ih d hp => difference_principal_mul_X i j p ih d hp) m c
  exact hm d hp

theorem homogeneousComponent_sub_singletonShift {n : ℕ} (i : Fin n)
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    MvPolynomial.homogeneousComponent (d - 1) (p - subsetShift {i} p) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d p) := by
  have hleft : p - subsetShift {i} p =
      ∑ m ∈ p.support, (MvPolynomial.monomial m (p.coeff m) - subsetShift {i} (MvPolynomial.monomial m (p.coeff m))) := by
    symm
    rw [sum_sub_distrib, ← map_sum, ← MvPolynomial.as_sum]
  have hright : MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d p) =
      ∑ m ∈ p.support, MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (p.coeff m))) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum, map_sum]
  rw [hleft, hright, map_sum]
  apply sum_congr rfl
  intro m hm
  exact difference_principal_monomial i m (p.coeff m) d
    ((MvPolynomial.totalDegree_monomial_le _ _).trans ((MvPolynomial.le_totalDegree hm).trans hp))

end CBetaE

end
