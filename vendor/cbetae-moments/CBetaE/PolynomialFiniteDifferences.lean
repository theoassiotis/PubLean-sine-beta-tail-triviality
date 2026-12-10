/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SignatureGridUnisolvence
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Exact finite differences and their degree lowering -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem subsetShift_comp_disjoint {n : ℕ} (s t : Finset (Fin n)) (hd : Disjoint s t) :
    (subsetShift s).comp (subsetShift t) = subsetShift (s ∪ t) := by
  ext i
  have hn : ¬ (i ∈ s ∧ i ∈ t) := fun h => (disjoint_left.mp hd) h.1 h.2
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [subsetShift, hs, ht] at *

theorem totalDegree_le_pred_of_homogeneousComponent_eq_zero {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    (hz : MvPolynomial.homogeneousComponent d p = 0) : p.totalDegree ≤ d - 1 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hb : m.degree ≤ d := (MvPolynomial.le_totalDegree hm).trans hp
  have hn : m.degree ≠ d := by
    intro he
    have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff m) hz
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left he] at hc
    change p.coeff m = 0 at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  change m.degree ≤ d - 1
  omega

theorem totalDegree_sub_subsetShift_le_pred {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    (p - subsetShift s p).totalDegree ≤ d - 1 := by
  apply totalDegree_le_pred_of_homogeneousComponent_eq_zero
  · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hp ((totalDegree_subsetShift_le s p).trans hp))
  · rw [map_sub, homogeneousComponent_subsetShift s p d hp, sub_self]

theorem sub_subsetShift_eq_zero_of_degree_zero {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ 0) : p - subsetShift s p = 0 := by
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
  rw [hc]
  simp [subsetShift]

noncomputable def subsetDifference {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ t ∈ s.powerset, MvPolynomial.C ((-1 : ℝ) ^ t.card) * subsetShift t p

theorem subsetDifference_empty {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : subsetDifference ∅ p = p := by
  simp [subsetDifference, subsetShift, MvPolynomial.aeval_X_left_apply]

theorem subsetDifference_insert {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (p : MvPolynomial (Fin n) ℝ) :
    subsetDifference (insert i s) p = subsetDifference s p - subsetShift {i} (subsetDifference s p) := by
  rw [subsetDifference, sum_powerset_insert hi]
  change subsetDifference s p + _ = _
  rw [sub_eq_add_neg]
  congr 1
  rw [subsetDifference, map_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro t ht
  have hit : i ∉ t := notMem_mono (mem_powerset.mp ht) hi
  have hdis : Disjoint ({i} : Finset (Fin n)) t := disjoint_singleton_left.mpr hit
  have hshift : subsetShift (insert i t) p = subsetShift {i} (subsetShift t p) := by
    change subsetShift ({i} ∪ t) p = ((subsetShift {i}).comp (subsetShift t)) p
    rw [subsetShift_comp_disjoint _ _ hdis]
  rw [card_insert_of_notMem hit, pow_succ, map_mul, MvPolynomial.C_neg, MvPolynomial.C_1,
    hshift, map_mul]
  have hc (a : ℝ) : subsetShift {i} (MvPolynomial.C a) = MvPolynomial.C a := by simp [subsetShift]
  rw [hc]
  ring

theorem subsetDifference_degree_control {n : ℕ} (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    (d < s.card → subsetDifference s p = 0) ∧
      (subsetDifference s p).totalDegree ≤ d - s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty, subsetDifference_empty, Nat.sub_zero, not_lt_zero, false_implies, true_and]
    exact hp
  | @insert i s hi ih =>
    rw [subsetDifference_insert s i hi, card_insert_of_notMem hi]
    by_cases hlt : d < s.card
    · rw [ih.1 hlt, map_zero, sub_zero, MvPolynomial.totalDegree_zero]
      exact ⟨fun _ => rfl, Nat.zero_le _⟩
    · constructor
      · intro hsmall
        have he : d = s.card := by omega
        apply sub_subsetShift_eq_zero_of_degree_zero
        simpa only [he, Nat.sub_self] using ih.2
      · have hb := totalDegree_sub_subsetShift_le_pred {i} (subsetDifference s p) (d - s.card) ih.2
        have he : d - s.card - 1 = d - (s.card + 1) := by omega
        simpa only [he] using hb

end CBetaE

end
