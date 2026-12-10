/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PolynomialFiniteDifferences

/-! # A weighted finite subset alternation identity -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

noncomputable def subsetAlternation {I R : Type*} [DecidableEq I] [CommRing R]
    (f : Finset I → R) (s : Finset I) : R :=
  ∑ t ∈ s.powerset, (-1 : R) ^ t.card * f t

theorem subsetAlternation_insert {I R : Type*} [DecidableEq I] [CommRing R]
    (f : Finset I → R) (s : Finset I) (i : I) (hi : i ∉ s) :
    subsetAlternation f (insert i s) = subsetAlternation f s - subsetAlternation (fun t => f (insert i t)) s := by
  rw [subsetAlternation, sum_powerset_insert hi]
  change subsetAlternation f s + _ = _
  rw [sub_eq_add_neg]
  congr 1
  rw [subsetAlternation, ← sum_neg_distrib]
  apply sum_congr rfl
  intro t ht
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hi), pow_succ]
  ring

noncomputable def weightedDifferenceSum {I R : Type*} [DecidableEq I] [CommRing R]
    (a b : I → R) (f : Finset I → R) (s : Finset I) : R :=
  ∑ t ∈ s.powerset, (∏ i ∈ t, b i) * (∏ i ∈ s \ t, (a i - b i)) * subsetAlternation f t

noncomputable def weightedShiftSum {I R : Type*} [DecidableEq I] [CommRing R]
    (a b : I → R) (f : Finset I → R) (s : Finset I) : R :=
  ∑ t ∈ s.powerset, (-1 : R) ^ t.card * (∏ i ∈ t, b i) * (∏ i ∈ s \ t, a i) * f t

theorem weightedDifferenceSum_insert {I R : Type*} [DecidableEq I] [CommRing R]
    (a b : I → R) (f : Finset I → R) (s : Finset I) (i : I) (hi : i ∉ s) :
    weightedDifferenceSum a b f (insert i s) =
      a i * weightedDifferenceSum a b f s -
        b i * weightedDifferenceSum a b (fun t => f (insert i t)) s := by
  rw [weightedDifferenceSum, sum_powerset_insert hi]
  have hleft : (∑ t ∈ s.powerset, (∏ j ∈ t, b j) *
      (∏ j ∈ insert i s \ t, (a j - b j)) * subsetAlternation f t) =
      (a i - b i) * weightedDifferenceSum a b f s := by
    rw [weightedDifferenceSum, mul_sum]
    apply sum_congr rfl
    intro t ht
    have hit := notMem_mono (mem_powerset.mp ht) hi
    rw [insert_sdiff_of_notMem _ hit, prod_insert (notMem_mono sdiff_subset hi)]
    ring
  have hright : (∑ t ∈ s.powerset, (∏ j ∈ insert i t, b j) *
      (∏ j ∈ insert i s \ insert i t, (a j - b j)) * subsetAlternation f (insert i t)) =
      b i * (weightedDifferenceSum a b f s - weightedDifferenceSum a b (fun t => f (insert i t)) s) := by
    rw [weightedDifferenceSum, weightedDifferenceSum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro t ht
    have hit := notMem_mono (mem_powerset.mp ht) hi
    rw [prod_insert hit, insert_sdiff_insert, sdiff_insert_of_notMem hi,
      subsetAlternation_insert f t i hit]
    ring
  rw [hleft, hright]
  ring

theorem weightedShiftSum_insert {I R : Type*} [DecidableEq I] [CommRing R]
    (a b : I → R) (f : Finset I → R) (s : Finset I) (i : I) (hi : i ∉ s) :
    weightedShiftSum a b f (insert i s) =
      a i * weightedShiftSum a b f s -
        b i * weightedShiftSum a b (fun t => f (insert i t)) s := by
  rw [weightedShiftSum, sum_powerset_insert hi]
  have hleft : (∑ t ∈ s.powerset, (-1 : R) ^ t.card * (∏ j ∈ t, b j) *
      (∏ j ∈ insert i s \ t, a j) * f t) = a i * weightedShiftSum a b f s := by
    rw [weightedShiftSum, mul_sum]
    apply sum_congr rfl
    intro t ht
    have hit := notMem_mono (mem_powerset.mp ht) hi
    rw [insert_sdiff_of_notMem _ hit, prod_insert (notMem_mono sdiff_subset hi)]
    ring
  have hright : (∑ t ∈ s.powerset, (-1 : R) ^ (insert i t).card * (∏ j ∈ insert i t, b j) *
      (∏ j ∈ insert i s \ insert i t, a j) * f (insert i t)) =
      -(b i * weightedShiftSum a b (fun t => f (insert i t)) s) := by
    rw [weightedShiftSum, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro t ht
    have hit := notMem_mono (mem_powerset.mp ht) hi
    rw [card_insert_of_notMem hit, pow_succ, prod_insert hit,
      insert_sdiff_insert, sdiff_insert_of_notMem hi]
    ring
  rw [hleft, hright, sub_eq_add_neg]

/-- Weighted inclusion-exclusion changes coordinate shifts to finite
differences, for an arbitrary function on finite subsets. -/
theorem weightedDifferenceSum_eq_weightedShiftSum {I R : Type*} [DecidableEq I] [CommRing R]
    (a b : I → R) (f : Finset I → R) (s : Finset I) :
    weightedDifferenceSum a b f s = weightedShiftSum a b f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [weightedDifferenceSum, weightedShiftSum, subsetAlternation]
  | @insert i s hi ih =>
    rw [weightedDifferenceSum_insert a b f s i hi, weightedShiftSum_insert a b f s i hi,
      ih f, ih (fun t => f (insert i t))]

end CBetaE

end
