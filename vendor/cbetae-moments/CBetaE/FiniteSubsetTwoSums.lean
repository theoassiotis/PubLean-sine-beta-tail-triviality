/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DifferentialSpectralCoefficients

/-! # Reindexing subset sums supported in sizes zero, one and two -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem orderedPairFinset_injective {n : ℕ} (u v : Fin n × Fin n)
    (hu : u.1 < u.2) (hv : v.1 < v.2) (he : ({u.1, u.2} : Finset (Fin n)) = {v.1, v.2}) : u = v := by
  have ha : u.1 = v.1 ∨ u.1 = v.2 := by
    have hm : u.1 ∈ ({v.1, v.2} : Finset (Fin n)) := he ▸ mem_insert_self _ _
    simpa only [mem_insert, mem_singleton] using hm
  have hb : u.2 = v.1 ∨ u.2 = v.2 := by
    have hm : u.2 ∈ ({v.1, v.2} : Finset (Fin n)) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa only [mem_insert, mem_singleton] using hm
  rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals apply Prod.ext <;> omega

theorem sum_powersetCard_two_univ {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Finset (Fin n) → R) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard 2, f s) =
      ∑ ij ∈ circularPairs n, f {ij.1, ij.2} := by
  symm
  apply sum_bij (fun ij _ => ({ij.1, ij.2} : Finset (Fin n)))
  · intro ij hij
    exact mem_powersetCard.mpr ⟨subset_univ _, card_pair (ne_of_lt (mem_filter.mp hij).2)⟩
  · intro u hu v hv he
    exact orderedPairFinset_injective u v (mem_filter.mp hu).2 (mem_filter.mp hv).2 he
  · intro s hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, pair_comm b a⟩
  · intro _ _
    rfl

theorem sum_prod_powersetCard_one {I R : Type*} [DecidableEq I] [CommSemiring R]
    (s : Finset I) (f : I → R) :
    (∑ t ∈ s.powersetCard 1, ∏ i ∈ t, f i) = ∑ i ∈ s, f i := by
  simp only [powersetCard_one, sum_map, Function.Embedding.coeFn_mk, prod_singleton]

theorem sum_allFinsets_le_two {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Finset (Fin n) → R) (hz : ∀ s, 2 < s.card → f s = 0) :
    (∑ s : Finset (Fin n), f s) =
      f ∅ + (∑ i : Fin n, f {i}) + ∑ ij ∈ circularPairs n, f {ij.1, ij.2} := by
  let singles : Finset (Finset (Fin n)) := univ.image (fun i : Fin n => {i})
  let doubles : Finset (Finset (Fin n)) := (circularPairs n).image (fun ij => {ij.1, ij.2})
  let c := insert ∅ (singles ∪ doubles)
  have hsingle : ∀ s ∈ singles, s.card = 1 := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact card_singleton i
  have hdouble : ∀ s ∈ doubles, s.card = 2 := by
    intro s hs
    obtain ⟨ij, hij, rfl⟩ := mem_image.mp hs
    exact card_pair (ne_of_lt (mem_filter.mp hij).2)
  have hcover (s : Finset (Fin n)) (hs : s.card ≤ 2) : s ∈ c := by
    by_cases he : s = ∅
    · exact he ▸ mem_insert_self _ _
    have hp : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    by_cases h1 : s.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
    · have h2 : s.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      apply mem_insert_of_mem
      apply mem_union_right
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
      · exact mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, pair_comm b a⟩
  have hdis : Disjoint singles doubles := by
    apply disjoint_left.mpr
    intro s hs ht
    have h1 := hsingle s hs
    have h2 := hdouble s ht
    omega
  have hempty : ∅ ∉ singles ∪ doubles := by
    intro h
    rcases mem_union.mp h with h | h
    · have hc := hsingle ∅ h
      simp only [card_empty] at hc
      omega
    · have hc := hdouble ∅ h
      simp only [card_empty] at hc
      omega
  calc
    _ = ∑ s ∈ c, f s := by
      symm
      apply sum_subset (subset_univ c)
      intro s _ hs
      apply hz
      by_contra hn
      exact hs (hcover s (by omega))
    _ = f ∅ + (∑ i : Fin n, f {i}) + ∑ ij ∈ circularPairs n, f {ij.1, ij.2} := by
      rw [show c = insert ∅ (singles ∪ doubles) from rfl, sum_insert hempty, sum_union hdis]
      have hs : (∑ s ∈ singles, f s) = ∑ i : Fin n, f {i} :=
        sum_image (fun i _ j _ he => singleton_injective he)
      have hd : (∑ s ∈ doubles, f s) = ∑ ij ∈ circularPairs n, f {ij.1, ij.2} :=
        sum_image (fun u hu v hv he => orderedPairFinset_injective u v (mem_filter.mp hu).2 (mem_filter.mp hv).2 he)
      rw [hs, hd, add_assoc]

theorem sum_allFinsets_le_one {R : Type*} [AddCommMonoid R] (n : ℕ)
    (f : Finset (Fin n) → R) (hz : ∀ s, 1 < s.card → f s = 0) :
    (∑ s : Finset (Fin n), f s) = f ∅ + ∑ i : Fin n, f {i} := by
  rw [sum_allFinsets_le_two n f (fun s hs => hz s (by omega))]
  have hp : (∑ ij ∈ circularPairs n, f {ij.1, ij.2}) = 0 := by
    apply sum_eq_zero
    intro ij hij
    apply hz
    rw [card_pair (ne_of_lt (mem_filter.mp hij).2)]
    omega
  rw [hp, add_zero]

end CBetaE

end
