/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriRestrictedKernel

/-! # Factoring forced coordinates out of a finite subset generating sum -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem sum_powerset_forced {α R : Type*} [DecidableEq α] [CommSemiring R]
    (u f : Finset α) (hfu : f ⊆ u) (t : R) (a : Finset α → R) :
    (∑ s ∈ u.powerset, t ^ s.card * (if f ⊆ s then a (s \ f) else 0)) =
      t ^ f.card * ∑ s ∈ (u \ f).powerset, t ^ s.card * a s := by
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_bij (fun s _ => s \ f)
  · intro s hs
    have hsu := (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hsu (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  · intro s hs w hw heq
    have hfs := (Finset.mem_filter.mp hs).2
    have hfw := (Finset.mem_filter.mp hw).2
    have hsrec := Finset.sdiff_union_of_subset hfs
    have hwrec := Finset.sdiff_union_of_subset hfw
    rw [heq] at hsrec
    exact hsrec.symm.trans hwrec
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hdisj : Disjoint f s := Finset.disjoint_left.mpr
      (fun i hi his => (Finset.mem_sdiff.mp (hsub his)).2 hi)
    have hsf : (f ∪ s) \ f = s := by
      ext i
      by_cases hif : i ∈ f
      · have his : i ∉ s := fun h => (Finset.disjoint_left.mp hdisj) hif h
        simp [hif, his]
      · simp [hif]
    refine ⟨f ∪ s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩, hsf⟩
    intro i hi
    rcases Finset.mem_union.mp hi with hf | hs
    · exact hfu hf
    · exact (Finset.mem_sdiff.mp (hsub hs)).1
  · intro s hs
    have hfs := (Finset.mem_filter.mp hs).2
    have hc : s.card = f.card + (s \ f).card := by
      rw [Nat.add_comm]
      exact (Finset.card_sdiff_add_card_eq_card hfs).symm
    rw [hc, pow_add]
    ring

theorem sum_powerset_forced_scaled {α R : Type*} [DecidableEq α] [CommSemiring R]
    (u f : Finset α) (hfu : f ⊆ u) (t c : R) (a : Finset α → R) :
    (∑ s ∈ u.powerset, t ^ s.card * (if f ⊆ s then c * a (s \ f) else 0)) =
      t ^ f.card * c * ∑ s ∈ (u \ f).powerset, t ^ s.card * a s := by
  rw [sum_powerset_forced u f hfu t (fun s => c * a s)]
  have he : (∑ s ∈ (u \ f).powerset, t ^ s.card * (c * a s)) =
      c * ∑ s ∈ (u \ f).powerset, t ^ s.card * a s := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he, mul_assoc]

end CBetaE

end
