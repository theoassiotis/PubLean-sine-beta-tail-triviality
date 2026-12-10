/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriTopStripFactors
public import CBetaE.PieriTopRaiseProducts

/-! # Finite product indices for simultaneous top strips -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem prod_top_strict_pairs {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    (∏ a : Fin (n + 1), ∏ b : Fin (n + 1), if a < b then f a b else 1) =
      ∏ i : Fin n, ∏ j : Fin n, if i ≤ j then f i.castSucc j.succ else 1 := by
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ b : Fin (n + 1), if Fin.last n < b then f (Fin.last n) b else 1) = 1 := by
    apply Finset.prod_eq_one
    intro b _
    simp only [not_lt_of_ge (Fin.le_last b), ite_false]
  rw [hlast, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ]
  simp only [not_lt_of_ge (Fin.zero_le i.castSucc), ite_false, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  have he : i.castSucc < j.succ ↔ i ≤ j := by
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [he]

theorem prod_strip_cross_indices {M : Type*} [CommMonoid M] {n : ℕ}
    (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i ≤ j then
      (if i.castSucc ∈ s then f i.castSucc j else 1) *
        (if j.succ ∈ s then f j.succ i else 1) else 1) =
      ∏ k ∈ s, ∏ j : Fin n, f k j := by
  have hsingle (a : Fin (n + 1)) (l : Fin n) :
      (if a ∈ s then f a l else 1) = ∏ k ∈ s, if a = k then f k l else 1 := by
    by_cases ha : a ∈ s
    · rw [ite_eq_left ha, Finset.prod_eq_single a]
      · simp only [ite_true]
      · intro k _ hka
        exact ite_eq_right (Ne.symm hka)
      · exact fun h => False.elim (h ha)
    · rw [ite_eq_right ha]
      symm
      apply Finset.prod_eq_one
      intro k hk
      exact ite_eq_right (show a ≠ k from by intro h; subst k; exact ha hk)
  have hf (i j : Fin n) :
      (if i ≤ j then (if i.castSucc ∈ s then f i.castSucc j else 1) *
        (if j.succ ∈ s then f j.succ i else 1) else 1) =
      ∏ k ∈ s, if i ≤ j then (if i.castSucc = k then f k j else 1) *
        (if j.succ = k then f k i else 1) else 1 := by
    by_cases hij : i ≤ j
    · simp only [hij, ite_true, hsingle, ← Finset.prod_mul_distrib]
    · simp only [hij, ite_false, Finset.prod_const_one]
  simp_rw [hf]
  rw [Finset.prod_comm]
  conv_lhs => arg 2; ext j; rw [Finset.prod_comm]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.prod_comm, prod_topRaise_row_column]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> rfl

theorem stripHookProduct_eq_triangle {n : ℕ} (delta : ℝ) (top : Signature (n + 1))
    (s : Finset (Fin (n + 1))) :
    stripHookProduct delta top s = ∏ i : Fin n, ∏ j : Fin n,
      if i ≤ j then stripPairHook delta (signatureSpectralNode delta top) s i.castSucc j.succ else 1 := by
  rw [← prod_top_strict_pairs (stripPairHook delta (signatureSpectralNode delta top) s)]
  unfold stripHookProduct stripPairHook
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  by_cases hab : a < b <;> simp only [hab, true_and, false_and, ite_false, ite_true]

theorem prod_strict_pair_symm {M : Type*} [CommMonoid M] {m : ℕ}
    (f : Fin m → Fin m → M) (hdiag : ∀ i, f i i = 1) :
    (∏ a : Fin m, ∏ b : Fin m, if a < b then f a b * f b a else 1) =
      ∏ a : Fin m, ∏ b : Fin m, f a b := by
  have hIoi (a : Fin m) :
      (∏ b ∈ Finset.Ioi a, f a b * f b a) = ∏ b : Fin m, if a < b then f a b * f b a else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext b
    simp
  simp_rw [← hIoi]
  rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun a b => f b a)]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_subset (Finset.subset_univ _)
  intro b _ hb
  have he : b = a := by simpa using hb
  subst b
  exact hdiag a

theorem nodeSubsetWeight_eq_strip_triangle {n : ℕ} (theta : ℝ)
    (x : Fin (n + 1) → ℝ) (s : Finset (Fin (n + 1))) :
    nodeSubsetWeight theta x s = ∏ i : Fin n, ∏ j : Fin n,
      if i ≤ j then stripPairKernel theta x s i.castSucc j.succ else 1 := by
  let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun a b =>
    if a ∈ s ∧ b ∉ s then (x a - x b + theta) / (x a - x b) else 1
  have hdiag (a : Fin (n + 1)) : f a a = 1 := by simp [f]
  have hprod (a : Fin (n + 1)) :
      (∏ b, f a b) = if a ∈ s then
        ∏ b ∈ Finset.univ \ s, (x a - x b + theta) / (x a - x b) else 1 := by
    by_cases ha : a ∈ s
    · simp only [f, ha, true_and, ite_true]
      rw [← Finset.prod_filter]
      congr 1
      ext b
      simp
    · simp [f, ha]
  have hfull : (∏ a, ∏ b, f a b) = nodeSubsetWeight theta x s := by
    simp_rw [hprod]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  rw [← prod_top_strict_pairs (stripPairKernel theta x s)]
  symm
  change (∏ a : Fin (n + 1), ∏ b : Fin (n + 1), if a < b then f a b * f b a else 1) = _
  rw [prod_strict_pair_symm f hdiag, hfull]

end CBetaE

end
