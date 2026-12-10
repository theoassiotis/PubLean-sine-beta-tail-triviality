/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriRestrictedKernel
public import CBetaE.PieriStripHookUnion

/-! # Cancellation of forced upper nodes against paired lower nodes -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem forced_upper_pair_cancellation (theta q : ℝ) :
    ((q - 1 + theta) / (q - 1)) * ((q - theta) / q) = hookGapFactor (1 - theta) q := by
  unfold hookGapFactor
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem restrictedUpperKernel_shift_forced {m n : ℕ}
    (x : Fin m → ℝ) (y : Fin n → ℝ) (e : Fin n ↪ Fin m)
    (d : Finset (Fin n)) (a : Finset (Fin m)) (theta : ℝ)
    (hdisj : Disjoint a (d.map e)) (hwall : ∀ j ∈ d, y j = x (e j)) :
    restrictedUpperKernel theta (fun i => x i + if i ∈ d.map e then 1 else 0) y
      Finset.univ Finset.univ a =
    (∏ i ∈ a, ∏ j ∈ d, hookGapFactor (1 - theta) (x i - x (e j))) *
      restrictedUpperKernel theta x y (Finset.univ \ d.map e) (Finset.univ \ d) a := by
  let f := d.map e
  let u := (Finset.univ \ f) \ a
  have ha (i : Fin m) (hi : i ∈ a) : i ∉ f := fun hf => (Finset.disjoint_left.mp hdisj) hi hf
  have hsplit : (Finset.univ : Finset (Fin m)) \ a = u ∪ f := by
    ext i
    by_cases hif : i ∈ f
    · have hia : i ∉ a := fun h => ha i h hif
      simp [u, hif, hia]
    · simp [u, hif]
  have huf : Disjoint u f := by
    apply Finset.disjoint_left.mpr
    intro i hi hf
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hf
  have hrowN (i : Fin m) (hi : i ∈ a) :
      (∏ k ∈ Finset.univ \ a,
        ((x i + if i ∈ f then 1 else 0) - (x k + if k ∈ f then 1 else 0) + theta) /
          ((x i + if i ∈ f then 1 else 0) - (x k + if k ∈ f then 1 else 0))) =
      (∏ k ∈ u, (x i - x k + theta) / (x i - x k)) *
        ∏ j ∈ d, (x i - x (e j) - 1 + theta) / (x i - x (e j) - 1) := by
    rw [hsplit, Finset.prod_union huf]
    congr 1
    · apply Finset.prod_congr rfl
      intro k hk
      have hkf := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
      simp only [ha i hi, hkf, ite_false, add_zero]
    · change (∏ k ∈ d.map e, _) = _
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro j hj
      have hjf : e j ∈ f := Finset.mem_map.mpr ⟨j, hj, rfl⟩
      simp only [ha i hi, hjf, ite_false, ite_true, add_zero]
      congr 1 <;> ring
  have hrowC (i : Fin m) (hi : i ∈ a) :
      (∏ j : Fin n, ((x i + if i ∈ f then 1 else 0) - y j - theta) /
        ((x i + if i ∈ f then 1 else 0) - y j)) =
      (∏ j ∈ Finset.univ \ d, (x i - y j - theta) / (x i - y j)) *
        ∏ j ∈ d, (x i - x (e j) - theta) / (x i - x (e j)) := by
    simp only [ha i hi, ite_false, add_zero]
    rw [← Finset.prod_sdiff (Finset.subset_univ d)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [hwall j hj]
  have hrow (i : Fin m) (hi : i ∈ a) :
      (∏ k ∈ Finset.univ \ a,
        ((x i + if i ∈ f then 1 else 0) - (x k + if k ∈ f then 1 else 0) + theta) /
          ((x i + if i ∈ f then 1 else 0) - (x k + if k ∈ f then 1 else 0))) *
      (∏ j : Fin n, ((x i + if i ∈ f then 1 else 0) - y j - theta) /
        ((x i + if i ∈ f then 1 else 0) - y j)) =
      (∏ j ∈ d, hookGapFactor (1 - theta) (x i - x (e j))) *
        ((∏ k ∈ u, (x i - x k + theta) / (x i - x k)) *
          ∏ j ∈ Finset.univ \ d, (x i - y j - theta) / (x i - y j)) := by
    rw [hrowN i hi, hrowC i hi]
    have hc :
        (∏ j ∈ d, (x i - x (e j) - 1 + theta) / (x i - x (e j) - 1)) *
        (∏ j ∈ d, (x i - x (e j) - theta) / (x i - x (e j))) =
        ∏ j ∈ d, hookGapFactor (1 - theta) (x i - x (e j)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      exact forced_upper_pair_cancellation theta (x i - x (e j))
    calc
      _ = ((∏ j ∈ d, (x i - x (e j) - 1 + theta) / (x i - x (e j) - 1)) *
          (∏ j ∈ d, (x i - x (e j) - theta) / (x i - x (e j)))) *
        ((∏ k ∈ u, (x i - x k + theta) / (x i - x k)) *
          ∏ j ∈ Finset.univ \ d, (x i - y j - theta) / (x i - y j)) := by ring
      _ = _ := by rw [hc]
  dsimp only [restrictedUpperKernel, restrictedNodeSubsetWeight]
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i ∈ a, (∏ j ∈ d, hookGapFactor (1 - theta) (x i - x (e j))) *
        ((∏ k ∈ u, (x i - x k + theta) / (x i - x k)) *
          ∏ j ∈ Finset.univ \ d, (x i - y j - theta) / (x i - y j)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hrow i hi
    _ = _ := by simp only [Finset.prod_mul_distrib, u, f]

theorem forced_lower_pair_cancellation (theta q : ℝ) :
    ((q + 1 - theta) / (q + 1)) * ((q + theta) / q) = hookGapFactor (1 - theta) (q + 1) := by
  unfold hookGapFactor
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem restrictedLowerKernel_shift_forced {m n : ℕ}
    (x : Fin m → ℝ) (y : Fin n → ℝ) (e : Fin n ↪ Fin m)
    (d b : Finset (Fin n)) (theta : ℝ)
    (hdisj : Disjoint b d) (hwall : ∀ j ∈ d, y j = x (e j)) :
    restrictedLowerKernel theta x (fun j => y j - if j ∈ d then 1 else 0)
      Finset.univ Finset.univ b =
    (∏ k ∈ b, ∏ j ∈ d, hookGapFactor (1 - theta) (y k - y j + 1)) *
      restrictedLowerKernel theta x y (Finset.univ \ d.map e) (Finset.univ \ d) b := by
  let u := (Finset.univ \ d) \ b
  have hb (k : Fin n) (hk : k ∈ b) : k ∉ d := fun hd => (Finset.disjoint_left.mp hdisj) hk hd
  have hsplit : (Finset.univ : Finset (Fin n)) \ b = u ∪ d := by
    ext k
    by_cases hkd : k ∈ d
    · have hkb : k ∉ b := fun h => hb k h hkd
      simp [u, hkd, hkb]
    · simp [u, hkd]
  have hud : Disjoint u d := by
    apply Finset.disjoint_left.mpr
    intro k hk hd
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2 hd
  have hrowN (k : Fin n) (hk : k ∈ b) :
      (∏ l ∈ Finset.univ \ b,
        ((y k - if k ∈ d then 1 else 0) - (y l - if l ∈ d then 1 else 0) + -theta) /
          ((y k - if k ∈ d then 1 else 0) - (y l - if l ∈ d then 1 else 0))) =
      (∏ l ∈ u, (y k - y l + -theta) / (y k - y l)) *
        ∏ j ∈ d, (y k - y j + 1 - theta) / (y k - y j + 1) := by
    rw [hsplit, Finset.prod_union hud]
    congr 1
    · apply Finset.prod_congr rfl
      intro l hl
      have hld := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hl).1).2
      simp only [hb k hk, hld, ite_false, sub_zero]
    · apply Finset.prod_congr rfl
      intro j hj
      simp only [hb k hk, hj, ite_false, ite_true, sub_zero]
      congr 1 <;> ring
  have hrowC (k : Fin n) (hk : k ∈ b) :
      (∏ i : Fin m, (x i - (y k - if k ∈ d then 1 else 0) - theta) /
        (x i - (y k - if k ∈ d then 1 else 0))) =
      (∏ i ∈ Finset.univ \ d.map e, (x i - y k - theta) / (x i - y k)) *
        ∏ j ∈ d, (y k - y j + theta) / (y k - y j) := by
    simp only [hb k hk, ite_false, sub_zero]
    rw [← Finset.prod_sdiff (Finset.subset_univ (d.map e))]
    congr 1
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← hwall j hj]
    calc
      _ = (-(y k - y j + theta)) / (-(y k - y j)) := by congr 1 <;> ring
      _ = _ := neg_div_neg_eq _ _
  have hrow (k : Fin n) (hk : k ∈ b) :
      (∏ l ∈ Finset.univ \ b,
        ((y k - if k ∈ d then 1 else 0) - (y l - if l ∈ d then 1 else 0) + -theta) /
          ((y k - if k ∈ d then 1 else 0) - (y l - if l ∈ d then 1 else 0))) *
      (∏ i : Fin m, (x i - (y k - if k ∈ d then 1 else 0) - theta) /
        (x i - (y k - if k ∈ d then 1 else 0))) =
      (∏ j ∈ d, hookGapFactor (1 - theta) (y k - y j + 1)) *
        ((∏ l ∈ u, (y k - y l + -theta) / (y k - y l)) *
          ∏ i ∈ Finset.univ \ d.map e, (x i - y k - theta) / (x i - y k)) := by
    rw [hrowN k hk, hrowC k hk]
    have hc :
        (∏ j ∈ d, (y k - y j + 1 - theta) / (y k - y j + 1)) *
        (∏ j ∈ d, (y k - y j + theta) / (y k - y j)) =
        ∏ j ∈ d, hookGapFactor (1 - theta) (y k - y j + 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      exact forced_lower_pair_cancellation theta (y k - y j)
    calc
      _ = ((∏ j ∈ d, (y k - y j + 1 - theta) / (y k - y j + 1)) *
          (∏ j ∈ d, (y k - y j + theta) / (y k - y j))) *
        ((∏ l ∈ u, (y k - y l + -theta) / (y k - y l)) *
          ∏ i ∈ Finset.univ \ d.map e, (x i - y k - theta) / (x i - y k)) := by ring
      _ = _ := by rw [hc]
  dsimp only [restrictedLowerKernel, restrictedNodeSubsetWeight]
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ k ∈ b, (∏ j ∈ d, hookGapFactor (1 - theta) (y k - y j + 1)) *
        ((∏ l ∈ u, (y k - y l + -theta) / (y k - y l)) *
          ∏ i ∈ Finset.univ \ d.map e, (x i - y k - theta) / (x i - y k)) := by
      apply Finset.prod_congr rfl
      intro k hk
      exact hrow k hk
    _ = _ := by simp only [Finset.prod_mul_distrib, u]

end CBetaE

end
