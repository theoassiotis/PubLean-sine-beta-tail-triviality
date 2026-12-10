/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSubsetKernelCoefficients
public import Mathlib.Data.Finset.Sort

/-! # Coupled subset kernels on arbitrary retained node sets

Deleting paired wall nodes preserves the difference of the two ranks.
The literal restricted products retain the original spectral coordinates.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem powerset_map_embedding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (s : Finset α) :
    (s.map e).powerset = s.powerset.map (Finset.mapEmbedding e).toEmbedding := by
  simp only [Finset.map_eq_image, Finset.powerset_image]
  apply Finset.image_congr
  intro a _
  change a.image e = a.map e
  rw [Finset.map_eq_image]

noncomputable def restrictedNodeSubsetWeight {F : Type*} [Field F] {m : ℕ}
    (theta : F) (x : Fin m → F) (i s : Finset (Fin m)) : F :=
  ∏ a ∈ s, ∏ b ∈ i \ s, (x a - x b + theta) / (x a - x b)

noncomputable def restrictedUpperKernel {F : Type*} [Field F] {m n : ℕ}
    (theta : F) (x : Fin m → F) (y : Fin n → F)
    (i : Finset (Fin m)) (j : Finset (Fin n)) (s : Finset (Fin m)) : F :=
  restrictedNodeSubsetWeight theta x i s *
    ∏ a ∈ s, ∏ b ∈ j, (x a - y b - theta) / (x a - y b)

noncomputable def restrictedLowerKernel {F : Type*} [Field F] {m n : ℕ}
    (theta : F) (x : Fin m → F) (y : Fin n → F)
    (i : Finset (Fin m)) (j : Finset (Fin n)) (s : Finset (Fin n)) : F :=
  restrictedNodeSubsetWeight (-theta) y j s *
    ∏ b ∈ s, ∏ a ∈ i, (x a - y b - theta) / (x a - y b)

theorem restrictedUpperKernel_map {F : Type*} [Field F] {m n a b : ℕ}
    (theta : F) (x : Fin m → F) (y : Fin n → F)
    (e : Fin a ↪ Fin m) (f : Fin b ↪ Fin n) (s : Finset (Fin a)) :
    restrictedUpperKernel theta x y (Finset.univ.map e) (Finset.univ.map f) (s.map e) =
      nodeSubsetWeight theta (fun k => x (e k)) s *
        ∏ k ∈ s, ∏ l : Fin b, (x (e k) - y (f l) - theta) / (x (e k) - y (f l)) := by
  simp only [restrictedUpperKernel, restrictedNodeSubsetWeight, ← Finset.map_sdiff,
    Finset.prod_map, nodeSubsetWeight]

theorem restrictedLowerKernel_map {F : Type*} [Field F] {m n a b : ℕ}
    (theta : F) (x : Fin m → F) (y : Fin n → F)
    (e : Fin a ↪ Fin m) (f : Fin b ↪ Fin n) (s : Finset (Fin b)) :
    restrictedLowerKernel theta x y (Finset.univ.map e) (Finset.univ.map f) (s.map f) =
      nodeSubsetWeight (-theta) (fun k => y (f k)) s *
        ∏ k ∈ s, ∏ l : Fin a, (x (e l) - y (f k) - theta) / (x (e l) - y (f k)) := by
  simp only [restrictedLowerKernel, restrictedNodeSubsetWeight, ← Finset.map_sdiff,
    Finset.prod_map, nodeSubsetWeight]

theorem restricted_kernel_generating {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (i : Finset (Fin m)) (j : Finset (Fin n)) (theta t : ℝ)
    (hcard : i.card = j.card + 1)
    (hx : ∀ a ∈ i, ∀ b ∈ i, x a = x b → a = b)
    (hy : ∀ a ∈ j, ∀ b ∈ j, y a = y b → a = b)
    (hxy : ∀ a ∈ i, ∀ b ∈ j, x a ≠ y b) :
    (∑ s ∈ i.powerset, t ^ s.card * restrictedUpperKernel theta x y i j s) =
      (1 + t) * ∑ s ∈ j.powerset, t ^ s.card * restrictedLowerKernel theta x y i j s := by
  let e : Fin (j.card + 1) ↪ Fin m := (i.orderEmbOfFin hcard).toEmbedding
  let f : Fin j.card ↪ Fin n := (j.orderEmbOfFin rfl).toEmbedding
  have he : Finset.univ.map e = i := i.map_orderEmbOfFin_univ hcard
  have hf : Finset.univ.map f = j := j.map_orderEmbOfFin_univ rfl
  have hxe : Function.Injective (fun k => x (e k)) := by
    intro a b hab
    apply e.injective
    exact hx _ (i.orderEmbOfFin_mem hcard a) _ (i.orderEmbOfFin_mem hcard b) hab
  have hyf : Function.Injective (fun k => y (f k)) := by
    intro a b hab
    apply f.injective
    exact hy _ (j.orderEmbOfFin_mem rfl a) _ (j.orderEmbOfFin_mem rfl b) hab
  have hcross : ∀ a b, x (e a) ≠ y (f b) := fun a b =>
    hxy _ (i.orderEmbOfFin_mem hcard a) _ (j.orderEmbOfFin_mem rfl b)
  have h := pieri_subset_kernel_generating (fun k => x (e k)) (fun k => y (f k)) theta t hxe hyf hcross
  have hmapped :
      (∑ s ∈ (Finset.univ.map e).powerset, t ^ s.card *
        restrictedUpperKernel theta x y (Finset.univ.map e) (Finset.univ.map f) s) =
      (1 + t) * ∑ s ∈ (Finset.univ.map f).powerset, t ^ s.card *
        restrictedLowerKernel theta x y (Finset.univ.map e) (Finset.univ.map f) s := by
    rw [powerset_map_embedding, powerset_map_embedding, Finset.sum_map, Finset.sum_map]
    change (∑ s ∈ (Finset.univ : Finset (Fin (j.card + 1))).powerset, t ^ (s.map e).card *
        restrictedUpperKernel theta x y (Finset.univ.map e) (Finset.univ.map f) (s.map e)) =
      (1 + t) * ∑ s ∈ (Finset.univ : Finset (Fin j.card)).powerset, t ^ (s.map f).card *
        restrictedLowerKernel theta x y (Finset.univ.map e) (Finset.univ.map f) (s.map f)
    simp_rw [Finset.card_map, restrictedUpperKernel_map, restrictedLowerKernel_map]
    simpa only [Finset.powerset_univ, mul_assoc] using h
  simpa only [he, hf] using hmapped

end CBetaE

end
