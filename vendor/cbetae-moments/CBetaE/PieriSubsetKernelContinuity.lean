/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriSubsetKernel
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FunProp

/-! # Removal of the extra shifted-node separation in the subset kernel

A common translation of the upper nodes avoids finitely many cross-node
collisions. The actual rational products are continuous at zero translation
whenever the original nodes are separated. Thus shifted collisions introduce
no additional hypothesis in the real subset generating identity.
-/

@[expose] public section

open Finset
open scoped Topology Classical

namespace CBetaE

theorem eq_at_of_finite_exceptions (s : Finset ℝ) {f g : ℝ → ℝ} (a : ℝ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (heq : ∀ z, z ∉ s → f z = g z) : f a = g a := by
  have hdense : Dense ((Set.univ : Set ℝ) \ (s : Set ℝ)) := dense_univ.sdiff_finset s
  apply sub_eq_zero.mp
  apply (hf.sub hg).continuousWithinAt.eq_const_of_mem_closure (hdense a)
  intro z hz
  exact sub_eq_zero.mpr (heq z hz.2)

theorem nodeSubsetWeight_translate {F : Type*} [Field F] {n : ℕ}
    (theta : F) (x : Fin n → F) (s : Finset (Fin n)) (c : F) :
    nodeSubsetWeight theta (fun i => x i + c) s = nodeSubsetWeight theta x s := by
  simp only [nodeSubsetWeight, add_sub_add_right_eq_sub]

theorem pieri_subset_kernel_generating {n : ℕ}
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) (theta t : ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) :
    (∑ s : Finset (Fin (n + 1)), t ^ s.card * nodeSubsetWeight theta x s *
      ∏ i ∈ s, ∏ j, (x i - y j - theta) / (x i - y j)) =
    (1 + t) * ∑ s : Finset (Fin n), t ^ s.card * nodeSubsetWeight (-theta) y s *
      ∏ j ∈ s, ∏ i, (x i - y j - theta) / (x i - y j) := by
  let f : ℝ → ℝ := fun e =>
    ∑ s : Finset (Fin (n + 1)), t ^ s.card * nodeSubsetWeight theta x s *
      ∏ i ∈ s, ∏ j, (x i + e - y j - theta) / (x i + e - y j)
  let g : ℝ → ℝ := fun e =>
    (1 + t) * ∑ s : Finset (Fin n), t ^ s.card * nodeSubsetWeight (-theta) y s *
      ∏ j ∈ s, ∏ i, (x i + e - y j - theta) / (x i + e - y j)
  have hrat (i : Fin (n + 1)) (j : Fin n) : ContinuousAt
      (fun e : ℝ => (x i + e - y j - theta) / (x i + e - y j)) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa only [add_zero] using sub_ne_zero.mpr (hxy i j)
  have hf : ContinuousAt f 0 := by
    apply tendsto_finsetSum
    intro s _
    apply ContinuousAt.mul continuousAt_const
    apply tendsto_finsetProd
    intro i _
    apply tendsto_finsetProd
    intro j _
    exact hrat i j
  have hg : ContinuousAt g 0 := by
    apply ContinuousAt.mul continuousAt_const
    apply tendsto_finsetSum
    intro s _
    apply ContinuousAt.mul continuousAt_const
    apply tendsto_finsetProd
    intro j _
    apply tendsto_finsetProd
    intro i _
    exact hrat i j
  let bad : Finset ℝ :=
    Finset.univ.image (fun p : Fin (n + 1) × Fin n => y p.2 - x p.1) ∪
      Finset.univ.image (fun p : Fin (n + 1) × Fin n => y p.2 + theta - x p.1)
  have heq : ∀ e, e ∉ bad → f e = g e := by
    intro e he
    have hxe : Function.Injective (fun i => x i + e) := fun i j h => hx (add_right_cancel h)
    have hcross : ∀ i j, x i + e ≠ y j := by
      intro i j h
      apply he
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by dsimp; linarith⟩
    have hcrossshift : ∀ i j, x i + e ≠ y j + theta := by
      intro i j h
      apply he
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by dsimp; linarith⟩
    have h := pieri_subset_kernel_generating_generic (fun i => x i + e) y theta t hxe hy hcross hcrossshift
    simpa only [nodeSubsetWeight_translate] using h
  have h := eq_at_of_finite_exceptions bad 0 hf hg heq
  simpa only [f, g, add_zero] using h

end CBetaE

end
