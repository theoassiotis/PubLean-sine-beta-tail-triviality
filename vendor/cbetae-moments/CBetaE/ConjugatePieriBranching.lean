/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ConjugateStripBlocks

/-! # The conjugate reciprocal-parameter Pieri/branching coefficient identity

The actual vertical-strip hook product equals the original Pochhammer
branching product on the conjugate interlacing pair at reciprocal parameter.
No polynomial duality or Cauchy identity is a hypothesis.
-/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

/-- Exact coefficient matching needed in finite dual Cauchy. -/
theorem stripHookProduct_eq_branchingProduct_conjugate {n m : ℕ} {delta : ℝ}
    (hd : 0 < delta) (top : Signature n) (s : Finset (Fin n)) (hs : top.CanRaiseSet s)
    (hw : ∀ i, top.val i ≤ m) :
    stripHookProduct delta top s =
      branchingProduct delta⁻¹ (top.conjugateIn m hw).val
        ((top.raiseSet s hs).conjugateIn (m + 1) (top.raiseSet_width s hs hw)).val := by
  let raised := top.raiseSet s hs
  let f : ℕ → ℕ → ℝ := fun i j => if i ≤ j then
    branchFactor delta⁻¹ (raised.diagram.colLen i) (top.diagram.colLen i)
      (top.diagram.colLen j) (raised.diagram.colLen (j + 1)) (j - i) else 1
  have hbranch : branchingProduct delta⁻¹ (top.conjugateIn m hw).val
        (raised.conjugateIn (m + 1) (top.raiseSet_width s hs hw)).val =
      ∏ i ∈ range m, ∏ j ∈ range m, f i j := by
    change (∏ i : Fin m, ∏ j : Fin m, f i.val j.val) = _
    simp_rw [Fin.prod_univ_eq_prod_range]
    exact Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range m, f i j) m
  rw [hbranch, stripHookProduct_eq_partBlocks delta top s hs hw]
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  dsimp only [f]
  by_cases hij : i ≤ j
  · rw [ite_eq_left hij, ite_eq_left hij, strip_partBlock_eq_hookRectangle]
    exact (branchFactor_eq_hookRectangle hd _ _ _ _ _
      (top.colLen_le_raiseSet s hs i) (top.diagram.colLen_anti i j hij)
      (top.colLen_raiseSet_succ_le s hs j)).symm
  · simp only [hij, ite_false]

/-- The equality also holds for the source's domain-restricted branching weight. -/
theorem stripHookProduct_eq_branchingWeight_conjugate {n m : ℕ} {delta : ℝ}
    (hd : 0 < delta) (top : Signature n) (s : Finset (Fin n)) (hs : top.CanRaiseSet s)
    (hw : ∀ i, top.val i ≤ m) :
    stripHookProduct delta top s =
      branchingWeight delta⁻¹ (inv_pos.mpr hd) (top.conjugateIn m hw)
        ((top.raiseSet s hs).conjugateIn (m + 1) (top.raiseSet_width s hs hw))
        (top.interlaces_conjugate_raiseSet s hs hw) :=
  stripHookProduct_eq_branchingProduct_conjugate hd top s hs hw

end CBetaE

end
