/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BranchingProductBounds
public import CBetaE.PatternWeights

/-! # Uniform regularised comparison for complete paired-pattern weights -/

@[expose] public section

namespace CBetaE

theorem finite_product_scaled_bounds {ι : Type*} [Fintype ι]
    (l u f g : ι → ℝ) (hl : ∀ i, 0 < l i) (hf : ∀ i, 0 < f i)
    (h : ∀ i, l i * f i ≤ g i ∧ g i ≤ u i * f i) :
    (∏ i, l i) * (∏ i, f i) ≤ ∏ i, g i ∧
      (∏ i, g i) ≤ (∏ i, u i) * (∏ i, f i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  constructor
  · exact Finset.prod_le_prod₀ (fun i _ => (mul_pos (hl i) (hf i)).le) (fun i _ => (h i).1)
  · exact Finset.prod_le_prod₀
      (fun i _ => le_trans (mul_pos (hl i) (hf i)).le (h i).1) (fun i _ => (h i).2)

namespace PairedPattern

noncomputable def regularisedWeight {N m : ℕ} (a : PairedPattern N m) (delta : ℝ) : ℝ :=
  (∏ r : Fin m, regularisedBranchingProduct delta
    (a.left.row r.val (by omega)) (a.left.row (r.val + 1) r.isLt)) *
  (∏ r : Fin m, regularisedBranchingProduct delta
    (a.right.row (r.val + 1) r.isLt) (edgeExtension N (a.right.row r.val (by omega))))

theorem regularisedWeight_pos {N m : ℕ} (a : PairedPattern N m) (delta : ℝ) :
    0 < a.regularisedWeight delta :=
  mul_pos (Finset.prod_pos fun _ _ => regularisedBranchingProduct_pos _ _ _)
    (Finset.prod_pos fun _ _ => regularisedBranchingProduct_pos _ _ _)

end PairedPattern

/-- Uniform comparison for the full weight. Both constants precede the cap N and
the paired pattern; weak inequalities and all collisions are included. -/
theorem pairedWeight_regularised_bounds {delta : ℝ} (hd : 0 < delta) (m : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∃ U : ℝ, 0 < U ∧ ∀ N : ℕ, ∀ a : PairedPattern N m,
      L * a.regularisedWeight delta ≤ a.weight delta ∧
      a.weight delta ≤ U * a.regularisedWeight delta := by
  choose l hl u hu hbound using branchingProduct_regularised_bounds hd
  let lL := ∏ r : Fin m, l r.val
  let lR := ∏ r : Fin m, l (r.val + 1)
  let uL := ∏ r : Fin m, u r.val
  let uR := ∏ r : Fin m, u (r.val + 1)
  have hlL : 0 < lL := Finset.prod_pos fun r _ => hl r.val
  have hlR : 0 < lR := Finset.prod_pos fun r _ => hl (r.val + 1)
  have huL : 0 < uL := Finset.prod_pos fun r _ => hu r.val
  have huR : 0 < uR := Finset.prod_pos fun r _ => hu (r.val + 1)
  refine ⟨lL * lR, mul_pos hlL hlR, uL * uR, mul_pos huL huR, fun N a => ?_⟩
  let fL : Fin m → ℝ := fun r => regularisedBranchingProduct delta
    (a.left.row r.val (by omega)) (a.left.row (r.val + 1) r.isLt)
  let fR : Fin m → ℝ := fun r => regularisedBranchingProduct delta
    (a.right.row (r.val + 1) r.isLt) (edgeExtension N (a.right.row r.val (by omega)))
  let gL : Fin m → ℝ := fun r => branchingProduct delta
    (a.left.row r.val (by omega)) (a.left.row (r.val + 1) r.isLt)
  let gR : Fin m → ℝ := fun r => branchingProduct delta
    (a.right.row (r.val + 1) r.isLt) (edgeExtension N (a.right.row r.val (by omega)))
  have hfL (r : Fin m) : 0 < fL r := regularisedBranchingProduct_pos _ _ _
  have hfR (r : Fin m) : 0 < fR r := regularisedBranchingProduct_pos _ _ _
  have hgL (r : Fin m) : 0 < gL r :=
    branchingProduct_pos hd (a.left.antitone_row _ _) (a.left.interlaces _ _)
  have hgR (r : Fin m) : 0 < gR r :=
    branchingProduct_pos hd (a.right.antitone_row _ _)
      (interlaces_edgeExtension (a.right.interlaces _ _) (a.right_le _ _))
  have hL := finite_product_scaled_bounds (fun r : Fin m => l r.val) (fun r => u r.val)
    fL gL (fun r => hl r.val) hfL (fun r =>
      hbound r.val _ _ (a.left.antitone_row _ _) (a.left.interlaces _ _))
  have hR := finite_product_scaled_bounds (fun r : Fin m => l (r.val + 1))
    (fun r => u (r.val + 1)) fR gR (fun r => hl (r.val + 1)) hfR (fun r =>
      hbound (r.val + 1) _ _ (a.right.antitone_row _ _)
        (interlaces_edgeExtension (a.right.interlaces _ _) (a.right_le _ _)))
  change (lL * lR) * ((∏ r, fL r) * (∏ r, fR r)) ≤
      (∏ r, gL r) * (∏ r, gR r) ∧
    (∏ r, gL r) * (∏ r, gR r) ≤ (uL * uR) * ((∏ r, fL r) * (∏ r, fR r))
  constructor
  · calc
      _ = (lL * ∏ r, fL r) * (lR * ∏ r, fR r) := by ring
      _ ≤ _ := mul_le_mul hL.1 hR.1
        (mul_pos hlR (Finset.prod_pos fun r _ => hfR r)).le
        (Finset.prod_pos fun r _ => hgL r).le
  · calc
      _ ≤ (uL * ∏ r, fL r) * (uR * ∏ r, fR r) :=
        mul_le_mul hL.2 hR.2 (Finset.prod_pos fun r _ => hgR r).le
          (mul_pos huL (Finset.prod_pos fun r _ => hfL r)).le
      _ = _ := by ring

end CBetaE

end
