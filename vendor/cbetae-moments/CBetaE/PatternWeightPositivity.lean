/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternWeights

/-! # Positivity of the complete paired weight -/

@[expose] public section

namespace CBetaE.PairedPattern

theorem weight_pos {N m : ℕ} (a : PairedPattern N m) {delta : ℝ} (hd : 0 < delta) :
    0 < a.weight delta := by
  apply mul_pos (a.left.weight_pos hd)
  apply Finset.prod_pos
  intro r _
  exact branchingProduct_pos hd (a.right.antitone_row _ _)
    (interlaces_edgeExtension (a.right.interlaces _ _) (a.right_le _ _))

end CBetaE.PairedPattern

end
