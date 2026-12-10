/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.WeightIdentity

                                           

@[expose] public section

namespace CBetaE

/-- Lemma 2.7 in the paper's `beta`, `k`, `q` parameters and on its constrained arrays. -/
theorem moment_weight_identity {N k q : ℕ} (a : JPattern N k q)
    {beta : ℝ} (hb : 0 < beta) (i : ℕ) (hi : i < k * q) :
    branchingProduct (2 / beta) (a.val.row (2 * (k * q) - i - 1) (by omega))
      (a.val.row (2 * (k * q) - i - 1 + 1) (by omega)) =
    branchingProduct (2 / beta) ((momentPatternEquiv N k q a).val.right.row (i + 1) hi)
      (edgeExtension N ((momentPatternEquiv N k q a).val.right.row i (by omega))) :=
  a.val.upper_branching_product (div_pos (by norm_num) hb) i hi

end CBetaE

end
