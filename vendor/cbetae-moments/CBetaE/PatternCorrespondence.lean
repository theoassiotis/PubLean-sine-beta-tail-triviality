/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Frozen.MomentPatternEquiv

                                                         

@[expose] public section

namespace CBetaE

/-- The forward map keeps the lower rows exactly as in the source formula. -/
theorem momentPatternEquiv_left {N k q : ℕ} (a : JPattern N k q)
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    (momentPatternEquiv N k q a).val.left.row r hr i =
      a.val.row r (by omega) i := rfl

/-- The forward map extracts the stated free coordinate window on the upper side. -/
theorem momentPatternEquiv_right {N k q : ℕ} (a : JPattern N k q)
    (r : ℕ) (hr : r ≤ k * q) (i : Fin r) :
    (momentPatternEquiv N k q a).val.right.row r hr i =
      a.val.entry (2 * (k * q) - r) (i.val + (k * q - r)) (by omega) (by omega) := rfl

end CBetaE

end
