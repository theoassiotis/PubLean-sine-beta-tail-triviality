/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MomentConstraints

                                           

@[expose] public section

namespace CBetaE

/-- Lemma 2.6: the full equivalence, including every row-sum constraint. -/
def momentPatternEquiv (N k q : ℕ) : JPattern N k q ≃ IPattern N k q :=
  (rectangularEquivPaired N (k * q)).subtypeEquiv fun a => by
    have h := a.toPaired.constraints_iff (k := k) (q := q)
    rw [a.toPaired_toRectangular] at h
    exact h

end CBetaE

end
