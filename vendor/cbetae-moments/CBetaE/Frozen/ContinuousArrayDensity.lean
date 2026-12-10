/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Frozen.ContinuousBranchingDensity

                                                                         

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

noncomputable def arrayDensity (k q : ℕ) (delta : ℝ) (hd : 0 < delta) (x : FreeIndex k q → ℝ) : ℝ≥0∞ :=
  (∏ r : Fin (k * q), branchingDensity delta hd
    (leftRow (restore x) r.val (by omega)) (leftRow (restore x) (r.val + 1) r.isLt)) *
  (∏ r : Fin (k * q), branchingDensity delta hd
    (rightRow (restore x) (r.val + 1) r.isLt)
    (edgeExtension (rightRow (restore x) r.val (by omega))))

end CBetaE.Continuous

end
