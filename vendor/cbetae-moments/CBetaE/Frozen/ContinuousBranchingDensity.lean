/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ContinuousSourceDomain
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

                                                                         

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

noncomputable def branchingDensity {n : ℕ} (delta : ℝ) (_hd : 0 < delta)
    (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.Gamma delta) ^ n)⁻¹ *
    (∏ i : Fin (n + 1), ∏ j : Fin n,
      (ENNReal.ofReal |z i - y j|) ^ (delta - 1)) *
    (∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
      if i < j then (ENNReal.ofReal (z i - z j)) ^ (1 - delta) else 1) *
    (∏ i : Fin n, ∏ j : Fin n,
      if i < j then (ENNReal.ofReal (y i - y j)) ^ (1 - delta) else 1)

end CBetaE.Continuous

end
