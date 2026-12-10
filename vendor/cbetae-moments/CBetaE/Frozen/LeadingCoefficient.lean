/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Frozen.ContinuousArrayDensity

                                                                         

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

noncomputable def leadingCoefficient (k q : ℕ) (beta : ℝ) (hb : 0 < beta) : ℝ≥0∞ :=
  ∫⁻ x in region k q, arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x

end CBetaE.Continuous

end
