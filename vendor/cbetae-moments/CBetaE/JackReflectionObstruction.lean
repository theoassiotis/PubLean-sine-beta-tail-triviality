/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TwoVariableJackWeights
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Why ordinary row reflection is not a termwise symmetry proof in higher rank

The two intermediate rows below are reflections in the usual interlacing
intervals. Both are valid, but their products of source weights are unequal.
This does not refute the symmetry of the complete branching sum.
-/

@[expose] public section

namespace CBetaE

/-- Both the original and reflected rows satisfy every required interlacing inequality. -/
theorem reflectionExample_interlaces :
    Interlaces ![3, 2] ![5, 3, 1] ∧ Interlaces ![3] ![3, 2] ∧
    Interlaces ![5, 2] ![5, 3, 1] ∧ Interlaces ![3] ![5, 2] := by
  unfold Interlaces
  decide

theorem reflectionExample_weight :
    branchingProduct (2 / 3) ![3, 2] ![5, 3, 1] * branchingProduct (2 / 3) ![3] ![3, 2] =
      (49 / 65 : ℝ) := by
  norm_num [branchingProduct, Fin.prod_univ_two, Fin.prod_univ_one, branchFactor,
    rising_eq_prod, Finset.prod_range_succ]

theorem reflectionExample_reflected_weight :
    branchingProduct (2 / 3) ![5, 2] ![5, 3, 1] * branchingProduct (2 / 3) ![3] ![5, 2] =
      (3 / 5 : ℝ) := by
  norm_num [branchingProduct, Fin.prod_univ_two, Fin.prod_univ_one, branchFactor,
    rising_eq_prod, Finset.prod_range_succ]

/-- Valid interlacing does not make this candidate termwise reflection preserve weight. -/
theorem reflectionExample_weight_ne :
    branchingProduct (2 / 3) ![3, 2] ![5, 3, 1] * branchingProduct (2 / 3) ![3] ![3, 2] ≠
      branchingProduct (2 / 3) ![5, 2] ![5, 3, 1] * branchingProduct (2 / 3) ![3] ![5, 2] := by
  rw [reflectionExample_weight, reflectionExample_reflected_weight]
  norm_num

end CBetaE

end
