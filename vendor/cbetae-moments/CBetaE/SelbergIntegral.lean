/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergRecursion
public import CBetaE.SelbergConstant

/-! # The ordered Selberg integral for arbitrary positive parameters -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

/-- Selberg's product, proved from the two Dixon-Anderson orders. The result
simultaneously establishes finiteness; no Selberg hypothesis is retained. -/
theorem orderedSelbergIntegral_eq (n : ℕ) :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      orderedSelbergIntegral n a b c = ENNReal.ofReal (selbergConstant n a b c) := by
  induction n with
  | zero =>
    intro a b c _ha _hb _hc
    have he : orderedUnitRegion 0 = Set.univ := by
      ext x
      simp [orderedUnitRegion, StrictAnti]
    simp only [orderedSelbergIntegral, he]
    simp [selbergKernel, selbergEndpointProduct, absoluteVandermonde,
      selbergConstant_zero, volume_pi]
  | succ n ih =>
    intro a b c ha hb hc
    have hR : 0 < Real.Gamma a * Real.Gamma b * Real.Gamma ((n + 1 : ℕ) * c) /
        (Real.Gamma c * Real.Gamma (a + b + (n : ℝ) * c)) :=
      div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
        (Real.Gamma_pos_of_pos (by positivity)))
        (mul_pos (Real.Gamma_pos_of_pos hc) (Real.Gamma_pos_of_pos (by positivity)))
    rw [orderedSelbergIntegral_succ n ha hb hc, ih (a + c) (b + c) c (add_pos ha hc) (add_pos hb hc) hc,
      ← ENNReal.ofReal_mul hR.le, selbergConstant_succ]

/-- The positive-parameter ordered Selberg integral is finite. -/
theorem orderedSelbergIntegral_lt_top (n : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    orderedSelbergIntegral n a b c < ⊤ := by
  rw [orderedSelbergIntegral_eq n a b c ha hb hc]
  exact ENNReal.ofReal_lt_top

theorem orderedSelbergIntegral_pos (n : ℕ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < orderedSelbergIntegral n a b c := by
  rw [orderedSelbergIntegral_eq n a b c ha hb hc]
  exact ENNReal.ofReal_pos.mpr (selbergConstant_pos n ha hb hc)

end CBetaE

end
