/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FiniteExceptionalIntegration
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Actual circle chord powers and their derivatives off collisions -/

@[expose] public section

open scoped Classical RealInnerProductSpace

namespace CBetaE

noncomputable def circleChordWeight (delta : ℝ) (a : ℂ) (t : ℝ) : ℝ :=
  ‖unitPoint (t : Angle) - a‖ ^ (2 * delta)

theorem circleChordWeight_eq_norm_sq_rpow (delta : ℝ) (a : ℂ) (t : ℝ) :
    circleChordWeight delta a t = (‖unitPoint (t : Angle) - a‖ ^ 2) ^ delta := by
  exact Real.rpow_natCast_mul (norm_nonneg _) 2 delta

theorem continuous_circleChordWeight {delta : ℝ} (hd : 0 < delta) (a : ℂ) :
    Continuous (circleChordWeight delta a) := by
  have hc : Continuous (fun t : ℝ => unitPoint (t : Angle)) :=
    continuous_unitPoint.comp (AddCircle.continuous_mk' (1 : ℝ))
  exact (hc.sub continuous_const).norm.rpow_const (fun _ => Or.inr (by positivity))

theorem circleChordWeight_pos {delta : ℝ} (a : ℂ) (t : ℝ) (ha : unitPoint (t : Angle) ≠ a) :
    0 < circleChordWeight delta a t :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ha)) _

theorem circleChordWeight_eq_zero_iff {delta : ℝ} (hd : 0 < delta) (a : ℂ) (t : ℝ) :
    circleChordWeight delta a t = 0 ↔ unitPoint (t : Angle) = a := by
  constructor
  · intro hz
    by_contra hne
    have hp := circleChordWeight_pos (delta := delta) a t hne
    rw [hz] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  · intro he
    simp only [circleChordWeight, he, sub_self, norm_zero, Real.zero_rpow (by positivity : 2 * delta ≠ 0)]

/-- This off-collision derivative is valid for every real exponent delta;
the positive-parameter restriction is needed later for endpoint control. -/
theorem hasDerivAt_circleChordWeight (delta : ℝ) (a : ℂ) (x : ℝ)
    (ha : unitPoint (x : Angle) ≠ a) :
    HasDerivAt (circleChordWeight delta a)
      ((2 * ⟪unitPoint (x : Angle) - a, (2 * (Real.pi : ℂ) * Complex.I) * unitPoint (x : Angle)⟫) *
        delta * (‖unitPoint (x : Angle) - a‖ ^ 2) ^ (delta - 1)) x := by
  have hf := (hasDerivAt_unitPoint_coe x).sub_const a
  have hs := hf.norm_sq
  have hn : ‖unitPoint (x : Angle) - a‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha))
  have he := hs.rpow_const (p := delta) (Or.inl hn)
  convert he using 1
  funext t
  exact circleChordWeight_eq_norm_sq_rpow delta a t

end CBetaE

end
