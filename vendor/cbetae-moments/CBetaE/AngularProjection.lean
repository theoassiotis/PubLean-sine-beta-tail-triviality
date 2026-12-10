/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PatternFrequencies
public import CBetaE.Torus

/-!
# Fourier projection of the rectangular branching sum

This is the angular coefficient extraction in Proposition 2.4. The finite
Fourier series is an explicitly defined helper; it is not defined to be a CbetaE
expectation. Its identification with that expectation remains a separate input.
-/

@[expose] public section

namespace CBetaE

open MeasureTheory

/-- The explicit Fourier series obtained by grouping the Jack branching monomials. -/
noncomputable def rectangularFourierSeries (N k q : ℕ) (delta : ℝ)
    (t : Fin k → Angle) : ℂ :=
  ∑ a : RectangularPattern N (k * q),
    (a.toGTPattern.weight delta : ℂ) * torusCharacter a.blockFrequency t

/-- Fourier orthogonality imposes every row-sum constraint. -/
theorem integral_rectangularFourierSeries (N k q : ℕ) (delta : ℝ) :
    (∫ t, rectangularFourierSeries N k q delta t ∂torusMeasure k) =
      ∑ a : JPattern N k q, (a.val.toGTPattern.weight delta : ℂ) := by
  classical
  unfold rectangularFourierSeries
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_torusCharacter]
    have hs : (∑ a : RectangularPattern N (k * q),
        (a.toGTPattern.weight delta : ℂ) * if a.blockFrequency = 0 then 1 else 0) =
        ∑ a : RectangularPattern N (k * q),
          if JConstraints a then (a.toGTPattern.weight delta : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hc : JConstraints a
      · have hf := a.blockFrequency_eq_zero_iff.mpr hc
        simp only [ite_eq_left hf, ite_eq_left hc, mul_one]
      · have hf : a.blockFrequency ≠ 0 := fun hf => hc (a.blockFrequency_eq_zero_iff.mp hf)
        simp only [ite_eq_right hf, ite_eq_right hc, mul_zero]
    rw [hs]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun a => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
  · intro a _
    exact ((continuous_const.mul (continuous_torusCharacter a.blockFrequency)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The entire finite combinatorial part of Proposition 2.8 after angular projection. -/
theorem integral_rectangularFourierSeries_eq_paired (N k q : ℕ)
    {delta : ℝ} (hd : 0 < delta) :
    (∫ t, rectangularFourierSeries N k q delta t ∂torusMeasure k) =
      ∑ b : IPattern N k q, (b.val.weight delta : ℂ) := by
  rw [integral_rectangularFourierSeries]
  apply Fintype.sum_equiv (momentPatternEquiv N k q)
  intro a
  exact congrArg Complex.ofReal (rectangular_weight_eq_paired a.val hd)

end CBetaE

end
