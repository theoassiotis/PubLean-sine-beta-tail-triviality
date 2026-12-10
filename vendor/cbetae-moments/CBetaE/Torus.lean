/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Normalised angular integration

Angles use turns, so `Angle = R/Z` and the unit-circle point is `exp(2*pi*i*t)`.
Haar measure is explicitly normalised to mass one.
-/

@[expose] public section

namespace CBetaE

open MeasureTheory

/-- Angles measured in turns. -/
abbrev Angle := AddCircle (1 : ℝ)

instance anglePeriodPos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Normalised angular Haar measure. -/
noncomputable def angleMeasure : Measure Angle := AddCircle.haarAddCircle

instance : angleMeasure.IsAddRightInvariant := inferInstanceAs
  ((@AddCircle.haarAddCircle 1 anglePeriodPos).IsAddRightInvariant)

instance : IsProbabilityMeasure angleMeasure := inferInstanceAs
  (IsProbabilityMeasure (@AddCircle.haarAddCircle 1 anglePeriodPos))

/-- Product probability measure on finitely many angles. -/
noncomputable def torusMeasure (n : ℕ) : Measure (Fin n → Angle) :=
  Measure.pi fun _ => angleMeasure

instance (n : ℕ) : IsProbabilityMeasure (torusMeasure n) := inferInstanceAs
  (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => angleMeasure)))

/-- The complex unit-circle coordinate corresponding to an angle. -/
noncomputable def unitPoint (t : Angle) : ℂ := fourier 1 t

theorem continuous_unitPoint : Continuous unitPoint := (fourier 1).continuous

@[simp]
theorem norm_unitPoint (t : Angle) : ‖unitPoint t‖ = 1 := Circle.norm_coe _

/-- Orthogonality of integer exponential modes against normalised angular measure. -/
theorem integral_fourier_mode (n : ℤ) :
    (∫ t : Angle, fourier n t ∂angleMeasure) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [fourier_zero, integral_const, probReal_univ, one_smul, ite_true]
  · rw [ite_eq_right hn]
    exact integral_eq_zero_of_add_right_eq_neg (μ := angleMeasure)
      (fourier_add_half_inv_index hn zero_lt_one)

/-- A Fourier monomial on the product torus. -/
noncomputable def torusCharacter {n : ℕ} (freq : Fin n → ℤ) (t : Fin n → Angle) : ℂ :=
  ∏ j, fourier (freq j) (t j)

theorem continuous_torusCharacter {n : ℕ} (freq : Fin n → ℤ) :
    Continuous (torusCharacter freq) := by
  unfold torusCharacter
  fun_prop

/-- Multivariate Fourier projection detects precisely the zero frequency vector. -/
theorem integral_torusCharacter {n : ℕ} (freq : Fin n → ℤ) :
    (∫ t, torusCharacter freq t ∂torusMeasure n) = if freq = 0 then 1 else 0 := by
  classical
  unfold torusCharacter torusMeasure
  rw [integral_fintype_prod_eq_prod]
  simp only [integral_fourier_mode]
  by_cases hf : freq = 0
  · subst freq
    simp only [Pi.zero_apply, ite_true, Finset.prod_const_one]
  · have he : ∃ j, freq j ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (funext h)
    obtain ⟨j, hj⟩ := he
    rw [ite_eq_right hf]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right hj

end CBetaE

end
