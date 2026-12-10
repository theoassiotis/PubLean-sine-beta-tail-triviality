/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BoundaryCoefficientMass
public import CBetaE.InteriorCutoff

/-! # Real integrals of the finite coefficient and cutoff remainder -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem integrableOn_coefficient_density {k q : ℕ} {beta : ℝ} (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    IntegrableOn (fun x => (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x).toReal)
      (region k q) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_arrayDensity k q _ _).aemeasurable hfin.ne

theorem integral_coefficient_density {k q : ℕ} {beta : ℝ} (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) :
    (∫ x in region k q, (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x).toReal) =
      (leadingCoefficient k q beta hb).toReal :=
  integral_toReal (measurable_arrayDensity k q _ _).aemeasurable
    (ae_lt_top (measurable_arrayDensity k q _ _) hfin.ne)

theorem integral_boundary_density {k q : ℕ} {beta : ℝ} (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) (eta : ℝ) :
    (∫ x in boundaryLayer k q eta,
      (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x).toReal) =
      (coefficientMeasure k q beta hb (boundaryLayer k q eta)).toReal := by
  rw [coefficientMeasure_boundaryLayer]
  apply integral_toReal (measurable_arrayDensity k q _ _).aemeasurable
  apply ae_lt_top (measurable_arrayDensity k q _ _)
  apply ne_of_lt
  exact (lintegral_mono_set Set.inter_subset_left).trans_lt hfin

/-- The continuous truncation error is bounded by the mass of its collision layer. -/
theorem cutoff_integral_error {k q : ℕ} {beta : ℝ} (hb : 0 < beta)
    (hfin : leadingCoefficient k q beta hb < ⊤) (eta : ℝ)
    (f : C((FreeIndex k q → ℝ), ℝ)) (hsub : tsupport f ⊆ strictRegion k q)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hone : Set.EqOn f 1 (interiorCore k q eta)) :
    0 ≤ (leadingCoefficient k q beta hb).toReal -
      (∫ x in region k q, f x * (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x).toReal) ∧
    (leadingCoefficient k q beta hb).toReal -
      (∫ x in region k q, f x * (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x).toReal) ≤
      (coefficientMeasure k q beta hb (boundaryLayer k q eta)).toReal := by
  classical
  let D := fun x => (arrayDensity k q (2 / beta) (div_pos (by norm_num) hb) x).toReal
  have hD : IntegrableOn D (region k q) := integrableOn_coefficient_density hb hfin
  have hpos (x) : 0 ≤ D x := ENNReal.toReal_nonneg
  have hF : IntegrableOn (fun x => f x * D x) (region k q) :=
    hD.mono' (continuous_cutoff_density (div_pos (by norm_num) hb) f hsub).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf x).1 (hpos x))]
        exact mul_le_of_le_one_left (hpos x) (hf x).2)
  have hrem : IntegrableOn (fun x => D x - f x * D x) (region k q) := hD.sub hF
  have hnonneg (x) : 0 ≤ D x - f x * D x := by
    nlinarith [(hf x).2, hpos x]
  have hle (x) (hx : x ∈ region k q) :
      D x - f x * D x ≤ (boundaryLayer k q eta).indicator D x := by
    by_cases hc : x ∈ interiorCore k q eta
    · have he : f x = 1 := hone hc
      simp only [he, one_mul, sub_self]
      exact Set.indicator_nonneg (fun x _ => hpos x) x
    · have hl := region_sdiff_core_subset_layer k q eta ⟨hx, hc⟩
      rw [Set.indicator_of_mem hl]
      nlinarith [(hf x).1, hpos x]
  have hi := setIntegral_mono_on hrem
    (hD.indicator (isClosed_boundaryLayer k q eta).measurableSet)
    (isClosed_region k q).measurableSet hle
  rw [integral_sub hD hF, integral_coefficient_density hb hfin] at hi
  rw [integral_indicator (isClosed_boundaryLayer k q eta).measurableSet,
    Measure.restrict_restrict (isClosed_boundaryLayer k q eta).measurableSet,
    Set.inter_eq_left.mpr (show boundaryLayer k q eta ⊆ region k q from Set.inter_subset_left),
    integral_boundary_density hb hfin] at hi
  refine ⟨?_, hi⟩
  have hn := integral_nonneg (f := fun x => D x - f x * D x)
    (μ := volume.restrict (region k q)) (fun x => hnonneg x)
  rw [integral_sub hD hF, integral_coefficient_density hb hfin] at hn
  exact hn

end CBetaE.Continuous

end
