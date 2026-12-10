/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ArrayParameterComparison

/-! # Corollary 3.3 and the admissible interval up to beta = 2 -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

                                                                               
                                                                                  
theorem leadingCoefficient_comparison (k q : ℕ) {beta beta' : ℝ}
    (hb : 0 < beta) (hb' : 0 < beta') (hbb : beta ≤ beta') :
    leadingCoefficient k q beta hb ≤
      ENNReal.ofReal ((Real.Gamma (2 / beta') / Real.Gamma (2 / beta)) ^ ((k * q) ^ 2)) *
        leadingCoefficient k q beta' hb' := by
  rw [leadingCoefficient_eq_strictRegion, leadingCoefficient_eq_strictRegion]
  calc
    _ ≤ ∫⁻ x in strictRegion k q,
        ENNReal.ofReal ((Real.Gamma (2 / beta') / Real.Gamma (2 / beta)) ^ ((k * q) ^ 2)) *
          arrayDensity k q (2 / beta') (div_pos (by norm_num) hb') x :=
      setLIntegral_mono' (isOpen_strictRegion k q).measurableSet
        (fun x hx => arrayDensity_parameter_comparison_strict
          (div_pos (by norm_num) hb) (div_pos (by norm_num) hb')
          (div_le_div_of_nonneg_left (by norm_num) hb hbb) hx)
    _ = _ := lintegral_const_mul _
      (measurable_arrayDensity k q (2 / beta') (div_pos (by norm_num) hb'))

theorem leadingCoefficient_le_gamma_volume (k q : ℕ) {beta : ℝ}
    (hb : 0 < beta) (hb2 : beta ≤ 2) :
    leadingCoefficient k q beta hb ≤
      ENNReal.ofReal ((Real.Gamma (2 / beta) ^ ((k * q) ^ 2))⁻¹) * volume (region k q) := by
  have h := leadingCoefficient_comparison k q hb (by norm_num : (0 : ℝ) < 2) hb2
  simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.Gamma_one, one_div,
    inv_pow, leadingCoefficient_two] using h

/-- Every positive beta at most two lies in the paper's admissible set. -/
theorem mem_admissible_of_le_two (k q : ℕ) {beta : ℝ} (hb : 0 < beta) (hb2 : beta ≤ 2) :
    beta ∈ admissible k q := by
  refine ⟨hb, (leadingCoefficient_le_gamma_volume k q hb hb2).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_region_lt_top k q)

/-- Admissibility is inherited by smaller positive parameters. -/
theorem mem_admissible_of_le {k q : ℕ} {beta beta' : ℝ} (hb : 0 < beta)
    (hbb : beta ≤ beta') (hb' : beta' ∈ admissible k q) : beta ∈ admissible k q := by
  refine ⟨hb, (leadingCoefficient_comparison k q hb hb'.choose hbb).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb'.choose_spec

end CBetaE.Continuous

end
