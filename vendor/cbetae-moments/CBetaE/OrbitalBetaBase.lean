/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BetaKernelIntegral
public import CBetaE.BranchingDensityBound

/-! # The first nontrivial orbital-beta normalisation -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE.Continuous

/-- One strictly interlacing coordinate, translated to its positive gap. -/
theorem branchingDensity_one_translated {delta u v t : ℝ} (hd : 0 < delta)
    (ht : t ∈ Ioo 0 (u - v)) :
    branchingDensity delta hd (fun _ : Fin 1 => v + t) (Fin.cons u (fun _ : Fin 1 => v)) =
      ENNReal.ofReal ((Real.Gamma delta * (u - v) ^ (delta - 1))⁻¹) *
        ENNReal.ofReal (t ^ (delta - 1) * ((u - v) - t) ^ (delta - 1)) := by
  have hi : ∀ i : Fin 1,
      (Fin.cons u (fun _ : Fin 1 => v) : Fin 2 → ℝ) i.succ < (fun _ : Fin 1 => v + t) i ∧
      (fun _ : Fin 1 => v + t) i < (Fin.cons u (fun _ : Fin 1 => v) : Fin 2 → ℝ) i.castSucc := by
    intro i
    have he : i = 0 := Fin.eq_zero i
    subst i
    simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
    constructor <;> linarith [ht.1, ht.2]
  rw [branchingDensity_eq_ofReal_limit hd (strictly_interlacing_lower_strictAnti hi) hi]
  simp only [branchingLimitProduct, Fin.prod_univ_one, branchingLimitFactor, le_refl, ite_true,
    Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos (Real.Gamma_pos_of_pos hd)
    (Real.rpow_pos_of_pos (by linarith [ht.1, ht.2]) _))).le]
  congr 1
  rw [show v + t - v = t by ring, show u - (v + t) = (u - v) - t by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The two-row orbital-beta integral, including the exact Gamma normaliser.
This is the m=2 case of the array integration used in Lemma 3.5. -/
theorem lintegral_branchingDensity_one {delta u v : ℝ} (hd : 0 < delta) (hvu : v < u) :
    (∫⁻ y : ℝ in Ioo v u,
      branchingDensity delta hd (fun _ : Fin 1 => y) (Fin.cons u (fun _ : Fin 1 => v))) =
      ENNReal.ofReal ((Real.Gamma delta / Real.Gamma (2 * delta)) * (u - v) ^ delta) := by
  have hL : 0 < u - v := sub_pos.mpr hvu
  rw [lintegral_Ioo_translate]
  have he : (∫⁻ t : ℝ in Ioo 0 (u - v),
      branchingDensity delta hd (fun _ : Fin 1 => v + t) (Fin.cons u (fun _ : Fin 1 => v))) =
      ENNReal.ofReal ((Real.Gamma delta * (u - v) ^ (delta - 1))⁻¹) *
        ∫⁻ t : ℝ in Ioo 0 (u - v), ENNReal.ofReal (t ^ (delta - 1) * ((u - v) - t) ^ (delta - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact branchingDensity_one_translated hd ht
  rw [he, lintegral_beta_kernel_scaled hd hd hL,
    ← ENNReal.ofReal_mul (inv_pos.mpr (mul_pos (Real.Gamma_pos_of_pos hd)
      (Real.rpow_pos_of_pos hL _))).le]
  apply congrArg ENNReal.ofReal
  have hp : (u - v) ^ (delta + delta - 1) = (u - v) ^ (delta - 1) * (u - v) ^ delta := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  rw [hp, show delta + delta = 2 * delta by ring]
  field_simp [(Real.Gamma_pos_of_pos hd).ne', (Real.rpow_pos_of_pos hL (delta - 1)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * delta)).ne']

end CBetaE.Continuous

end
