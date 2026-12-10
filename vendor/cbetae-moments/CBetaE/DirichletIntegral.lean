/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DirichletSimplex

/-! # Dirichlet's integral over the positive simplex in free coordinates -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE

/-- The full Dirichlet integral, proved by Tonelli and the Beta convolution.
There is no integrability or normalisation assumption in the statement. -/
theorem lintegral_dirichlet_simplex (n : ℕ) :
    ∀ (a : Fin n → ℝ), (∀ i, 0 < a i) → ∀ b : ℝ, 0 < b → ∀ L : ℝ, 0 < L →
      (∫⁻ x in positiveSimplex n L, simplexPowerKernel a b L x) =
        ENNReal.ofReal (L ^ ((∑ i, a i) + b - 1) *
          ((∏ i, Real.Gamma (a i)) * Real.Gamma b / Real.Gamma ((∑ i, a i) + b))) := by
  induction n with
  | zero =>
    intro a _ha b hb L hL
    have he : positiveSimplex 0 L = Set.univ := by
      ext x
      simp [positiveSimplex, hL]
    rw [he]
    simp [simplexPowerKernel, (Real.Gamma_pos_of_pos hb).ne', volume_pi]
  | succ n ih =>
    intro a ha b hb L hL
    let A : ℝ := ∑ i : Fin n, a i.succ
    let C : ℝ := (∏ i : Fin n, Real.Gamma (a i.succ)) * Real.Gamma b / Real.Gamma (A + b)
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (ha i.succ).le
    have hB : 0 < A + b := by linarith
    have hC : 0 < C := div_pos
      (mul_pos (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (ha i.succ))
        (Real.Gamma_pos_of_pos hb)) (Real.Gamma_pos_of_pos hB)
    rw [lintegral_simplex_cons]
    calc
      _ = ∫⁻ t : ℝ in Ioo 0 L, ENNReal.ofReal (t ^ (a 0 - 1)) *
          ENNReal.ofReal ((L - t) ^ (A + b - 1) * C) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change ENNReal.ofReal (t ^ (a 0 - 1)) *
          (∫⁻ x in positiveSimplex n (L - t), simplexPowerKernel (fun i => a i.succ) b (L - t) x) =
          ENNReal.ofReal (t ^ (a 0 - 1)) * ENNReal.ofReal ((L - t) ^ (A + b - 1) * C)
        rw [ih (fun i => a i.succ) (fun i => ha i.succ) b hb (L - t) (by linarith [ht.2])]
      _ = ENNReal.ofReal C * ∫⁻ t : ℝ in Ioo 0 L,
          ENNReal.ofReal (t ^ (a 0 - 1) * (L - t) ^ ((A + b) - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        change ENNReal.ofReal (t ^ (a 0 - 1)) * ENNReal.ofReal ((L - t) ^ (A + b - 1) * C) =
          ENNReal.ofReal C * ENNReal.ofReal (t ^ (a 0 - 1) * (L - t) ^ (A + b - 1))
        rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos ht.1 _).le,
          ← ENNReal.ofReal_mul hC.le]
        congr 1
        ring
      _ = ENNReal.ofReal C * ENNReal.ofReal (L ^ (a 0 + (A + b) - 1) *
          (Real.Gamma (a 0) * Real.Gamma (A + b) / Real.Gamma (a 0 + (A + b)))) := by
        rw [lintegral_beta_kernel_scaled (ha 0) hB hL]
      _ = _ := by
        rw [← ENNReal.ofReal_mul hC.le, Fin.sum_univ_succ, Fin.prod_univ_succ]
        have hsum : a 0 + (∑ i : Fin n, a i.succ) + b = a 0 + (A + b) := by dsimp [A]; ring
        rw [hsum]
        apply congrArg ENNReal.ofReal
        dsimp [C]
        field_simp [(Real.Gamma_pos_of_pos hB).ne',
          (Real.Gamma_pos_of_pos (add_pos (ha 0) hB)).ne']

/-- The Dirichlet normalising factor is proved to give unit mass. -/
theorem lintegral_normalised_dirichlet_simplex {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {b : ℝ} (hb : 0 < b) :
    (∫⁻ x in positiveSimplex n 1,
      ENNReal.ofReal (Real.Gamma ((∑ i, a i) + b) /
        ((∏ i, Real.Gamma (a i)) * Real.Gamma b)) * simplexPowerKernel a b 1 x) = 1 := by
  have hsum : 0 < (∑ i, a i) + b := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (ha i).le) hb
  have hp : 0 < (∏ i, Real.Gamma (a i)) * Real.Gamma b :=
    mul_pos (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (ha i)) (Real.Gamma_pos_of_pos hb)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_dirichlet_simplex n a ha b hb 1 (by norm_num), Real.one_rpow, one_mul,
    ← ENNReal.ofReal_mul (div_pos (Real.Gamma_pos_of_pos hsum) hp).le]
  have he : Real.Gamma ((∑ i, a i) + b) / ((∏ i, Real.Gamma (a i)) * Real.Gamma b) *
      (((∏ i, Real.Gamma (a i)) * Real.Gamma b) / Real.Gamma ((∑ i, a i) + b)) = 1 := by
    field_simp [hp.ne', (Real.Gamma_pos_of_pos hsum).ne',
      (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) => Real.Gamma_pos_of_pos (ha i))).ne']
  rw [he, ENNReal.ofReal_one]

end CBetaE

end
