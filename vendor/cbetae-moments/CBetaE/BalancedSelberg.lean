/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.SelbergIntegral

/-! # Cancellation of the array prefactor in the balanced Selberg product -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

theorem balanced_selberg_constant (n : ℕ) {delta : ℝ} (hd : 0 < delta) :
    (Real.Gamma delta ^ n / (∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * delta)) ^ 2) *
        selbergConstant n delta delta delta =
      ∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * delta) /
        Real.Gamma (((n : ℝ) + i.val + 1) * delta) := by
  have hP : 0 < ∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * delta) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (mul_pos (by positivity) hd)
  have he (i : Fin n) : delta + i.val * delta = ((i.val : ℝ) + 1) * delta := by ring
  have hf (i : Fin n) : delta + delta + ((n : ℝ) + i.val - 1) * delta =
      ((n : ℝ) + i.val + 1) * delta := by ring
  unfold selbergConstant
  simp_rw [he, hf]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have hG : 0 < Real.Gamma delta ^ n := pow_pos (Real.Gamma_pos_of_pos hd) n
  have hQ : 0 < ∏ i : Fin n, Real.Gamma (((n : ℝ) + i.val + 1) * delta) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (mul_pos (by positivity) hd)
  field_simp [hP.ne', hG.ne', hQ.ne']
  ring_nf

/-- The reduced k=1 integral with its exact array prefactor has the Gamma
product in Lemma 3.5. Identification with the frozen array chart is separate. -/
theorem normalised_balanced_selberg (n : ℕ) {delta : ℝ} (hd : 0 < delta) :
    ENNReal.ofReal (Real.Gamma delta ^ n /
        (∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * delta)) ^ 2) *
      orderedSelbergIntegral n delta delta delta =
        ENNReal.ofReal (∏ i : Fin n, Real.Gamma (((i.val : ℝ) + 1) * delta) /
          Real.Gamma (((n : ℝ) + i.val + 1) * delta)) := by
  rw [orderedSelbergIntegral_eq n delta delta delta hd hd hd,
    ← ENNReal.ofReal_mul (div_nonneg (pow_pos (Real.Gamma_pos_of_pos hd) n).le (sq_nonneg _)),
    balanced_selberg_constant n hd]

end CBetaE

end
