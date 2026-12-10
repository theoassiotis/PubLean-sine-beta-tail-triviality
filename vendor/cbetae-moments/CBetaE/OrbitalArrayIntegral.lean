/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.OrbitalBranchingIntegral

/-! # Normalisation of the iterated continuous interlacing-array integral -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

/-- Literal repeated integration over the rows below a fixed top row. -/
noncomputable def orbitalArrayIntegral (delta : ℝ) (hd : 0 < delta) :
    (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | m + 1, z => ∫⁻ y in interlacingBox z,
      orbitalArrayIntegral delta hd m y * Continuous.branchingDensity delta hd y z

/-- The fixed Gamma factor in the source orbital-beta array normalisation. -/
noncomputable def orbitalArrayConstant (delta : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma delta ^ m / ∏ i : Fin m, Real.Gamma (((i.val : ℝ) + 1) * delta)

theorem orbitalArrayConstant_pos {delta : ℝ} (hd : 0 < delta) (m : ℕ) :
    0 < orbitalArrayConstant delta m :=
  div_pos (pow_pos (Real.Gamma_pos_of_pos hd) m)
    (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (mul_pos (by positivity) hd))

theorem orbitalArrayConstant_succ (delta : ℝ) (m : ℕ) :
    orbitalArrayConstant delta (m + 1) =
      orbitalArrayConstant delta m * (Real.Gamma delta / Real.Gamma ((m + 1 : ℕ) * delta)) := by
  unfold orbitalArrayConstant
  rw [Fin.prod_univ_castSucc, pow_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
  ring

/-- The full left-array normalising integral with a strictly ordered fixed top
row, including all Gamma factors in the source display preceding Lemma 3.5. -/
theorem orbitalArrayIntegral_eq {delta : ℝ} (hd : 0 < delta) (m : ℕ) :
    ∀ z : Fin m → ℝ, StrictAnti z → orbitalArrayIntegral delta hd m z =
      ENNReal.ofReal (orbitalArrayConstant delta m * (absoluteVandermonde z) ^ delta) := by
  induction m with
  | zero =>
    intro z _
    simp [orbitalArrayIntegral, orbitalArrayConstant, absoluteVandermonde]
  | succ m ih =>
    intro z hz
    have hC := orbitalArrayConstant_pos hd m
    change (∫⁻ y in interlacingBox z,
      orbitalArrayIntegral delta hd m y * Continuous.branchingDensity delta hd y z) = _
    calc
      _ = ∫⁻ y in interlacingBox z, ENNReal.ofReal (orbitalArrayConstant delta m) *
          (ENNReal.ofReal ((absoluteVandermonde y) ^ delta) * Continuous.branchingDensity delta hd y z) := by
        apply setLIntegral_congr_fun (isOpen_interlacingBox z).measurableSet
        intro y hy
        change orbitalArrayIntegral delta hd m y * Continuous.branchingDensity delta hd y z = _
        rw [ih y (strictly_interlacing_lower_strictAnti hy), ENNReal.ofReal_mul hC.le, mul_assoc]
      _ = ENNReal.ofReal (orbitalArrayConstant delta m) *
          ENNReal.ofReal ((Real.Gamma delta / Real.Gamma ((m + 1 : ℕ) * delta)) *
            (absoluteVandermonde z) ^ delta) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_branchingDensity_vandermonde hd hz]
      _ = _ := by
        rw [← ENNReal.ofReal_mul hC.le, orbitalArrayConstant_succ]
        congr 1
        ring

end CBetaE

end
