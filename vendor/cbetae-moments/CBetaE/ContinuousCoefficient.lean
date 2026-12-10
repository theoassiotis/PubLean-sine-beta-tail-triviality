/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.Frozen.Admissible
import Mathlib.Tactic.FunProp

                                                     

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace CBetaE.Continuous

theorem measurable_branchingDensity {n : ℕ} (delta : ℝ) (hd : 0 < delta) :
    Measurable (fun yz : (Fin n → ℝ) × (Fin (n + 1) → ℝ) =>
      branchingDensity delta hd yz.1 yz.2) := by
  unfold branchingDensity
  fun_prop

theorem branchingDensity_one {n : ℕ} (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    branchingDensity 1 (by norm_num) y z = 1 := by
  simp [branchingDensity, Real.Gamma_one]

theorem leadingCoefficient_two (k q : ℕ) : leadingCoefficient k q 2 (by norm_num) = volume (region k q) := by
  have hp {n : ℕ} (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
      branchingDensity 1 (by norm_num) y z = 1 := by simp [branchingDensity, Real.Gamma_one]
  simp [leadingCoefficient, arrayDensity, hp]

theorem leadingCoefficient_two_lt_top (k q : ℕ) : leadingCoefficient k q 2 (by norm_num) < ⊤ := by
  have he : leadingCoefficient k q 2 (by norm_num) = volume (region k q) := by
    have hp {n : ℕ} (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
        branchingDensity 1 (by norm_num) y z = 1 := by simp [branchingDensity, Real.Gamma_one]
    simp [leadingCoefficient, arrayDensity, hp]
  rw [he]
  exact (isCompact_region k q).measure_lt_top

theorem leadingCoefficient_two_pos (k q : ℕ) : 0 < leadingCoefficient k q 2 (by norm_num) := by
  have hp {n : ℕ} (y : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
      branchingDensity 1 (by norm_num) y z = 1 := by simp [branchingDensity, Real.Gamma_one]
  have he : leadingCoefficient k q 2 (by norm_num) = volume (region k q) := by
    simp [leadingCoefficient, arrayDensity, hp]
  rw [he]
  exact volume_region_pos k q

theorem leadingCoefficient_two_strictRegion (k q : ℕ) :
    (∫⁻ x in strictRegion k q, arrayDensity k q (2 / (2 : ℝ)) (by norm_num) x) =
      leadingCoefficient k q 2 (by norm_num) := by
  unfold leadingCoefficient
  rw [restrict_region_eq_restrict_strictRegion]

end CBetaE.Continuous

end
