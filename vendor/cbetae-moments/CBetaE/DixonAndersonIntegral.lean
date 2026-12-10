/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.ResiduePowerIdentity

/-! # The Dixon-Anderson interlacing integral, proved from Dirichlet's integral -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal

namespace CBetaE

/-- General positive parameters at every upper-row coordinate. The residue
bijection and its Jacobian prove the identity without an external integral input. -/
theorem lintegral_dixon_anderson {n : ℕ} {z : Fin (n + 1) → ℝ} (hz : StrictAnti z)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    (∫⁻ y in interlacingBox z, ENNReal.ofReal (absoluteVandermonde y * dixonCrossProduct z a y)) =
      ENNReal.ofReal (dixonUpperProduct z a *
        ((∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i))) := by
  have hU := dixonUpperProduct_pos hz a
  have hZ := absoluteVandermonde_pos hz.injective
  have he {y : Fin n → ℝ} (hy : y ∈ interlacingBox z) :
      ENNReal.ofReal (absoluteVandermonde y * dixonCrossProduct z a y) =
        ENNReal.ofReal (dixonUpperProduct z a) *
          (ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) *
            ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1))) := by
    have hY : 0 < absoluteVandermonde y := absoluteVandermonde_pos
      (fun i j he => interlacing_index_eq_of_value_eq hz hy hy he)
    rw [← ENNReal.ofReal_mul (div_pos hY hZ).le, ← ENNReal.ofReal_mul hU.le,
      residue_dirichlet_density_eq_dixon hz a hy]
    congr 1
    rw [mul_div_cancel₀ _ hU.ne']
  calc
    _ = ∫⁻ y in interlacingBox z, ENNReal.ofReal (dixonUpperProduct z a) *
        (ENNReal.ofReal (absoluteVandermonde y / absoluteVandermonde z) *
          ENNReal.ofReal (∏ i : Fin (n + 1), (interlacingResidue z hz y i) ^ (a i - 1))) :=
      setLIntegral_congr_fun (isOpen_interlacingBox z).measurableSet (fun _ hy => he hy)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_interlacing_residue_powers hz a ha, ← ENNReal.ofReal_mul hU.le]

end CBetaE

end
