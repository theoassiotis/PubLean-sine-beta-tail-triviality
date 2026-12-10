/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.MiddleChamberBoundary

/-! # Lemma 3.5: the k=1 and k=2 reduced coefficient formulas

The reduced measure for k=2 is Lebesgue measure on the 2q-1 surviving
coordinates, with the first variable q minus their sum. It is the same chart
as the frozen source coefficient, rather than induced Euclidean surface measure.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE

theorem arrayReductionConstant_eq_prod (delta : ℝ) (m : ℕ) :
    arrayReductionConstant delta m = ∏ i : Fin m,
      Real.Gamma delta / Real.Gamma (((i.val : ℝ) + 1) * delta) ^ 2 := by
  simp [arrayReductionConstant, Finset.prod_div_distrib, Finset.prod_pow]

/-- On the paper's weak chamber the absolute Vandermonde and separated
endpoint factors are exactly the powers displayed in Lemma 3.5. -/
theorem selbergKernel_eq_source_integrand {m : ℕ} (delta : ℝ) {z : Fin m → ℝ}
    (hz : z ∈ closedOrderedUnitRegion m) :
    selbergKernel delta delta delta z = ENNReal.ofReal
      ((∏ i : Fin m, ∏ j : Fin m, if i < j then (z i - z j) ^ (2 * delta) else 1) *
        ∏ i : Fin m, (z i * (1 - z i)) ^ (delta - 1)) := by
  have hv : (absoluteVandermonde z) ^ (2 * delta) =
      ∏ i : Fin m, ∏ j : Fin m, if i < j then (z i - z j) ^ (2 * delta) else 1 := by
    rw [absoluteVandermonde_rpow]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr (hz.1 h.le))]
    · rw [ite_eq_right h, ite_eq_right h]
  have he : selbergEndpointProduct delta delta z = ∏ i : Fin m, (z i * (1 - z i)) ^ (delta - 1) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (Real.mul_rpow (hz.2 i).1 (sub_nonneg.mpr (hz.2 i).2)).symm
  rw [selbergKernel, hv, he]

namespace Continuous

/-- The first integral in Lemma 3.5, on the paper's closed ordered chamber. -/
theorem leadingCoefficient_one_integral (q : ℕ) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 1 q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) q) *
        ∫⁻ z in closedOrderedUnitRegion q, selbergKernel (2 / beta) (2 / beta) (2 / beta) z := by
  rw [leadingCoefficient_one_reduced]
  congr 1
  exact congrArg (fun μ => ∫⁻ z, selbergKernel (2 / beta) (2 / beta) (2 / beta) z ∂μ)
    (Measure.restrict_congr_set (orderedUnit_chambers_ae_eq q)).symm

/-- The second integral in Lemma 3.5, with the exact source free-coordinate
measure and including every positive beta, whether the coefficient is finite or infinite. -/
theorem leadingCoefficient_two_integral {q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta) :
    leadingCoefficient 2 q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) (2 * q)) *
        ∫⁻ t in {t | balancedMiddleRow hq t ∈ closedOrderedUnitRegion (2 * q)},
          selbergKernel (2 / beta) (2 / beta) (2 / beta) (balancedMiddleRow hq t) := by
  rw [leadingCoefficient_two_reduced hq]
  congr 1
  exact congrArg (fun μ => ∫⁻ t,
    selbergKernel (2 / beta) (2 / beta) (2 / beta) (balancedMiddleRow hq t) ∂μ)
      (Measure.restrict_congr_set (balancedMiddle_chambers_ae_eq hq)).symm

/-- Lemma 3.5 in full, using internally proved orbital-beta and Selberg
normalisations. This coefficient identity requires no Matsumoto hypothesis. -/
theorem lemma_3_5 {q : ℕ} (hq : 0 < q) (beta : ℝ) (hb : 0 < beta) :
    (leadingCoefficient 1 q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) q) *
        ∫⁻ z in closedOrderedUnitRegion q, selbergKernel (2 / beta) (2 / beta) (2 / beta) z) ∧
    (leadingCoefficient 1 q beta hb = ENNReal.ofReal
      (∏ i : Fin q, Real.Gamma (((i.val : ℝ) + 1) * (2 / beta)) /
        Real.Gamma (((q : ℝ) + i.val + 1) * (2 / beta)))) ∧
    (leadingCoefficient 2 q beta hb =
      ENNReal.ofReal (arrayReductionConstant (2 / beta) (2 * q)) *
        ∫⁻ t in {t | balancedMiddleRow hq t ∈ closedOrderedUnitRegion (2 * q)},
          selbergKernel (2 / beta) (2 / beta) (2 / beta) (balancedMiddleRow hq t)) :=
  ⟨leadingCoefficient_one_integral q beta hb, leadingCoefficient_one_gammaProduct q beta hb,
    leadingCoefficient_two_integral hq beta hb⟩

end Continuous
end CBetaE

end
