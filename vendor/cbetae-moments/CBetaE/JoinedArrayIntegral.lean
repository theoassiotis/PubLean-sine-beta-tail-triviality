/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TriangularArrayIntegral
public import CBetaE.BalancedSelberg

/-! # Integrating the two independent triangles below the shared row -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE
open CBetaE.Continuous

noncomputable def arrayReductionConstant (delta : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma delta ^ m / (∏ i : Fin m, Real.Gamma (((i.val : ℝ) + 1) * delta)) ^ 2

noncomputable def joinedArrayWeight (delta : ℝ) (hd : 0 < delta) (m : ℕ)
    (z : Fin m → ℝ) (x : (LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ) : ℝ≥0∞ :=
  triangularArrayWeight (leftArrayEdge delta hd) m z (fun p => x (.inl p)) *
    triangularArrayWeight (rightArrayEdge delta hd) m z (fun p => x (.inr p))

theorem measurable_joinedArrayWeight (delta : ℝ) (hd : 0 < delta) (m : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × ((LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ) =>
      joinedArrayWeight delta hd m p.1 p.2) := by
  have hl : Measurable (fun p : (Fin m → ℝ) × ((LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ) =>
      (p.1, fun i => p.2 (Sum.inl i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (Sum.inl i : LowerArrayIndex m ⊕ LowerArrayIndex m)).comp measurable_snd)
  have hr : Measurable (fun p : (Fin m → ℝ) × ((LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ) =>
      (p.1, fun i => p.2 (Sum.inr i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (Sum.inr i : LowerArrayIndex m ⊕ LowerArrayIndex m)).comp measurable_snd)
  exact ((measurable_triangularArrayWeight _ (measurable_leftArrayEdge delta hd) m).comp
    (f := fun p : (Fin m → ℝ) × ((LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ) => (p.1, fun i => p.2 (Sum.inl i))) hl).mul
      ((measurable_triangularArrayWeight _ (measurable_rightArrayEdge delta hd) m).comp
        (f := fun p : (Fin m → ℝ) × ((LowerArrayIndex m ⊕ LowerArrayIndex m) → ℝ) => (p.1, fun i => p.2 (Sum.inr i))) hr)

/-- The coefficient prefactor and balanced Selberg kernel arise from integrating
all lower-array coordinates in their actual product measure. -/
theorem lintegral_joinedArrayWeight {delta : ℝ} (hd : 0 < delta) (m : ℕ)
    {z : Fin m → ℝ} (hz : z ∈ orderedUnitRegion m) :
    (∫⁻ x, joinedArrayWeight delta hd m z x) =
      ENNReal.ofReal (arrayReductionConstant delta m) * selbergKernel delta delta delta z := by
  have hL : Measurable (triangularArrayWeight (leftArrayEdge delta hd) m z) :=
    (measurable_triangularArrayWeight _ (measurable_leftArrayEdge delta hd) m).comp
      (measurable_const.prodMk measurable_id)
  have hR : Measurable (triangularArrayWeight (rightArrayEdge delta hd) m z) :=
    (measurable_triangularArrayWeight _ (measurable_rightArrayEdge delta hd) m).comp
      (measurable_const.prodMk measurable_id)
  have hw : Measurable (joinedArrayWeight delta hd m z) :=
    (measurable_joinedArrayWeight delta hd m).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_sum_coordinates _ hw]
  change (∫⁻ a, ∫⁻ b, triangularArrayWeight (leftArrayEdge delta hd) m z a *
    triangularArrayWeight (rightArrayEdge delta hd) m z b) = _
  simp_rw [lintegral_const_mul _ hR]
  rw [lintegral_mul_const _ hL,
    lintegral_triangularArrayWeight _ (measurable_leftArrayEdge delta hd), iteratedArrayIntegral_left,
    lintegral_triangularArrayWeight _ (measurable_rightArrayEdge delta hd), iteratedArrayIntegral_right,
    orbitalArrayIntegral_eq hd m z hz.1, rightOrbitalArrayIntegral_eq hd m z hz]
  have hV := absoluteVandermonde_pos hz.1.injective
  have hC := orbitalArrayConstant_pos hd m
  have hD := rightOrbitalArrayConstant_pos hd m
  have hA : 0 ≤ arrayReductionConstant delta m := by
    exact div_nonneg (pow_pos (Real.Gamma_pos_of_pos hd) m).le (sq_nonneg _)
  rw [selbergKernel, ← ENNReal.ofReal_mul (mul_pos hC (Real.rpow_pos_of_pos hV _)).le,
    ← ENNReal.ofReal_mul hA]
  apply congrArg ENNReal.ofReal
  have hpow : (absoluteVandermonde z) ^ (2 * delta) =
      (absoluteVandermonde z) ^ delta * (absoluteVandermonde z) ^ delta := by
    rw [show 2 * delta = delta + delta by ring, Real.rpow_add hV]
  rw [hpow]
  unfold orbitalArrayConstant rightOrbitalArrayConstant arrayReductionConstant
  simp only [div_eq_mul_inv]
  ring

end CBetaE

end
