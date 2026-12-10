/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.DysonNormalization
public import CBetaE.FiniteDualCauchy

/-! # Averaging finite dual Cauchy against the normalized circular density -/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

theorem jackEvaluation_star {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (top : Signature n) (z : Fin n → ℂ) :
    jackEvaluation delta hd top (fun i => star (z i)) = star (jackEvaluation delta hd top z) := by
  unfold jackEvaluation
  rw [star_sum]
  apply sum_congr rfl
  intro a ha
  simp only [jackMonomial, star_mul, star_prod, star_pow, Complex.star_def, Complex.conj_ofReal]
  ring

theorem conjugateIn_constantSignature_rectangle (n L : ℕ) :
    (constantSignature n L).conjugateIn (2 * L) (fun _ => by change L ≤ 2 * L; omega) =
      rectangularSignature n L := by
  have h := (rectangularSignature n L).conjugateIn_conjugateIn n (rectangularSignature_le n L)
  simpa only [conjugateIn_rectangularSignature] using h

theorem integral_conjugate_circularJack_projection {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (top : Signature n) :
    (∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
      (∏ i, unitPoint (theta i)) ^ L *
        jackEvaluation delta hd top (fun i => star (unitPoint (theta i))) ∂torusMeasure n) =
      if top = constantSignature n L then 1 else 0 := by
  have hfun : (fun theta => (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
      (∏ i, unitPoint (theta i)) ^ L * jackEvaluation delta hd top (fun i => star (unitPoint (theta i)))) =
      fun theta => star (circularJackRectangleIntegrand delta hd L top theta) := by
    funext theta
    rw [jackEvaluation_star]
    simp only [circularJackRectangleIntegrand, star_mul, star_pow, star_prod,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [hfun]
  have hi : (∫ theta, star (circularJackRectangleIntegrand delta hd L top theta) ∂torusMeasure n) =
      star (circularJackRectangleIntegral delta hd L top) := integral_conj
  rw [hi, circularJackRectangleIntegral_normalized_projection hd L top]
  split_ifs <;> simp

/-- The circular average selects exactly the full-height rectangle in the
first alphabet. The conjugate shape is the source padded rectangle. -/
theorem integral_dualCauchy_circular {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    (L : ℕ) (y : Fin (2 * L) → ℂ) :
    (∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
      (∏ i, unitPoint (theta i)) ^ L *
        (∏ i : Fin n, ∏ j : Fin (2 * L), (1 + star (unitPoint (theta i)) * y j)) ∂torusMeasure n) =
      jackEvaluation delta⁻¹ (inv_pos.mpr hd) (rectangularSignature n L) y := by
  simp_rw [jackEvaluation_dual_Cauchy hd, mul_sum]
  rw [integral_finsetSum univ (fun lam _ => by
    have hcD : Continuous (fun theta : Fin n → Angle =>
        (cbetaDensity (2 * delta) (by positivity) theta : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_cbetaDensity (by positivity))
    have hcP : Continuous (fun theta : Fin n → Angle => (∏ i, unitPoint (theta i)) ^ L) :=
      (continuous_finsetProd univ (fun i _ => continuous_unitPoint.comp (continuous_apply i))).pow L
    have hcJ : Continuous (fun theta : Fin n → Angle =>
        jackEvaluation delta hd lam.val (fun i => star (unitPoint (theta i)))) :=
      (continuous_jackEvaluation delta hd lam.val).comp
        (continuous_pi (fun i => (continuous_unitPoint.comp (continuous_apply i)).star))
    exact ((hcD.mul hcP).mul (hcJ.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  let rect : BoundedSignature n (2 * L) := ⟨constantSignature n L, fun _ => by change L ≤ 2 * L; omega⟩
  have hterm (lam : BoundedSignature n (2 * L)) :
      (∫ theta, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
        (∏ i, unitPoint (theta i)) ^ L *
          (jackEvaluation delta hd lam.val (fun i => star (unitPoint (theta i))) *
            jackEvaluation delta⁻¹ (inv_pos.mpr hd) (lam.val.conjugateIn (2 * L) lam.property) y) ∂torusMeasure n) =
        (if lam = rect then 1 else 0) *
          jackEvaluation delta⁻¹ (inv_pos.mpr hd) (lam.val.conjugateIn (2 * L) lam.property) y := by
    have heq : (lam.val = constantSignature n L) ↔ lam = rect :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have hi := integral_conjugate_circularJack_projection hd L lam.val
    calc
      _ = ∫ theta, ((cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
          (∏ i, unitPoint (theta i)) ^ L * jackEvaluation delta hd lam.val (fun i => star (unitPoint (theta i)))) *
            jackEvaluation delta⁻¹ (inv_pos.mpr hd) (lam.val.conjugateIn (2 * L) lam.property) y ∂torusMeasure n := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun theta => by ring)
      _ = _ := by rw [integral_mul_const, hi, heq]
  simp_rw [hterm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  change jackEvaluation delta⁻¹ (inv_pos.mpr hd)
    ((constantSignature n L).conjugateIn (2 * L) _) y = _
  rw [conjugateIn_constantSignature_rectangle]

end CBetaE

end
