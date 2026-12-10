/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.CircularEnsemble
public import CBetaE.JackPolynomialProperties
public import Mathlib.MeasureTheory.Group.Integral

/-! # Circular Jack projection: rotation selection and the rectangular diagonal

The integral uses the actual CbetaE density at beta=2*delta. Its total mass
is retained explicitly; no circular normalization or Jack orthogonality is
assumed. Common rotation eliminates every degree other than n*L.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical

namespace CBetaE

instance torusMeasure_addRightInvariant (n : ℕ) : (torusMeasure n).IsAddRightInvariant := by
  unfold torusMeasure
  infer_instance

theorem unitPoint_add (a b : Angle) : unitPoint (a + b) = unitPoint a * unitPoint b := by
  simp only [unitPoint, fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

theorem unitPoint_pow (a : Angle) (k : ℕ) : unitPoint a ^ k = fourier (k : ℤ) a := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, fourier_zero]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [Nat.cast_add, Nat.cast_one, fourier_add, unitPoint]

theorem cbetaDensity_rotate {n : ℕ} {beta : ℝ} (hb : 0 < beta) (theta : Fin n → Angle) (a : Angle) :
    cbetaDensity beta hb (fun i => theta i + a) = cbetaDensity beta hb theta := by
  simp only [cbetaDensity, unitPoint_add, ← sub_mul, norm_mul, norm_unitPoint, mul_one]

theorem continuous_jackEvaluation {n : ℕ} (delta : ℝ) (hd : 0 < delta) (top : Signature n) :
    Continuous (fun z : Fin n → ℂ => jackEvaluation delta hd top z) := by
  unfold jackEvaluation jackMonomial
  fun_prop

/-- The density-weighted pairing against the determinant power corresponding
to the full-height rectangle (L,...,L). -/
noncomputable def circularJackRectangleIntegrand {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (top : Signature n) (theta : Fin n → Angle) : ℂ :=
  (cbetaDensity (2 * delta) (by positivity) theta : ℂ) *
    (∏ i, star (unitPoint (theta i))) ^ L *
      jackEvaluation delta hd top (fun i => unitPoint (theta i))

noncomputable def circularJackRectangleIntegral {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (top : Signature n) : ℂ :=
  ∫ theta, circularJackRectangleIntegrand delta hd L top theta ∂torusMeasure n

theorem continuous_circularJackRectangleIntegrand {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (top : Signature n) : Continuous (circularJackRectangleIntegrand delta hd L top) := by
  unfold circularJackRectangleIntegrand
  apply Continuous.mul
  · apply Continuous.mul
    · exact Complex.continuous_ofReal.comp (continuous_cbetaDensity (by positivity))
    · exact (continuous_finsetProd _ (fun i _ => (continuous_unitPoint.comp (continuous_apply i)).star)).pow L
  · exact (continuous_jackEvaluation delta hd top).comp
      (continuous_pi fun i => continuous_unitPoint.comp (continuous_apply i))

theorem integrable_circularJackRectangleIntegrand {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (top : Signature n) :
    Integrable (circularJackRectangleIntegrand delta hd L top) (torusMeasure n) :=
  (continuous_circularJackRectangleIntegrand delta hd L top).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem circularJackRectangleIntegrand_rotate {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (top : Signature n) (theta : Fin n → Angle) (a : Angle) :
    circularJackRectangleIntegrand delta hd L top (fun i => theta i + a) =
      fourier ((rowSum top.val : ℤ) - n * L) a * circularJackRectangleIntegrand delta hd L top theta := by
  have hj : jackEvaluation delta hd top (fun i => unitPoint (theta i + a)) =
      unitPoint a ^ rowSum top.val * jackEvaluation delta hd top (fun i => unitPoint (theta i)) := by
    simp only [unitPoint_add]
    simpa only [mul_comm (unitPoint a)] using
      jackEvaluation_scale delta hd top (unitPoint a) (fun i => unitPoint (theta i))
  have hp : (∏ i, star (unitPoint (theta i + a))) ^ L =
      star (unitPoint a ^ (n * L)) * (∏ i, star (unitPoint (theta i))) ^ L := by
    simp only [unitPoint_add, star_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      mul_pow, ← pow_mul, ← star_pow]
  have hf : fourier ((rowSum top.val : ℤ) - n * L) a =
      unitPoint a ^ rowSum top.val * star (unitPoint a ^ (n * L)) := by
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
    simp only [unitPoint_pow, Nat.cast_mul, Complex.star_def]
  unfold circularJackRectangleIntegrand
  rw [cbetaDensity_rotate, hj, hp, hf]
  ring

/-- Rotation gives the required vanishing for every nonmatching total degree,
without any Jack eigenfunction or circular normalization premise. -/
theorem circularJackRectangleIntegral_eq_zero_of_degree_ne {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (top : Signature n) (hdegree : rowSum top.val ≠ n * L) :
    circularJackRectangleIntegral delta hd L top = 0 := by
  let k : ℤ := (rowSum top.val : ℤ) - n * L
  have hk : k ≠ 0 := by dsimp only [k]; exact sub_ne_zero.mpr (by exact_mod_cast hdegree)
  let a : Angle := ((1 / 2 / (k : ℝ) : ℝ) : Angle)
  have hf : fourier k a = -1 := by
    have h := fourier_add_half_inv_index hk zero_lt_one (0 : Angle)
    simpa only [zero_add, fourier_eval_zero] using h
  unfold circularJackRectangleIntegral
  apply integral_eq_zero_of_add_right_eq_neg (g := fun _ : Fin n => a)
  intro theta
  change circularJackRectangleIntegrand delta hd L top (fun i => theta i + a) = _
  rw [circularJackRectangleIntegrand_rotate]
  change fourier k a * _ = _
  rw [hf, neg_one_mul]

theorem circularJackRectangleIntegrand_rectangle {n : ℕ} (delta : ℝ) (hd : 0 < delta)
    (L : ℕ) (theta : Fin n → Angle) :
    circularJackRectangleIntegrand delta hd L (constantSignature n L) theta =
      (cbetaDensity (2 * delta) (by positivity) theta : ℂ) := by
  unfold circularJackRectangleIntegrand
  rw [jackEvaluation_constantSignature hd]
  have hp : (∏ i, star (unitPoint (theta i))) * (∏ i, unitPoint (theta i)) = (1 : ℂ) := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    simpa only [norm_unitPoint, one_pow, Complex.ofReal_one, Complex.star_def] using
      Complex.conj_mul' (unitPoint (theta i))
  rw [mul_assoc, ← mul_pow, hp, one_pow, mul_one]

/-- The diagonal is exactly the actual density mass. Dyson normalization is
a separate obligation and is not substituted here. -/
theorem circularJackRectangleIntegral_rectangle {n : ℕ} (delta : ℝ) (hd : 0 < delta) (L : ℕ) :
    circularJackRectangleIntegral delta hd L (constantSignature n L) =
      ∫ theta : Fin n → Angle, (cbetaDensity (2 * delta) (by positivity) theta : ℂ) ∂torusMeasure n := by
  unfold circularJackRectangleIntegral
  simp only [circularJackRectangleIntegrand_rectangle]

end CBetaE

end
