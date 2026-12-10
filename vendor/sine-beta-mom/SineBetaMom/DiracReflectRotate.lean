module

public import SineBetaMom.DiracGreenKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix Set
open scoped Matrix

namespace SineBetaMom

/-- Distance squared from the real right boundary of the original path. -/
noncomputable def diracReflectRadiusSq (P : DiracPath) (t : ℝ) : ℝ :=
  (P.endpoint - P.x t)^2 + (P.y t)^2

theorem diracReflectRadiusSq_pos {P : DiracPath} {t : ℝ} (ht : 0 < P.y t) :
    0 < diracReflectRadiusSq P t :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)

/-- Time reflection followed by the boundary-dependent hyperbolic
transformation in Li–Valkó v1, Lemma 41. These real-coordinate formulas
are those of `-Re(T_q z) + i Im(T_q z)`, where
`T_q z = (q*z+1)/(q-z)` and `z = P(1-t)`. -/
noncomputable def diracReflectRotate (P : DiracPath) : DiracPath where
  x t := P.endpoint - (P.endpoint^2+1) * (P.endpoint - P.x (1-t)) / diracReflectRadiusSq P (1-t)
  y t := (P.endpoint^2+1) * P.y (1-t) / diracReflectRadiusSq P (1-t)
  endpoint := P.endpoint

theorem diracReflectRotate_height_pos {P : DiracPath} {t : ℝ} (ht : 0 < P.y (1-t)) :
    0 < (diracReflectRotate P).y t :=
  div_pos (mul_pos (by positivity) ht) (diracReflectRadiusSq_pos ht)

/-- The orthogonal boundary-vector exchange, at original time `t`. -/
noncomputable def diracReflectOrthogonal (P : DiracPath) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (diracReflectRadiusSq P t))⁻¹ •
    !![P.endpoint - P.x t, P.y t; P.y t, -(P.endpoint - P.x t)]

theorem diracReflectOrthogonal_transpose (P : DiracPath) (t : ℝ) :
    (diracReflectOrthogonal P t)ᵀ = diracReflectOrthogonal P t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem diracReflectOrthogonal_mul_self {P : DiracPath} {t : ℝ} (ht : 0 < P.y t) :
    diracReflectOrthogonal P t * diracReflectOrthogonal P t = 1 := by
  let d := P.endpoint - P.x t
  let y := P.y t
  let r := Real.sqrt (diracReflectRadiusSq P t)
  have hr : 0 < r := Real.sqrt_pos.mpr (diracReflectRadiusSq_pos ht)
  have hrSq : r^2 = d^2 + y^2 := Real.sq_sqrt (diracReflectRadiusSq_pos ht).le
  change (r⁻¹ • !![d,y;y,-d]) * (r⁻¹ • !![d,y;y,-d]) = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hr.ne']
  all_goals nlinarith

private theorem sqrt_diracReflectRotate_height {P : DiracPath} {t : ℝ} (ht : 0 < P.y (1-t)) :
    Real.sqrt (2 * (diracReflectRotate P).y t) =
      Real.sqrt (P.endpoint^2+1) * Real.sqrt (2 * P.y (1-t)) /
        Real.sqrt (diracReflectRadiusSq P (1-t)) := by
  change Real.sqrt (2 * ((P.endpoint^2+1) * P.y (1-t) / diracReflectRadiusSq P (1-t))) = _
  rw [show 2 * ((P.endpoint^2+1) * P.y (1-t) / diracReflectRadiusSq P (1-t)) =
      (P.endpoint^2+1) * (2 * P.y (1-t)) / diracReflectRadiusSq P (1-t) by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]

/-- The original left vector becomes the reflected right vector with the
constant reciprocal boundary normalization. -/
theorem diracReflectOrthogonal_mul_left {P : DiracPath} {t : ℝ} (ht : 0 < P.y (1-t)) :
    diracReflectOrthogonal P (1-t) *ᵥ diracGreenVector P false (1-t) =
      (-(Real.sqrt (P.endpoint^2+1))⁻¹) • diracGreenVector (diracReflectRotate P) true t := by
  let d := P.endpoint - P.x (1-t)
  let y := P.y (1-t)
  let r := Real.sqrt (diracReflectRadiusSq P (1-t))
  let a := Real.sqrt (2 * y)
  let c := Real.sqrt (P.endpoint^2+1)
  have hr : 0 < r := Real.sqrt_pos.mpr (diracReflectRadiusSq_pos ht)
  have ha : 0 < a := Real.sqrt_pos.mpr (by dsimp [y]; positivity)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hrSq : r^2 = diracReflectRadiusSq P (1-t) := Real.sq_sqrt (diracReflectRadiusSq_pos ht).le
  have hcSq : c^2 = P.endpoint^2+1 := Real.sq_sqrt (by positivity)
  rw [diracGreenVector_left, diracGreenVector_right, sqrt_diracReflectRotate_height ht]
  change (r⁻¹ • !![d,y;y,-d]) *ᵥ ![a⁻¹, 0] =
    (-c⁻¹) • ![(P.endpoint - (P.endpoint^2+1)*d/diracReflectRadiusSq P (1-t) - P.endpoint)/(c*a/r),
      -((P.endpoint^2+1)*y/diracReflectRadiusSq P (1-t))/(c*a/r)]
  rw [← hcSq, ← hrSq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals field_simp [hr.ne', ha.ne', hc.ne']

/-- The original right vector becomes the reflected left vector. Its
normalization cancels the normalization in the other exchanged vector. -/
theorem diracReflectOrthogonal_mul_right {P : DiracPath} {t : ℝ} (ht : 0 < P.y (1-t)) :
    diracReflectOrthogonal P (1-t) *ᵥ diracGreenVector P true (1-t) =
      (-(Real.sqrt (P.endpoint^2+1))) • diracGreenVector (diracReflectRotate P) false t := by
  let d := P.endpoint - P.x (1-t)
  let y := P.y (1-t)
  let r := Real.sqrt (diracReflectRadiusSq P (1-t))
  let a := Real.sqrt (2 * y)
  let c := Real.sqrt (P.endpoint^2+1)
  have hr : 0 < r := Real.sqrt_pos.mpr (diracReflectRadiusSq_pos ht)
  have ha : 0 < a := Real.sqrt_pos.mpr (by dsimp [y]; positivity)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hrSq : r^2 = d^2 + y^2 := Real.sq_sqrt (diracReflectRadiusSq_pos ht).le
  rw [diracGreenVector_right, diracGreenVector_left, sqrt_diracReflectRotate_height ht,
    show P.x (1-t) - P.endpoint = -d by dsimp [d]; ring]
  change (r⁻¹ • !![d,y;y,-d]) *ᵥ ![-d/a, -y/a] =
    (-c) • ![(c*a/r)⁻¹, 0]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals field_simp [hr.ne', ha.ne', hc.ne']
  all_goals nlinarith

private theorem diracResolventKernel_eq_vecMulVec (P : DiracPath) {s t : ℝ}
    (hs : 0 < P.y s) (ht : 0 < P.y t) :
    diracResolventKernel P (s,t) =
      if s<t then Matrix.vecMulVec (diracGreenVector P false s) (diracGreenVector P true t)
      else Matrix.vecMulVec (diracGreenVector P true s) (diracGreenVector P false t) := by
  ext i j
  rw [diracResolventKernel_eq_greenVectors P hs ht]
  split <;> rfl

/-- The exact off-diagonal Green-kernel symmetry in Li–Valkó v1,
Lemma 41, after time reflection and pointwise orthogonal conjugation. -/
theorem diracResolventKernel_reflectRotate {P : DiracPath} {s t : ℝ} (hst : s ≠ t)
    (hs : 0 < P.y (1-s)) (ht : 0 < P.y (1-t)) :
    diracResolventKernel (diracReflectRotate P) (s,t) =
      diracReflectOrthogonal P (1-s) * diracResolventKernel P (1-s,1-t) *
        (diracReflectOrthogonal P (1-t))ᵀ := by
  have hc : Real.sqrt (P.endpoint^2+1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [diracResolventKernel_eq_vecMulVec _ (diracReflectRotate_height_pos hs) (diracReflectRotate_height_pos ht),
    diracResolventKernel_eq_vecMulVec P hs ht]
  have hCancel (u v : Fin 2 → ℝ) :
      Matrix.vecMulVec ((-(Real.sqrt (P.endpoint^2+1))) • u)
          ((-(Real.sqrt (P.endpoint^2+1))⁻¹) • v) = Matrix.vecMulVec u v := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc]
  have hCancel' (u v : Fin 2 → ℝ) :
      Matrix.vecMulVec ((-(Real.sqrt (P.endpoint^2+1))⁻¹) • u)
          ((-(Real.sqrt (P.endpoint^2+1))) • v) = Matrix.vecMulVec u v := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hc]
  rcases lt_or_gt_of_ne hst with h | h
  · rw [ite_eq_left h, ite_eq_right (by linarith : ¬ 1-s < 1-t), Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, diracReflectOrthogonal_mul_right hs,
      diracReflectOrthogonal_mul_left ht, hCancel]
  · rw [ite_eq_right h.not_gt, ite_eq_left (by linarith : 1-s < 1-t), Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, diracReflectOrthogonal_mul_left hs,
      diracReflectOrthogonal_mul_right ht, hCancel']

/-- The trace integrand also transforms by reflection, with the same
sign and without needing to choose a diagonal kernel representative. -/
theorem diracTraceIntegrand_reflectRotate {P : DiracPath} {t : ℝ} (ht : 0 < P.y (1-t)) :
    diracTraceIntegrand (diracReflectRotate P) t = diracTraceIntegrand P (1-t) := by
  change (P.endpoint - (P.endpoint^2+1)*(P.endpoint - P.x (1-t))/diracReflectRadiusSq P (1-t) -
      P.endpoint) / (2*((P.endpoint^2+1)*P.y (1-t)/diracReflectRadiusSq P (1-t))) =
    (P.x (1-t) - P.endpoint)/(2*P.y (1-t))
  field_simp [(diracReflectRadiusSq_pos ht).ne', ht.ne',
    show P.endpoint^2+1 ≠ 0 by positivity]
  ring

end SineBetaMom

end
