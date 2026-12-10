module

public import SineBetaMom.KNChart
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace SineBetaMom

/-- The coordinate line through a point of the real spectral or coefficient
chart. It is parameterized so its velocity is the corresponding basis vector. -/
noncomputable def knCoordinateLine {n : ℕ} (x : KNChart n) (i : KNChartIndex n) (t : ℝ) :
    KNChart n := x + t • Pi.single i 1

@[simp] theorem knCoordinateLine_zero {n : ℕ} (x : KNChart n) (i : KNChartIndex n) :
    knCoordinateLine x i 0 = x := by simp [knCoordinateLine]

theorem knCoordinateLine_apply {n : ℕ} (x : KNChart n) (i j : KNChartIndex n) (t : ℝ) :
    knCoordinateLine x i t j = x j + if j = i then t else 0 := by
  unfold knCoordinateLine
  change x j + t * (Pi.single i (1 : ℝ) : KNChart n) j = _
  by_cases h : j = i
  · subst j; simp
  · rw [Pi.single_eq_of_ne h, ite_eq_right h]; ring

theorem hasDerivAt_knCoordinateLine {n : ℕ} (x : KNChart n) (i : KNChartIndex n) :
    HasDerivAt (knCoordinateLine x i) (Pi.single i 1) 0 := by
  change HasDerivAt (fun t : ℝ => x + t • (Pi.single i 1 : KNChart n)) (Pi.single i 1) 0
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : KNChart n)).const_add x

theorem hasDerivAt_knCoordinateLine_apply {n : ℕ} (x : KNChart n) (i j : KNChartIndex n) :
    HasDerivAt (fun t => knCoordinateLine x i t j) (if j = i then 1 else 0) 0 := by
  by_cases h : j = i
  · simp only [knCoordinateLine_apply, h, ite_true]
    exact (hasDerivAt_id (0 : ℝ)).const_add _
  · simp only [knCoordinateLine_apply, h, ite_false, add_zero]
    exact hasDerivAt_const _ _

/-- Rows of the complex moment derivative correspond to real input directions
and columns to complex moment components. -/
noncomputable def knMomentDifferential {n : ℕ} (F : KNChart n → KNChartIndex n → ℂ) (x : KNChart n) :
    Matrix (KNChartIndex n) (KNChartIndex n) ℂ :=
  Matrix.of fun i j => (fderiv ℝ F x (Pi.single i 1)) j

theorem knMomentDifferential_apply_of_hasDerivAt {n : ℕ}
    {F : KNChart n → KNChartIndex n → ℂ} {x : KNChart n}
    (hF : DifferentiableAt ℝ F x) {i j : KNChartIndex n} {d : ℂ}
    (h : HasDerivAt (fun t => F (knCoordinateLine x i t) j) d 0) :
    knMomentDifferential F x i j = d := by
  have hF' : HasFDerivAt F (fderiv ℝ F x) (knCoordinateLine x i 0) := by
    simpa only [knCoordinateLine_zero] using hF.hasFDerivAt
  have h₁ := hF'.comp_hasDerivAt 0 (hasDerivAt_knCoordinateLine x i)
  let P : (KNChartIndex n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  have h₂ := P.hasFDerivAt.comp_hasDerivAt 0 h₁
  change (fderiv ℝ F x (Pi.single i 1)) j = d
  exact h₂.deriv.symm.trans h.deriv

private theorem complexDifferential_comp_eq_mul {n : ℕ}
    {F : KNChart n → KNChartIndex n → ℂ} {A : KNChart n → KNChart n} {x : KNChart n}
    (hF : DifferentiableAt ℝ F (A x)) (hA : DifferentiableAt ℝ A x) :
    knMomentDifferential (F ∘ A) x =
      (LinearMap.toMatrix' (fderiv ℝ A x : KNChart n →ₗ[ℝ] KNChart n)).transpose.map
        (Complex.ofRealHom : ℝ → ℂ) * knMomentDifferential F (A x) := by
  classical
  ext i j
  let v := fderiv ℝ A x (Pi.single i 1)
  have hV : v = ∑ k : KNChartIndex n, (v k) • Pi.single k 1 := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [knMomentDifferential, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply, fderiv_comp x hF hA, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ F (A x) v) j = _
  conv_lhs => rw [hV]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1

/-- The chain-rule determinant factors through the real change of chart,
even though the intermediate moment matrix has complex entries. -/
theorem norm_det_knMomentDifferential_comp {n : ℕ}
    {F : KNChart n → KNChartIndex n → ℂ} {A : KNChart n → KNChart n} {x : KNChart n}
    (hF : DifferentiableAt ℝ F (A x)) (hA : DifferentiableAt ℝ A x) :
    ‖(knMomentDifferential (F ∘ A) x).det‖ =
      |(fderiv ℝ A x).det| * ‖(knMomentDifferential F (A x)).det‖ := by
  rw [complexDifferential_comp_eq_mul hF hA, Matrix.det_mul, norm_mul]
  change ‖((Complex.ofRealHom).mapMatrix
    (LinearMap.toMatrix' (fderiv ℝ A x : KNChart n →ₗ[ℝ] KNChart n)).transpose).det‖ *
    ‖(knMomentDifferential F (A x)).det‖ = _
  rw [← RingHom.map_det, Matrix.det_transpose, LinearMap.det_toMatrix']
  simp [Complex.norm_real, Real.norm_eq_abs]

theorem norm_det_submatrix_complex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e₁ e₂ : ι ≃ κ) (A : Matrix κ κ ℂ) :
    ‖(A.submatrix e₁ e₂).det‖ = ‖A.det‖ := by
  have h : e₂ = e₁.trans (e₁.symm.trans e₂) := by ext; simp
  rw [h]
  change ‖((A.submatrix id (e₁.symm.trans e₂)).submatrix e₁ e₁).det‖ = _
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute', norm_mul]
  have hSign : ‖((Equiv.Perm.sign (e₁.symm.trans e₂) : ℤ) : ℂ)‖ = 1 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_unit_intCast]
  rw [hSign, one_mul]

end SineBetaMom

end
