module

public import SineBetaMom.VerblunskyDiskLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-! Real-parameter specialization of Li--Valkó, arXiv:2108.11039v1,
Definition 4, equations (25),(26), Definition 10, equation (30), and Fact 30.
The disk parameter below is `a`, so that the source calls its law Θ(a+1,δ).
The terminal measure is relative to Haar probability, not angular Lebesgue. -/

/-- The constant in the planar density of Θ(a+1,δ), for real δ. -/
noncomputable def cjThetaConstant (a δ : ℝ) : ℝ :=
  Real.Gamma (a / 2 + δ + 1) ^ 2 /
    (Real.pi * Real.Gamma (a / 2) * Real.Gamma (a / 2 + 2 * δ + 1))

/-- The density in (25), without its open-disk indicator. -/
noncomputable def cjThetaDensity (a δ : ℝ) (z : ℂ) : ℝ :=
  cjThetaConstant a δ * (1 - ‖z‖ ^ 2) ^ (a / 2 - 1) * ‖1 - z‖ ^ (2 * δ)

/-- The literal disk density from Definition 4 at real δ. -/
noncomputable def cjThetaLaw (a δ : ℝ) : Measure ℂ :=
  (volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
    (fun z => ENNReal.ofReal (cjThetaDensity a δ z))

/-- The terminal constant in (26), relative to Haar probability. -/
noncomputable def cjThetaTerminalConstant (δ : ℝ) : ℝ :=
  Real.Gamma (1 + δ) ^ 2 / Real.Gamma (1 + 2 * δ)

noncomputable def cjThetaTerminalLaw (δ : ℝ) : Measure ℂ :=
  uniformUnitPoint.withDensity
    (fun z => ENNReal.ofReal (cjThetaTerminalConstant δ * ‖1 - z‖ ^ (2 * δ)))

/-- Definition 29's beta-prime density, without the positive-half-line indicator. -/
noncomputable def cjBetaPrimeDensity (s t x : ℝ) : ℝ :=
  Real.Gamma (s + t) / (Real.Gamma s * Real.Gamma t) *
    x ^ (s - 1) * (1 + x) ^ (-(s + t))

noncomputable def cjBetaPrimeLaw (s t : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (cjBetaPrimeDensity s t x))

/-- Definition 10's unscaled Pearson-IV density, with skew parameter zero. -/
noncomputable def cjPearsonDensity (m x : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * m - 2) * Real.Gamma m ^ 2 /
    (Real.pi * Real.Gamma (2 * m - 1)) * (1 + x ^ 2) ^ (-m)

noncomputable def cjPearsonLaw (m : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (cjPearsonDensity m x))

instance cjBetaPrimeLaw_sFinite (s t : ℝ) : SFinite (cjBetaPrimeLaw s t) := by
  unfold cjBetaPrimeLaw
  infer_instance

instance cjPearsonLaw_sFinite (m : ℝ) : SFinite (cjPearsonLaw m) := by
  unfold cjPearsonLaw
  infer_instance

/-- The complex increment in Fact 30; its imaginary part is `-v`. -/
noncomputable def cjAffineIncrement (z : ℂ) : ℂ := 2 * z / (1 - z)

noncomputable def cjHyperbolicCoordinates (z : ℂ) : ℝ × ℝ :=
  (1 + (cjAffineIncrement z).re,
    -(cjAffineIncrement z).im / (2 + (cjAffineIncrement z).re))

/-- Inverse coordinates `(y,t)=(1+w,v/(2+w))`, with `y>0`. -/
noncomputable def cjHyperbolicInverse (y t : ℝ) : ℂ :=
  ⟨1 - 2 / ((1 + y) * (1 + t ^ 2)), -2 * t / ((1 + y) * (1 + t ^ 2))⟩

theorem cjHyperbolicInverse_eq (y t : ℝ) (hy : 1 + y ≠ 0) :
    cjHyperbolicInverse y t = 1 - 2 / (((1 + y : ℝ) : ℂ) * (1 - (t : ℂ) * Complex.I)) := by
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext <;>
    simp [cjHyperbolicInverse, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    field_simp

theorem cjHyperbolicInverse_norm_sub_one_sq (y t : ℝ) (hy : 1 + y ≠ 0) :
    ‖1 - cjHyperbolicInverse y t‖ ^ 2 = 4 / ((1 + y) ^ 2 * (1 + t ^ 2)) := by
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, cjHyperbolicInverse]
  field_simp
  ring

theorem cjHyperbolicInverse_one_sub_norm_sq (y t : ℝ) (hy : 1 + y ≠ 0) :
    1 - ‖cjHyperbolicInverse y t‖ ^ 2 = 4 * y / ((1 + y) ^ 2 * (1 + t ^ 2)) := by
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, cjHyperbolicInverse]
  field_simp
  ring

theorem cjHyperbolicInverse_mem_disk {y : ℝ} (hy : 0 < y) (t : ℝ) :
    cjHyperbolicInverse y t ∈ Metric.ball (0 : ℂ) 1 := by
  have h := cjHyperbolicInverse_one_sub_norm_sq y t (by positivity)
  have hp : 0 < 4 * y / ((1 + y) ^ 2 * (1 + t ^ 2)) := by positivity
  simp only [Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (cjHyperbolicInverse y t)]

/-- The inverse gives exactly the source increment `w-i v`. -/
theorem cjAffineIncrement_inverse (y t : ℝ) (hy : 1 + y ≠ 0) :
    cjAffineIncrement (cjHyperbolicInverse y t) =
      ((y - 1 : ℝ) : ℂ) - (((1 + y) * t : ℝ) : ℂ) * Complex.I := by
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  apply Complex.ext <;>
    simp [cjAffineIncrement, cjHyperbolicInverse, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] <;> field_simp <;> ring

theorem cjHyperbolicCoordinates_inverse (y t : ℝ) (hy : 1 + y ≠ 0) :
    cjHyperbolicCoordinates (cjHyperbolicInverse y t) = (y, t) := by
  rw [cjHyperbolicCoordinates, cjAffineIncrement_inverse y t hy]
  apply Prod.ext
  · simp
  · simp
    rw [show 2 + (y - 1) = 1 + y by ring]
    exact mul_div_cancel_left₀ t hy

/-- Absolute planar Jacobian of the inverse chart. -/
noncomputable def cjHyperbolicJacobian (y t : ℝ) : ℝ :=
  4 / ((1 + y) ^ 3 * (1 + t ^ 2) ^ 2)

private theorem cj_density_rpow_identity (a δ y t : ℝ) (hy : 0 < y) :
    (4 * y / ((1 + y) ^ 2 * (1 + t ^ 2))) ^ (a / 2 - 1) *
      (4 / ((1 + y) ^ 2 * (1 + t ^ 2))) ^ δ *
      (4 / ((1 + y) ^ 3 * (1 + t ^ 2) ^ 2)) =
      (2 : ℝ) ^ (a + 2 * δ) * y ^ (a / 2 - 1) *
        (1 + y) ^ (-(a + 2 * δ + 1)) * (1 + t ^ 2) ^ (-(a / 2 + δ + 1)) := by
  have hY : 0 < 1 + y := by positivity
  have hT : 0 < 1 + t ^ 2 := by positivity
  simp only [Real.div_rpow (by positivity : (0 : ℝ) ≤ 4 * y)
      (by positivity : (0 : ℝ) ≤ (1 + y) ^ 2 * (1 + t ^ 2)),
    Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4)
      (by positivity : (0 : ℝ) ≤ (1 + y) ^ 2 * (1 + t ^ 2)),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hy.le,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ (1 + y) ^ 2) hT.le,
    ← Real.rpow_natCast_mul hY.le, Real.rpow_neg hY.le, Real.rpow_neg hT.le]
  have h4 : (4 : ℝ) ^ (a / 2 - 1) * (4 : ℝ) ^ δ * 4 = (2 : ℝ) ^ (a + 2 * δ) := by
    have h := (Real.rpow_add (by norm_num : (0 : ℝ) < 4)
      (a / 2 - 1 + δ) 1).symm
    rw [Real.rpow_one] at h
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), h]
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hYpow : (1 + y) ^ (2 * (a / 2 - 1)) * (1 + y) ^ (2 * δ) * (1 + y) ^ 3 =
      (1 + y) ^ (a + 2 * δ + 1) := by
    rw [← Real.rpow_natCast (1 + y) 3, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hTpow : (1 + t ^ 2) ^ (a / 2 - 1) * (1 + t ^ 2) ^ δ * (1 + t ^ 2) ^ 2 =
      (1 + t ^ 2) ^ (a / 2 + δ + 1) := by
    rw [← Real.rpow_natCast (1 + t ^ 2) 2, ← Real.rpow_add hT, ← Real.rpow_add hT]
    congr 1
    ring
  rw [← h4, ← hYpow, ← hTpow]
  field_simp
  ring

/-- Exact factorization of the transformed density in Fact 30, for real δ.
This identity includes both source normalization constants. -/
theorem cjThetaDensity_inverse_mul_jacobian {a δ y : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hy : 0 < y) (t : ℝ) :
    cjThetaDensity a δ (cjHyperbolicInverse y t) * cjHyperbolicJacobian y t =
      cjBetaPrimeDensity (a / 2) (a / 2 + 2 * δ + 1) y *
        cjPearsonDensity (a / 2 + δ + 1) t := by
  have hG : Real.Gamma (a + 2 * δ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hn := Real.rpow_natCast_mul (norm_nonneg (1 - cjHyperbolicInverse y t)) 2 δ
  norm_num only [Nat.cast_ofNat] at hn
  unfold cjThetaDensity cjHyperbolicJacobian
  rw [hn,
    cjHyperbolicInverse_norm_sub_one_sq y t (by positivity),
    cjHyperbolicInverse_one_sub_norm_sq y t (by positivity)]
  rw [mul_assoc (cjThetaConstant a δ), mul_assoc (cjThetaConstant a δ),
    cj_density_rpow_identity a δ y t hy]
  unfold cjBetaPrimeDensity cjPearsonDensity cjThetaConstant
  rw [show a / 2 + (a / 2 + 2 * δ + 1) = a + 2 * δ + 1 by ring,
    show 2 * (a / 2 + δ + 1) - 2 = a + 2 * δ by ring,
    show 2 * (a / 2 + δ + 1) - 1 = a + 2 * δ + 1 by ring]
  field_simp [hG]

end SineBetaMom

end
