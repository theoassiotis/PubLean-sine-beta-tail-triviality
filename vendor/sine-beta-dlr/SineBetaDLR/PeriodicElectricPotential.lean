module

public import SineBetaDLR.PeriodicEnergy
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace SineBetaDLR

noncomputable section

/-- The analytic factor in the Green kernel of the cylinder of circumference `p`. -/
def periodicSineFactor (p : ℝ) (z : ℂ) : ℂ :=
  2 * Complex.sin (((Real.pi / p : ℝ) : ℂ) * z)

def periodicComplexKernel (p : ℝ) (z : ℂ) : ℝ :=
  -Real.log ‖periodicSineFactor p z‖

theorem analyticAt_periodicSineFactor (p : ℝ) (z : ℂ) :
    AnalyticAt ℂ (periodicSineFactor p) z := by
  unfold periodicSineFactor
  fun_prop

theorem periodicSineFactor_eq_zero_iff {p : ℝ} (hp : 0 < p) (z : ℂ) :
    periodicSineFactor p z = 0 ↔ ∃ k : ℤ, z = (k : ℂ) * (p : ℂ) := by
  unfold periodicSineFactor
  rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℂ) ≠ 0), Complex.sin_eq_zero_iff]
  have hP : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp_rw [Complex.ofReal_div]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply (mul_right_inj' hπ).mp
    calc
      (Real.pi : ℂ) * z = ((Real.pi : ℂ) / (p : ℂ) * z) * (p : ℂ) := by field_simp
      _ = (k : ℂ) * (Real.pi : ℂ) * (p : ℂ) := by rw [hk]
      _ = (Real.pi : ℂ) * ((k : ℂ) * (p : ℂ)) := by ring
  · rintro ⟨k, rfl⟩
    exact ⟨k, by field_simp⟩

theorem harmonicAt_periodicComplexKernel {p : ℝ} {z : ℂ}
    (hz : periodicSineFactor p z ≠ 0) : InnerProductSpace.HarmonicAt (periodicComplexKernel p) z :=
  ((analyticAt_periodicSineFactor p z).harmonicAt_log_norm hz).neg

theorem periodicComplexKernel_periodic {p : ℝ} (hp : 0 < p) :
    Function.Periodic (periodicComplexKernel p) (p : ℂ) := by
  intro z
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hz : ((Real.pi / p : ℝ) : ℂ) * (z + (p : ℂ)) =
      ((Real.pi / p : ℝ) : ℂ) * z + (Real.pi : ℂ) := by
    rw [Complex.ofReal_div]
    field_simp
  unfold periodicComplexKernel periodicSineFactor
  rw [hz, Complex.sin_add_pi, mul_neg, norm_neg]

theorem periodicComplexKernel_on_axis (p x : ℝ) :
    periodicComplexKernel p (x : ℂ) = periodicLogSineKernel p x := by
  unfold periodicComplexKernel periodicSineFactor periodicLogSineKernel
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, show Real.pi / p * x = Real.pi * x / p by ring]

/-- The entire function obtained by removing the simple zero at the pole. -/
def periodicSineRegularFactor (p : ℝ) : ℂ → ℂ :=
  dslope (periodicSineFactor p) 0

theorem analyticAt_periodicSineRegularFactor (p : ℝ) (z : ℂ) :
    AnalyticAt ℂ (periodicSineRegularFactor p) z :=
  (analyticAt_periodicSineFactor p z).dslope 0

theorem periodicSineFactor_eq_mul_regular (p : ℝ) (z : ℂ) :
    periodicSineFactor p z = z * periodicSineRegularFactor p z := by
  simpa [periodicSineRegularFactor, periodicSineFactor, smul_eq_mul] using
    (sub_smul_dslope (periodicSineFactor p) 0 z).symm

theorem periodicSineRegularFactor_zero (p : ℝ) :
    periodicSineRegularFactor p 0 = ((2 * Real.pi / p : ℝ) : ℂ) := by
  rw [periodicSineRegularFactor, dslope_same]
  have h := (Complex.hasDerivAt_sin (((Real.pi / p : ℝ) : ℂ) * 0)).comp 0
    ((hasDerivAt_id (0 : ℂ)).const_mul ((Real.pi / p : ℝ) : ℂ))
  have h' : HasDerivAt (periodicSineFactor p) (2 * ((Real.pi / p : ℝ) : ℂ)) 0 := by
    convert h.const_mul (2 : ℂ) using 1
    · funext z
      simp [periodicSineFactor]
    · simp
  rw [h'.deriv]
  push_cast
  ring

/-- The smooth local part of the single-pole Green kernel. -/
def periodicRegularKernel (p : ℝ) (z : ℂ) : ℝ :=
  -Real.log ‖periodicSineRegularFactor p z‖

theorem periodicRegularKernel_zero {p : ℝ} (hp : 0 < p) :
    periodicRegularKernel p 0 = periodicNormalization p := by
  unfold periodicRegularKernel periodicNormalization
  rw [periodicSineRegularFactor_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi / p),
    ← Real.log_inv, inv_div]

theorem harmonicAt_periodicRegularKernel_zero {p : ℝ} (hp : 0 < p) :
    InnerProductSpace.HarmonicAt (periodicRegularKernel p) 0 := by
  apply ((analyticAt_periodicSineRegularFactor p 0).harmonicAt_log_norm ?_).neg
  rw [periodicSineRegularFactor_zero]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem periodicComplexKernel_eq_log_add_regular {p : ℝ} {z : ℂ}
    (hz : periodicSineFactor p z ≠ 0) :
    periodicComplexKernel p z = -Real.log ‖z‖ + periodicRegularKernel p z := by
  rw [periodicSineFactor_eq_mul_regular] at hz
  obtain ⟨hz₀, hr₀⟩ := mul_ne_zero_iff.mp hz
  unfold periodicComplexKernel periodicRegularKernel
  rw [periodicSineFactor_eq_mul_regular, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz₀)
    (norm_ne_zero_iff.mpr hr₀)]
  ring

/-- Neutral periodic potential for the labelled `N`-point cell. The slope of
the background is `π` because the period is `N`. -/
def periodicElectricPotential {N : ℕ} (u : Fin N → ℝ) (z : ℂ) : ℝ :=
  (∑ i, periodicComplexKernel (N : ℝ) (z - (u i : ℂ))) + Real.pi * |z.im|

theorem periodicElectricPotential_periodic {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    Function.Periodic (periodicElectricPotential u) (N : ℂ) := by
  intro z
  unfold periodicElectricPotential
  have h i : periodicComplexKernel (N : ℝ) (z + (N : ℂ) - (u i : ℂ)) =
      periodicComplexKernel (N : ℝ) (z - (u i : ℂ)) := by
    rw [show z + (N : ℂ) - (u i : ℂ) = z - (u i : ℂ) + (((N : ℝ) : ℂ)) by push_cast; ring]
    exact periodicComplexKernel_periodic (Nat.cast_pos.mpr hN) _
  simp [h]

theorem periodicElectricPotential_on_axis {N : ℕ} (u : Fin N → ℝ) (x : ℝ) :
    periodicElectricPotential u (x : ℂ) =
      ∑ i, periodicLogSineKernel (N : ℝ) (x - u i) := by
  unfold periodicElectricPotential
  simp_rw [Complex.ofReal_im, abs_zero, mul_zero, add_zero, ← Complex.ofReal_sub,
    periodicComplexKernel_on_axis]

theorem integral_periodicElectricPotential_on_axis {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    (∫ x in Ico 0 (N : ℝ), periodicElectricPotential u (x : ℂ)) = 0 := by
  have hEven (x y : ℝ) : periodicLogSineKernel (N : ℝ) (x - y) =
      periodicLogSineKernel (N : ℝ) (y - x) := by
    rw [← periodicLogSineKernel_even (N : ℝ) (y - x), neg_sub]
  simp_rw [periodicElectricPotential_on_axis, hEven _ (u _)]
  rw [integral_finsetSum]
  · simp_rw [periodicLogSineKernel_point_background _ (Nat.cast_pos.mpr hN), Finset.sum_const_zero]
  · intro i hi
    have hV := periodicLogSineKernel_intervalIntegrable (N : ℝ) (Nat.cast_pos.mpr hN)
      (u i-N) (u i)
    have hI : IntervalIntegrable (fun x => periodicLogSineKernel (N : ℝ) (u i - x))
        volume 0 (N : ℝ) := by
      have h := hV.comp_sub_left (u i)
      simpa only [sub_sub_cancel, sub_self] using h.symm
    exact hI.1.congr_set_ae (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)

end

end SineBetaDLR

end
