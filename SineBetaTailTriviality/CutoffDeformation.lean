module

public import SineBetaTailTriviality.CampbellCost
public import SineBetaTailTriviality.DeformationJacobian
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Realize the rescaled cutoff as the compactly supported Lipschitz
deformation used in Lemma 2.1. -/
noncomputable def cutoffDeformation (R : ℝ) (hR : 0 < R) : CompactLipschitzDeformation where
  toFun := cutoff R
  lip := ⟨1 / R, by positivity⟩
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    change |cutoff R x - cutoff R y| ≤ 1 / R * |x - y|
    calc
      _ ≤ |x - y| / R := abs_cutoff_sub_le hR x y
      _ = _ := by ring
  radius := 2 * R
  radius_pos := by positivity
  zero_off_radius := fun _ hx => cutoff_eq_zero hR hx

@[simp] theorem cutoffDeformation_toFun (R : ℝ) (hR : 0 < R) :
    (cutoffDeformation R hR).toFun = cutoff R := rfl

@[simp] theorem cutoffDeformation_lip (R : ℝ) (hR : 0 < R) :
    ((cutoffDeformation R hR).lip : ℝ) = 1 / R := rfl

theorem cutoffDeformation_admissible_iff {R a : ℝ} (hR : 0 < R) :
    |a| * ((cutoffDeformation R hR).lip : ℝ) < 1 ↔ |a| < R := by
  simp only [cutoffDeformation_lip, mul_one_div, div_lt_one hR]

theorem deformationHomeomorph_cutoff_eq {R a : ℝ} (hR : 0 < R) (ha : |a| < R)
    (hD : |a| * ((cutoffDeformation R hR).lip : ℝ) < 1) :
    deformationHomeomorph (cutoffDeformation R hR) a hD = shiftHomeomorph R a ha := by
  ext x
  rfl

/-- The deformations in Lemma 2.1 and Proposition 2.3 give the same
configuration map, for either choice of the signed parameter. -/
theorem localizedDeformation_cutoff_eq {R a : ℝ} (hR : 0 < R) (ha : |a| < R)
    (hD : |a| * ((cutoffDeformation R hR).lip : ℝ) < 1) :
    localizedDeformation (cutoffDeformation R hR) a hD = localizedShift R a ha := by
  unfold localizedDeformation localizedShift
  rw [deformationHomeomorph_cutoff_eq hR ha hD]

theorem ae_deriv_cutoff_eq_cutoffDerivative {R : ℝ} (hR : 0 < R) :
    deriv (cutoff R) =ᵐ[volume] cutoffDerivative R :=
  (ae_hasDerivAt_cutoff hR).mono fun _ hx => hx.deriv

theorem cutoff_lipschitzWith_iff {R : ℝ} (hR : 0 < R) (K : ℝ≥0) :
    LipschitzWith K (cutoff R) ↔ 1 / R ≤ (K : ℝ) := by
  constructor
  · intro hK
    have hb := hK.dist_le_mul R (2 * R)
    have hOne : cutoff R R = 1 := cutoff_eq_one hR (by rw [abs_of_pos hR])
    have hZero : cutoff R (2 * R) = 0 := cutoff_eq_zero hR (le_abs_self _)
    rw [Real.dist_eq, Real.dist_eq, hOne, hZero, sub_zero, abs_one,
      show R - 2 * R = -R by ring, abs_neg, abs_of_pos hR] at hb
    exact (div_le_iff₀ hR).2 hb
  · intro hK
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |cutoff R x - cutoff R y| ≤ |x - y| / R := abs_cutoff_sub_le hR x y
      _ = 1 / R * |x - y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (abs_nonneg _)

/-- Lemma 2.2, with its exact squared derivative norm and sharp Lipschitz
constant as well as scale invariance of the homogeneous seminorm. -/
theorem lemma_2_2 (R : ℝ) (hR : 1 ≤ R) :
    halfSobolevEnergy (cutoff R) = halfSobolevEnergy unitCutoff ∧
      (∫ x, deriv (cutoff R) x ^ 2) = 2 / R ∧
      ∀ K : ℝ≥0, LipschitzWith K (cutoff R) ↔ 1 / R ≤ (K : ℝ) := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  refine ⟨halfSobolevEnergy_cutoff hR', ?_, cutoff_lipschitzWith_iff hR'⟩
  have heq : (fun x => deriv (cutoff R) x ^ 2) =ᵐ[volume]
      (fun x => cutoffDerivative R x ^ 2) :=
    (ae_deriv_cutoff_eq_cutoffDerivative hR').mono fun _ hx => congrArg (· ^ 2) hx
  rw [integral_congr_ae heq, integral_sq_cutoffDerivative hR']

theorem deformationPairCost_cutoff_eq (R : ℝ) (hR : 0 < R) (a : ℝ) :
    deformationPairCost (cutoffDeformation R hR) a = pairCost R a := rfl

theorem ae_deformationJacobianCost_cutoff_eq {R : ℝ} (hR : 0 < R) (a : ℝ) :
    deformationJacobianCost (cutoffDeformation R hR) a =ᵐ[volume] jacobianCost R a := by
  filter_upwards [ae_deriv_cutoff_eq_cutoffDerivative hR] with x hx
  simp only [deformationJacobianCost, cutoffDeformation_toFun, hx, jacobianCost]

/-- The first and second Campbell integrals agree when Lemma 2.1 is applied
to the rescaled cutoff. The two derivative representatives agree under
the first intensity measure. -/
theorem lintegral_configurationDeformationCost_cutoff_eq {P : PointProcess} (hI : UnitIntensity P)
    (β R a : ℝ) (hR : 0 < R) :
    (∫⁻ γ, configurationDeformationCost β (cutoffDeformation R hR) a γ ∂(P : Measure Configuration)) =
      ∫⁻ γ, configurationSymmetricCost β R a γ ∂(P : Measure Configuration) := by
  rw [lintegral_configurationDeformationCost, lintegral_configurationSymmetricCost,
    deformationPairCost_cutoff_eq, intensityMeasure_eq_volume_of_unitIntensity hI]
  rw [lintegral_congr_ae (ae_deformationJacobianCost_cutoff_eq hR a)]

end SineBetaTailTriviality

end
