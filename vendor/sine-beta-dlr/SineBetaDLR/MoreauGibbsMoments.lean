module

public import SineBetaDLR.CompactDomainMoreauConvex
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : E => Real.exp (-a * ‖z‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
    (b := (a : ℂ)) (by simpa using ha) 0 0).norm
  simpa [Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow] using h

/-- A Gaussian has a finite second radial moment in every finite dimension. -/
private theorem integrable_one_add_norm_sq_mul_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : E => (1 + ‖z‖ ^ 2) * Real.exp (-a * ‖z‖ ^ 2)) := by
  have hGaussian := (integrable_exp_neg_mul_norm_sq (E := E) (half_pos ha)).const_mul (1 + 2/a)
  refine hGaussian.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  let r := ‖z‖ ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have ht : 0 ≤ (a/2)*r := by positivity
  have ht' : (a/2)*r ≤ Real.exp ((a/2)*r) := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)
  have h₂ : r ≤ (2/a)*Real.exp ((a/2)*r) := by
    calc
      r = (2/a) * ((a/2)*r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)
  have h₁ : 1 ≤ Real.exp ((a/2)*r) := Real.one_le_exp ht
  have hR : 1+r ≤ (1+2/a)*Real.exp ((a/2)*r) := by
    rw [add_mul, one_mul]
    exact add_le_add h₁ h₂
  change ‖(1+r)*Real.exp (-a*r)‖ ≤ (1+2/a)*Real.exp (-(a/2)*r)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))]
  calc
    _ ≤ ((1+2/a)*Real.exp ((a/2)*r))*Real.exp (-a*r) :=
      mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- A quadratic lower bound on the potential and an affine bound on the
gradient give exactly the moment condition in Cordero–Erausquin Proposition 1. -/
theorem integrable_aboveTangent_moment_of_quadratic_lower
    {W : E → ℝ} {G : E → E} (hW : Measurable W) (hG : Measurable G) {a b C R : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hBound : ∀ z, a * ‖z‖ ^ 2 + b ≤ W z) (hGrad : ∀ z, ‖G z‖ ≤ C * (‖z‖ + R)) :
    Integrable (fun z => (1 + ‖z‖ ^ 2 + ‖G z‖ ^ 2) * Real.exp (-W z)) := by
  let B := 1 + 2 * C^2 * (1 + R^2)
  have hB : 0 ≤ B := by positivity
  have hGauss := (integrable_one_add_norm_sq_mul_gaussian (E := E) ha).const_mul
    (B * Real.exp (-b))
  refine hGauss.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  have hGr := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (add_nonneg (norm_nonneg _) hR))).mpr
    (hGrad z)
  have hSq : (‖z‖ + R)^2 ≤ 2 * (‖z‖^2 + R^2) := by nlinarith [sq_nonneg (‖z‖ - R)]
  have hPoly : 1 + ‖z‖^2 + ‖G z‖^2 ≤ B * (1 + ‖z‖^2) := by
    rw [mul_pow] at hGr
    have hGr' := hGr.trans (mul_le_mul_of_nonneg_left hSq (sq_nonneg C))
    have hRem : 0 ≤ 2 * C^2 * (1 + R^2 * ‖z‖^2) := by positivity
    dsimp [B]
    linarith only [hGr', hRem]
  have hExp : Real.exp (-W z) ≤ Real.exp (-b) * Real.exp (-a*‖z‖^2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hBound z])
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (B * (1 + ‖z‖^2)) * (Real.exp (-b) * Real.exp (-a*‖z‖^2)) :=
      mul_le_mul hPoly hExp (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- The moment estimate for the actual Moreau envelope and its gradient. -/
theorem CompactDomainPotential.integrable_aboveTangent_moment_of_moreau [CompleteSpace E]
    {V : E → EReal} {K : Set E} {M m R : ℝ} (hV : CompactDomainPotential V K M)
    (hConvex : ConvexOn ℝ {w | V w ≠ ⊤} (fun w => (V w).toReal)) (hm : 0 < m)
    (hR : 0 ≤ R) (hK : ∀ p ∈ K, ‖p‖ ≤ R) :
    Integrable (fun z => (1 + ‖z‖ ^ 2 + ‖gradient (compactMoreauRealEnvelope V m) z‖ ^ 2) *
      Real.exp (-compactMoreauRealEnvelope V m z)) := by
  have hGrad (z : E) := hV.gradient_envelope hConvex hm z
  have hCont : Continuous (compactMoreauRealEnvelope V m) :=
    continuous_iff_continuousAt.mpr fun z => (hV.hasGradientAt_envelope hConvex hm z).continuousAt
  have hGL := continuous_gradient_envelope hV hConvex hm
  refine integrable_aboveTangent_moment_of_quadratic_lower hCont.measurable hGL.measurable
    (by positivity : 0 < m/4) hm.le hR (b := M-(m/2)*R^2) ?_ ?_
  · intro z
    have hq := hV.envelope_quadratic_lower_bound hm.le hK z
    rw [hV.envelope_eq_coe_real hm.le] at hq
    have hq' := EReal.coe_le_coe_iff.mp hq
    have hSq : ‖z‖^2/2 - R^2 ≤ (max 0 (‖z‖-R))^2 := by
      by_cases h : R ≤ ‖z‖
      · rw [max_eq_right (sub_nonneg.mpr h)]
        nlinarith [sq_nonneg (‖z‖ - 2*R)]
      · rw [max_eq_left (by linarith)]
        nlinarith [sq_le_sq₀ (norm_nonneg z) hR |>.mpr (le_of_not_ge h), sq_nonneg R]
    have h := mul_le_mul_of_nonneg_left hSq (show 0 ≤ m/2 by positivity)
    linarith
  · intro z
    rw [hGrad z, norm_smul, Real.norm_of_nonneg hm.le]
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact (norm_sub_le _ _).trans (add_le_add_right (hK _ (hV.prox_mem m z)) _)

end
end SineBetaDLR
end
