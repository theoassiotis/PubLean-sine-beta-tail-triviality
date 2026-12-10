module

public import SineBetaMom.VerblunskyPolarMoment
public import SineBetaMom.CosineLaplace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open ProbabilityTheory

namespace SineBetaMom

/-- The exact coefficient transform used in the proof of CMN Proposition 2.5.
The planar density reduces to a beta radial integral and a cosine Laplace
integral. The latter is evaluated by its recurrence and Euler's Gamma limit. -/
theorem verblunskyMixedTransform : VerblunskyMixedTransform := by
  intro β hβ j s t hs
  let b := β*((j:ℝ)+1)/2
  let p := 2*b+s
  let u := 1+p/2
  let C := b/Real.pi*beta (b+s+1) b*(2:ℝ)^p
  let D : ℂ :=
    Complex.Gamma ((u:ℂ)+Complex.I*(t:ℂ)/2) *
      Complex.Gamma ((u:ℂ)-Complex.I*(t:ℂ)/2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hRat := cosineLaplace_ratio_eq_coefficientGamma hp t
  have hZero : 0 < cosineLaplace p 0 := by
    rw [cosineLaplace_zero hp.le]
    exact beta_pos (by positivity) (by norm_num)
  have hC : cosineLaplace p t =
      (coefficientGammaTransform u 0 t).re * cosineLaplace p 0 :=
    (div_eq_iff hZero.ne').mp hRat
  have hDenEq : coefficientGammaTransform u 0 t = (((Real.Gamma u)^2 : ℝ):ℂ) / D := by
    simp only [coefficientGammaTransform, Complex.ofReal_zero, add_zero, zero_add, zero_sub,
      neg_div, ← sub_eq_add_neg, Complex.Gamma_ofReal, Complex.ofReal_mul, pow_two, D]
  have hDenEq' : coefficientGammaTransform (1+b) s t =
      ((Real.Gamma (1+b)*Real.Gamma (1+b+s) : ℝ):ℂ) / D := by
    have h₁ : (((1+b:ℝ):ℂ)+((s:ℂ)+Complex.I*(t:ℂ))/2) = (u:ℂ)+Complex.I*(t:ℂ)/2 := by
      dsimp [u,p]
      push_cast
      ring
    have h₂ : (((1+b:ℝ):ℂ)+((s:ℂ)-Complex.I*(t:ℂ))/2) = (u:ℂ)-Complex.I*(t:ℂ)/2 := by
      dsimp [u,p]
      push_cast
      ring
    simp only [coefficientGammaTransform, h₁, h₂, ← Complex.ofReal_add, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, D]
  have hDup := Real.Gamma_mul_Gamma_add_half_of_pos (s := (p+1)/2) (by positivity)
  rw [show (p+1)/2+1/2=u by dsimp [u]; ring,
    show 2*((p+1)/2)=p+1 by ring, show 1-(p+1) = -p by ring] at hDup
  have hA : beta ((p+1)/2) (1/2)*(Real.Gamma u)^2 =
      Real.Gamma (p+1)*(2:ℝ)^(-p)*Real.pi := by
    unfold beta
    rw [Real.Gamma_one_half_eq, show (p+1)/2+1/2=u by dsimp [u]; ring]
    have h1 := (Real.Gamma_pos_of_pos hu).ne'
    calc
      _ = (Real.Gamma ((p+1)/2) * Real.Gamma u)*Real.sqrt Real.pi := by field_simp [h1]
      _ = _ := by rw [hDup, mul_assoc, ← pow_two, Real.sq_sqrt Real.pi_pos.le]
  have hConst : C*cosineLaplace p 0*(Real.Gamma u)^2 =
      Real.Gamma (1+b)*Real.Gamma (1+b+s) := by
    rw [cosineLaplace_zero hp.le, mul_assoc, hA]
    have hG : Real.Gamma (p+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGammaB := Real.Gamma_add_one hb.ne'
    unfold C beta
    rw [show b+s+1+b=p+1 by dsimp [p]; ring, Real.rpow_neg two_pos.le,
      show 1+b=b+1 by ring, hGammaB, show b+s+1=b+1+s by ring]
    field_simp [hG, Real.pi_ne_zero, (Real.rpow_pos_of_pos two_pos p).ne']
  rw [integral_verblunsky_mixed_eq_cosine β hβ j s t hs]
  change C*cosineLaplace p t = (coefficientGammaTransform (1+b) s t).re
  rw [hC, hDenEq, hDenEq']
  have hMul (x : ℝ) (z : ℂ) : x*z.re = ((x:ℂ)*z).re := by
    simp [Complex.mul_re]
  rw [show C*(((↑((Real.Gamma u)^2) : ℂ)/D).re*cosineLaplace p 0) =
      (C*cosineLaplace p 0)*((↑((Real.Gamma u)^2) : ℂ)/D).re by ring,
    hMul, ← mul_div_assoc, ← Complex.ofReal_mul, hConst]

theorem verblunskyImaginaryMGF : VerblunskyImaginaryMGF :=
  verblunskyImaginaryMGF_of_mixedTransform verblunskyMixedTransform

theorem verblunskyRealMoment : VerblunskyRealMoment :=
  verblunskyRealMoment_of_mixedTransform verblunskyMixedTransform

end SineBetaMom

end
