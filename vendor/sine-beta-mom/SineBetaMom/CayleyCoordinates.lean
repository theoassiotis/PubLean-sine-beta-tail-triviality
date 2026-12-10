module

public import SineBetaMom.ReferenceAngleChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

open Set

namespace SineBetaMom

/-- The angle in `(0, 2π)` of the Cayley transform `(u+i)/(u-i)`. -/
noncomputable def cayleyAngle (u : ℝ) : ℝ :=
  Real.pi - 2 * Real.arctan u

/-- The inverse Cayley coordinate on the open radian chart. -/
noncomputable def cayleyCoordinate (θ : ℝ) : ℝ :=
  Real.tan ((Real.pi - θ) / 2)

theorem cayleyAngle_mem (u : ℝ) : cayleyAngle u ∈ Ioo 0 (2 * Real.pi) := by
  have hu := Real.arctan_mem_Ioo u
  unfold cayleyAngle
  exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

@[simp] theorem cayleyCoordinate_cayleyAngle (u : ℝ) :
    cayleyCoordinate (cayleyAngle u) = u := by
  unfold cayleyCoordinate cayleyAngle
  rw [show (Real.pi - (Real.pi - 2 * Real.arctan u)) / 2 = Real.arctan u by ring,
    Real.tan_arctan]

theorem cayleyAngle_cayleyCoordinate {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    cayleyAngle (cayleyCoordinate θ) = θ := by
  have h₁ : -(Real.pi / 2) < (Real.pi - θ) / 2 := by linarith [hθ.2]
  have h₂ : (Real.pi - θ) / 2 < Real.pi / 2 := by linarith [hθ.1]
  unfold cayleyAngle cayleyCoordinate
  rw [Real.arctan_tan h₁ h₂]
  ring

theorem injective_cayleyAngle : Function.Injective cayleyAngle :=
  Function.LeftInverse.injective cayleyCoordinate_cayleyAngle

theorem hasDerivAt_cayleyAngle (u : ℝ) :
    HasDerivAt cayleyAngle (-2 / (1 + u ^ 2)) u := by
  unfold cayleyAngle
  convert (hasDerivAt_const u Real.pi).sub ((Real.hasDerivAt_arctan u).const_mul 2) using 1
  ring

theorem continuous_cayleyAngle : Continuous cayleyAngle :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cayleyAngle x).continuousAt

private theorem ofReal_sub_I_ne_zero (u : ℝ) : (u : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

theorem unitPoint_cayleyAngle (u : ℝ) :
    unitPoint (cayleyAngle u) = ((u : ℂ) + Complex.I) / ((u : ℂ) - Complex.I) := by
  have hsin := Real.tan_arctan u
  rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos u).ne'] at hsin
  have hs : ((Real.sin (Real.arctan u) : ℝ) : ℂ) =
      (u : ℂ) * (Real.cos (Real.arctan u) : ℝ) := by
    exact_mod_cast hsin
  let a : ℂ := (Real.arctan u : ℂ)
  have hp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have h₁ : Complex.exp (Complex.I * a) =
      (Real.cos (Real.arctan u) : ℝ) * (1 + Complex.I * (u : ℂ)) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    ring
  have h₂ : Complex.exp (-(Complex.I * a)) =
      (Real.cos (Real.arctan u) : ℝ) * (1 - Complex.I * (u : ℂ)) := by
    rw [show -(Complex.I * a) = (-a) * Complex.I by ring, Complex.exp_mul_I]
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs]
    ring
  have he : Complex.exp (Complex.I * (cayleyAngle u : ℂ)) =
      -(Complex.exp (-(Complex.I * a)) / Complex.exp (Complex.I * a)) := by
    have harg : Complex.I * (cayleyAngle u : ℂ) =
        Complex.I * (Real.pi : ℂ) + (-(Complex.I * a) - Complex.I * a) := by
      simp only [cayleyAngle, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, a]
      ring
    rw [harg, Complex.exp_add, Complex.exp_sub, hp, neg_one_mul]
  rw [unitPoint, he]
  rw [← neg_div]
  apply (div_eq_div_iff (Complex.exp_ne_zero _) (ofReal_sub_I_ne_zero u)).2
  rw [h₁, h₂]
  linear_combination (-2 * (Real.cos (Real.arctan u) : ℝ) * (u : ℂ)) * Complex.I_sq

theorem unitPoint_principalCayleyAngle (u : ℝ) :
    unitPoint (principalAngle (cayleyAngle u)) =
      ((u : ℂ) + Complex.I) / ((u : ℂ) - Complex.I) := by
  rw [unitPoint_principalAngle, unitPoint_cayleyAngle]

private theorem norm_ofReal_sub_I (u : ℝ) : ‖(u : ℂ) - Complex.I‖ = √(1 + u ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

theorem norm_one_sub_unitPoint_cayleyAngle (u : ℝ) :
    ‖1 - unitPoint (cayleyAngle u)‖ = 2 / √(1 + u ^ 2) := by
  rw [unitPoint_cayleyAngle, one_sub_div (ofReal_sub_I_ne_zero u), norm_div, norm_ofReal_sub_I]
  congr 1
  rw [show (u : ℂ) - Complex.I - ((u : ℂ) + Complex.I) = -(2 * Complex.I) by ring,
    norm_neg, norm_mul, Complex.norm_I, mul_one]
  norm_num

theorem norm_unitPoint_cayleyAngle_sub (u v : ℝ) :
    ‖unitPoint (cayleyAngle u) - unitPoint (cayleyAngle v)‖ =
      (2 * |u - v|) / (√(1 + u ^ 2) * √(1 + v ^ 2)) := by
  rw [unitPoint_cayleyAngle, unitPoint_cayleyAngle,
    div_sub_div _ _ (ofReal_sub_I_ne_zero u) (ofReal_sub_I_ne_zero v)]
  rw [show ((u : ℂ) + Complex.I) * ((v : ℂ) - Complex.I) -
      ((u : ℂ) - Complex.I) * ((v : ℂ) + Complex.I) =
      -(2 * Complex.I * ((u : ℂ) - (v : ℂ))) by ring]
  rw [norm_div, norm_mul ((u : ℂ) - Complex.I), norm_ofReal_sub_I, norm_ofReal_sub_I,
    norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

end SineBetaMom

end
