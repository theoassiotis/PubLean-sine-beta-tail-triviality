module

public import SineBetaMom.HyperbolicReflectedRotationStep
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity

@[expose] public section

namespace SineBetaMom

private theorem norm_rotation_remainder_quadratic (u : ℝ) (h : ℂ) (hSmall : ‖h‖ ≤ 1/4) :
    let d := hyperbolicRotationDenominator u
    let T := hyperbolicRotationComplexMultiplier u
    let R := hyperbolicRotationComplexQuadratic u
    ‖T*h/(1+h/d) - (T*h+R*h^2)‖ ≤ 2*‖h‖^3 := by
  intro d T R
  let k := h/d
  have hd : d ≠ 0 := hyperbolicRotationDenominator_ne u
  have hk : ‖k‖ ≤ ‖h‖ := by
    unfold k
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hyperbolicRotationDenominator_norm_ge u)
  have hDen : 1/2 ≤ ‖1+k‖ := by
    have h := norm_sub_le (1+k) k
    rw [add_sub_cancel_right,norm_one] at h
    linarith only [h,hk,hSmall]
  have hDenPos : 0 < ‖1+k‖ := by linarith
  have hDenNe : 1+k ≠ 0 := norm_pos_iff.mp hDenPos
  have hR : R*h^2 = -T*h*k := by
    change (-T/d)*h^2 = -T*h*(h/d)
    field_simp [hd]
  have hEq : T*h/(1+k) - (T*h+R*h^2) = T*h*k^2/(1+k) := by
    rw [hR]
    field_simp [hDenNe]
    ring
  change ‖T*h/(1+k) - (T*h+R*h^2)‖ ≤ 2*‖h‖^3
  rw [hEq,norm_div,norm_mul,norm_mul,norm_hyperbolicRotationComplexMultiplier,one_mul,norm_pow]
  apply (div_le_iff₀ hDenPos).mpr
  calc
    _ ≤ ‖h‖ * ‖h‖^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hk 2) (norm_nonneg _)
    _ = ‖h‖^3 := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hDen (by positivity : 0 ≤ 2*‖h‖^3)
      linarith only [h]

/-- A uniform second-order expansion of the actual reflected Möbius step,
with a cubic bound independent of the current state and endpoint. -/
theorem norm_hyperbolicRotationComplexStep_taylor {q x y a v : ℝ} (hy : 0 < y)
    (hSmall : |a|+|v| ≤ 1/16) :
    let u := (q-x)/y
    let T := hyperbolicRotationComplexMultiplier u
    let R := hyperbolicRotationComplexQuadratic u
    let l : ℂ := ⟨-a,v⟩
    let j : ℂ := ⟨0,v^2/2⟩
    ‖hyperbolicRotationComplexStep q x y a v - (T*l+T*j+R*l^2)‖ ≤
      20*(|a|+|v|)^3 := by
  intro u T R l j
  let s := |a|+|v|
  let h : ℂ := ⟨-a,Real.exp v-1⟩
  let Z := hyperbolicRotationComplexStep q x y a v
  have hs : 0 ≤ s := by unfold s; positivity
  have hv : |v| ≤ s := le_add_of_nonneg_left (abs_nonneg _)
  have hv₁ : |v| ≤ 1 := hv.trans (hSmall.trans (by norm_num))
  have hH : ‖h‖ ≤ 2*s := by
    apply (Complex.norm_le_abs_re_add_abs_im h).trans
    change |-a|+|Real.exp v-1| ≤ 2*s
    rw [abs_neg]
    have hV := Real.abs_exp_sub_one_le hv₁
    dsimp only [s]
    linarith only [hV,abs_nonneg a]
  have hL : ‖l‖ ≤ s := by
    exact (Complex.norm_le_abs_re_add_abs_im l).trans (by change |-a|+|v| ≤ s; rw [abs_neg])
  have hHL : ‖h-l‖ ≤ s^2 := by
    apply (Complex.norm_le_abs_re_add_abs_im (h-l)).trans
    change |-a-(-a)|+|Real.exp v-1-v| ≤ s^2
    simp only [sub_self,abs_zero,zero_add]
    exact (Real.abs_exp_sub_one_sub_id_le hv₁).trans (by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg _) hv 2)
  have hHLJ : ‖h-l-j‖ ≤ s^3 := by
    apply (Complex.norm_le_abs_re_add_abs_im (h-l-j)).trans
    change |-a-(-a)-0|+|Real.exp v-1-v-v^2/2| ≤ s^3
    simp only [sub_self,abs_zero,zero_add]
    exact (abs_exp_logHeight_cubic hv₁).trans (pow_le_pow_left₀ (abs_nonneg _) hv 3)
  have hHSmall : ‖h‖ ≤ 1/4 := by
    change s ≤ 1/16 at hSmall
    linarith only [hH,hSmall]
  have hZ : ‖Z-(T*h+R*h^2)‖ ≤ 16*s^3 := by
    unfold Z
    rw [hyperbolicRotationComplexStep_eq hy]
    calc
      _ ≤ 2*‖h‖^3 := norm_rotation_remainder_quadratic u h hHSmall
      _ ≤ 2*(2*s)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hH 3) (by norm_num)
      _ = _ := by ring
  have hL' : ‖T*(h-l-j)‖ ≤ s^3 := by
    rw [norm_mul,norm_hyperbolicRotationComplexMultiplier,one_mul]
    exact hHLJ
  have hQ : ‖R*(h^2-l^2)‖ ≤ 3*s^3 := by
    rw [show h^2-l^2=(h-l)*(h+l) by ring,norm_mul,norm_mul]
    have hMM : ‖h+l‖ ≤ 3*s := (norm_add_le _ _).trans (by linarith only [hH,hL])
    calc
      _ ≤ 1*(s^2*(3*s)) := mul_le_mul (norm_hyperbolicRotationComplexQuadratic_le u)
        (mul_le_mul hHL hMM (norm_nonneg _) (sq_nonneg _)) (by positivity) (by norm_num)
      _ = _ := by ring
  change ‖Z-(T*l+T*j+R*l^2)‖ ≤ 20*s^3
  rw [show Z-(T*l+T*j+R*l^2) = (Z-(T*h+R*h^2)) + (T*(h-l-j)+R*(h^2-l^2)) by ring]
  exact (norm_add_le _ _).trans <| by
    have hLQ := (norm_add_le (T*(h-l-j)) (R*(h^2-l^2))).trans (add_le_add hL' hQ)
    linarith only [hZ,hLQ]

/-- Coefficients of the planar quadratic features in the reflected
horizontal displacement, in logarithmic vertical coordinates. -/
noncomputable def hyperbolicRotationHorizontalQuadraticCoeff (u : ℝ) (i : Fin 3) : ℝ :=
  let R := hyperbolicRotationComplexQuadratic u
  ![R.re,2*R.im,hyperbolicRotationSin u/2-R.re] i

theorem abs_hyperbolicRotationHorizontalQuadraticCoeff_le (u : ℝ) (i : Fin 3) :
    |hyperbolicRotationHorizontalQuadraticCoeff u i| ≤ 2 := by
  let R := hyperbolicRotationComplexQuadratic u
  have hR := norm_hyperbolicRotationComplexQuadratic_le u
  have hRe : |R.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hR
  have hIm : |R.im| ≤ 1 := (Complex.abs_im_le_norm _).trans hR
  have hs : |hyperbolicRotationSin u| ≤ 1 := by
    rw [← abs_neg (hyperbolicRotationSin u), ← (hyperbolicRotationComplexMultiplier_re_im u).2]
    exact (Complex.abs_im_le_norm _).trans_eq (norm_hyperbolicRotationComplexMultiplier u)
  fin_cases i
  · change |R.re| ≤ 2
    linarith
  · change |2*R.im| ≤ 2
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · change |hyperbolicRotationSin u/2-R.re| ≤ 2
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith

theorem abs_hyperbolicReflectedRotationX_step_taylor {q x y a v : ℝ} (hy : 0 < y)
    (hSmall : |a|+|v| ≤ 1/16) :
    let u := (q-x)/y
    |(hyperbolicReflectedRotationX q (x+y*a) (y*Real.exp v)-hyperbolicReflectedRotationX q x y) /
      hyperbolicReflectedRotationY q x y - (hyperbolicRotationCos u*a+hyperbolicRotationSin u*v+
        ∑ i : Fin 3, hyperbolicRotationHorizontalQuadraticCoeff u i *
          brownianQuadraticFeature i 0 (a,v))| ≤ 20*(|a|+|v|)^3 := by
  intro u
  let T := hyperbolicRotationComplexMultiplier u
  let R := hyperbolicRotationComplexQuadratic u
  let l : ℂ := ⟨-a,v⟩
  let j : ℂ := ⟨0,v^2/2⟩
  let P := T*l+T*j+R*l^2
  have hTre : T.re = -hyperbolicRotationCos u := (hyperbolicRotationComplexMultiplier_re_im u).1
  have hTim : T.im = -hyperbolicRotationSin u := (hyperbolicRotationComplexMultiplier_re_im u).2
  have hEq : P.re = hyperbolicRotationCos u*a+hyperbolicRotationSin u*v+
        ∑ i : Fin 3, hyperbolicRotationHorizontalQuadraticCoeff u i *
          brownianQuadraticFeature i 0 (a,v) := by
    rw [Fin.sum_univ_three]
    change P.re = hyperbolicRotationCos u*a + hyperbolicRotationSin u*v +
      (R.re*(a^2-0)+(2*R.im)*(a*v)+(hyperbolicRotationSin u/2-R.re)*(v^2-0))
    simp only [P,Complex.add_re,Complex.mul_re,Complex.mul_im,pow_two,hTre,hTim]
    change -hyperbolicRotationCos u*(-a) - (-hyperbolicRotationSin u)*v +
      (-hyperbolicRotationCos u*0 - (-hyperbolicRotationSin u)*(v^2/2)) +
        (R.re*((-a)*(-a)-v*v) - R.im*((-a)*v+v*(-a))) = _
    ring
  rw [← hEq]
  change |(hyperbolicRotationComplexStep q x y a v - P).re| ≤ _
  exact (Complex.abs_re_le_norm _).trans (norm_hyperbolicRotationComplexStep_taylor hy hSmall)

end SineBetaMom

end
