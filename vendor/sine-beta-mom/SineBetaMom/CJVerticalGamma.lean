module

public import SineBetaMom.RealGammaBinet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem abs_exp_neg_mul_sub_le {x y b t : ℝ} (ht : 0 < t)
    (hx : b ≤ x) (hy : b ≤ y) :
    |Real.exp (-y*t)-Real.exp (-x*t)| ≤ |y-x| * (t * Real.exp (-b*t)) := by
  have hOrdered (a d : ℝ) (ha : b ≤ a) (had : a ≤ d) :
      |Real.exp (-d*t)-Real.exp (-a*t)| ≤ |d-a| * (t * Real.exp (-b*t)) := by
    have hExp := Real.exp_le_exp.mpr (by nlinarith only [ht, had] : -d*t ≤ -a*t)
    have hBound : 1 - Real.exp (-(d-a)*t) ≤ (d-a)*t := by
      have h := Real.add_one_le_exp (-(d-a)*t)
      linarith
    have he : Real.exp (-d*t) = Real.exp (-a*t)*Real.exp (-(d-a)*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr hExp), abs_of_nonneg (sub_nonneg.mpr had), he,
      show -(Real.exp (-a*t)*Real.exp (-(d-a)*t)-Real.exp (-a*t)) =
        Real.exp (-a*t)*(1-Real.exp (-(d-a)*t)) by ring]
    calc
      _ ≤ Real.exp (-a*t)*((d-a)*t) := mul_le_mul_of_nonneg_left hBound (Real.exp_pos _).le
      _ ≤ Real.exp (-b*t)*((d-a)*t) := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith only [ha, ht])) (by positivity)
      _ = _ := by ring
  rcases le_total x y with hxy | hyx
  · exact hOrdered x y hx hxy
  · rw [abs_sub_comm (Real.exp (-y*t)), abs_sub_comm y]
    exact hOrdered y x hy hyx

private theorem t_mul_exp_neg_mul_le {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    t * Real.exp (-b*t) ≤ (2/b) * Real.exp (-(b/2)*t) := by
  have h : t ≤ (2/b) * Real.exp ((b/2)*t) := by
    have hE : (b/2)*t ≤ Real.exp ((b/2)*t) := by
      linarith [Real.add_one_le_exp ((b/2)*t)]
    have hm := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2/b)
    convert hm using 1
    field_simp [hb.ne']
  calc
    _ ≤ (2/b * Real.exp ((b/2)*t))*Real.exp (-b*t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem abs_binet_difference_le {x y b : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |∫ t in Ioi (0 : ℝ), binetKernel t * (Real.exp (-y*t)-Real.exp (-x*t))| ≤
      12*|y-x|/b^2 := by
  have hK := integrableOn_binetKernel_exp_sub (hb.trans_le hx) (hb.trans_le hy)
  have hE : IntegrableOn (fun t : ℝ => Real.exp (-(b/2)*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -(b/2)) (by linarith) 0
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖binetKernel t * (Real.exp (-y*t)-Real.exp (-x*t))‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), (3*|y-x| *(2/b))*Real.exp (-(b/2)*t) := by
      apply setIntegral_mono_on hK.norm (hE.const_mul _) measurableSet_Ioi
      intro t ht
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := mul_le_mul (abs_binetKernel_le ht) (abs_exp_neg_mul_sub_le ht hx hy)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      apply h1.trans
      have h2 := mul_le_mul_of_nonneg_left (t_mul_exp_neg_mul_le hb ht)
        (by positivity : 0 ≤ 3*|y-x|)
      simpa only [mul_assoc] using h2
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -(b/2)) (by linarith), mul_zero, Real.exp_zero]
      field_simp [hb.ne']
      <;> ring

private theorem stirlingShift_remainder {a q : ℝ} (h₁ : 1 ≤ a) (h₂ : 2*|q| ≤ a) :
    |stirlingMain (a+q)-stirlingMain a-q*Real.log a-q*(q-1)/(2*a)| ≤
      (4*|q|^3+|q-1/2| *q^2/2)/a^2 := by
  have ha : 0 < a := by linarith
  have hq := abs_le.mp (show |q| ≤ a/2 by linarith)
  have hq' : 0 < 1+q/a := by
    have hl := (le_div_iff₀ ha).mpr (show (-1/2 : ℝ)*a ≤ q by linarith [hq.1])
    linarith
  have hqa : |q/a| ≤ 1/2 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith
  have hLog := abs_log_one_add_remainder_le hqa
  let E := Real.log (1+q/a)-q/a+(q/a)^2/2
  have hE : |E| ≤ 2*|q|^3/a^3 := by
    dsimp [E]
    simpa only [abs_div, abs_of_pos ha, div_pow, mul_div_assoc] using hLog
  have hBreak : a+q = a*(1+q/a) := by field_simp [ha.ne']
  have heq : stirlingMain (a+q)-stirlingMain a-q*Real.log a-q*(q-1)/(2*a) =
      (a+q-1/2)*E - (q-1/2)*q^2/(2*a^2) := by
    unfold stirlingMain
    rw [show Real.log (a+q) = Real.log a + Real.log (1+q/a) by
      rw [hBreak, Real.log_mul ha.ne' hq'.ne']]
    dsimp [E]
    field_simp [ha.ne']
    <;> ring
  have hCoeff : |a+q-1/2| ≤ 2*a := abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩
  rw [heq]
  calc
    _ ≤ |(a+q-1/2)*E| + |(q-1/2)*q^2/(2*a^2)| := abs_sub _ _
    _ ≤ 2*a*(2*|q|^3/a^3) + |q-1/2| *q^2/(2*a^2) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg q), abs_of_nonneg (by positivity : 0 ≤ 2*a^2)]
      exact add_le_add (mul_le_mul hCoeff hE (abs_nonneg E) (by positivity)) le_rfl
    _ = _ := by field_simp [ha.ne'] <;> ring

/-- A fixed real shift of log Gamma with the quadratic coefficient and an
explicit uniform second-order remainder away from the finite initial range. -/
theorem log_gammaShift_remainder {a q : ℝ} (h₁ : 1 ≤ a) (h₂ : 2*|q| ≤ a) :
    |Real.log (Real.Gamma (a+q))-Real.log (Real.Gamma a)-q*Real.log a-q*(q-1)/(2*a)| ≤
      (4*|q|^3+|q-1/2| *q^2/2+48*|q|)/a^2 := by
  have ha : 0 < a := by linarith
  have hq := abs_le.mp (show |q| ≤ a/2 by linarith)
  have hB := abs_binet_difference_le (show 0 < a/2 by positivity)
    (show a/2 ≤ a by linarith) (show a/2 ≤ a+q by linarith [hq.1])
  rw [show a+q-a = q by ring] at hB
  rw [log_gamma_sub_eq_stirlingMain_binet ha (by linarith [hq.1])]
  let I := ∫ t in Ioi (0 : ℝ), binetKernel t * (Real.exp (-(a+q)*t)-Real.exp (-a*t))
  change |stirlingMain (a+q)-stirlingMain a+I-q*Real.log a-q*(q-1)/(2*a)| ≤ _
  rw [show stirlingMain (a+q)-stirlingMain a+I-q*Real.log a-q*(q-1)/(2*a) =
      (stirlingMain (a+q)-stirlingMain a-q*Real.log a-q*(q-1)/(2*a))+I by ring]
  calc
    _ ≤ |stirlingMain (a+q)-stirlingMain a-q*Real.log a-q*(q-1)/(2*a)| + |I| := abs_add_le ..
    _ ≤ (4*|q|^3+|q-1/2| *q^2/2)/a^2 + 12*|q|/(a/2)^2 :=
      add_le_add (stirlingShift_remainder h₁ h₂) hB
    _ = _ := by field_simp [ha.ne'] <;> ring

end SineBetaMom

end
