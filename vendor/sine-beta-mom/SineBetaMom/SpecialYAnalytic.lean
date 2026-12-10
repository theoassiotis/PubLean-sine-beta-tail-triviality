module

public import SineBetaMom.Constants
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

theorem abs_log_one_add_remainder_le {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - x + x^2/2| ≤ 2*|x|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ, abs_neg] at h
  have harg : -x + x^2/2 + Real.log (1+x) = Real.log (1+x)-x+x^2/2 := by ring
  rw [harg] at h
  refine h.trans ?_
  have hp : 0 < 1 - |x| := by linarith
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_nonneg (show 0 ≤ 1 - 2*|x| by linarith) (pow_nonneg (abs_nonneg x) 3)]

/-- The real Weierstrass series used to define the log Barnes G factor
converges absolutely. Its tail is bounded by a constant times (n+1)⁻². -/
theorem summable_logBarnesGOneAdd_terms (u : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ)+1)*Real.log (1+u/((n : ℝ)+1)) - u +
      u^2/(2*((n : ℝ)+1))) := by
  let f (n : ℕ) := ((n : ℝ)+1)*Real.log (1+u/((n : ℝ)+1)) - u + u^2/(2*((n : ℝ)+1))
  have hS : Summable (fun n : ℕ => 1 / (((n : ℝ)+1)^2)) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => (2*|u|^3)*(1/((n : ℝ)+1)^2))
    (hS.mul_left _) ?_
  let M := ⌈2*|u|⌉₊
  filter_upwards [eventually_ge_atTop M] with n hn
  let a := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 2*|u| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hh : |u/a| ≤ 1/2 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    dsimp [a]
    linarith
  change ‖f n‖ ≤ _
  have he : f n = a*(Real.log (1+u/a) - u/a + (u/a)^2/2) := by
    change a*Real.log (1+u/a) - u + u^2/(2*a) = _
    field_simp [ha.ne']
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos ha]
  calc
    _ ≤ a*(2*|u/a|^3) := mul_le_mul_of_nonneg_left (abs_log_one_add_remainder_le hh) ha.le
    _ = _ := by
      rw [abs_div, abs_of_pos ha]
      change a*(2*(|u|/a)^3) = (2*|u|^3)*(1/a^2)
      field_simp [ha.ne']

noncomputable def binetKernel (x : ℝ) : ℝ :=
  1/(2*x) - 1/x^2 + 1/(x*(Real.exp x-1))

theorem abs_binetKernel_le {x : ℝ} (hx : 0 < x) : |binetKernel x| ≤ 3 := by
  have hEx : x ≤ Real.exp x-1 := by linarith only [Real.add_one_le_exp x]
  have hp : 0 < Real.exp x-1 := hx.trans_le hEx
  by_cases h1 : x ≤ 1
  · let E := Real.exp x - (1+x+x^2/2)
    have hE' := Real.exp_bound (n := 3) (x := x) (by simpa only [abs_of_pos hx] using h1) (by decide)
    norm_num [Finset.sum_range_succ, abs_of_pos hx] at hE'
    have hE : |E| ≤ x^3 := by
      change |Real.exp x - (1+x+x^2/2)| ≤ _
      refine hE'.trans ?_
      exact mul_le_of_le_one_right (pow_nonneg hx.le _) (by norm_num)
    have hB : binetKernel x = (x^3/4+(x/2-1)*E)/(x^2*(Real.exp x-1)) := by
      unfold binetKernel
      dsimp [E]
      field_simp [hx.ne',hp.ne']
      ring
    have hc : |x/2-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hNum : |x^3/4+(x/2-1)*E| ≤ 2*x^3 := by
      calc
        _ ≤ |x^3/4| + |(x/2-1)*E| := abs_add_le ..
        _ ≤ x^3/4 + x^3 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ x^3/4), abs_mul]
          exact add_le_add le_rfl ((mul_le_mul hc hE (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        _ ≤ _ := by linarith only [pow_nonneg hx.le 3]
    rw [hB, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hx) hp)]
    apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hx) hp)).mpr
    have hd : x^3 ≤ x^2*(Real.exp x-1) := by
      rw [show x^3 = x^2*x by ring]
      exact mul_le_mul_of_nonneg_left hEx (sq_nonneg _)
    linarith only [hNum, hd, pow_nonneg hx.le 3]
  · have hx1 : 1 ≤ x := (lt_of_not_ge h1).le
    have hx2 : 1 ≤ x^2 := by nlinarith only [hx1, sq_nonneg (x-1)]
    have hR : 1 ≤ x*(Real.exp x-1) := by
      apply le_trans hx2
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hEx hx.le
    unfold binetKernel
    calc
      _ ≤ |1/(2*x) - 1/x^2| + |1/(x*(Real.exp x-1))| := abs_add_le ..
      _ ≤ |1/(2*x)| + |1/x^2| + |1/(x*(Real.exp x-1))| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ 1/(2*x)), abs_of_nonneg (by positivity : 0 ≤ 1/x^2),
          abs_of_nonneg (by positivity : 0 ≤ 1/(x*(Real.exp x-1)))]
        have he1 := (div_le_one (by positivity : 0 < 2*x)).mpr (by linarith : 1 ≤ 2*x)
        have he2 := (div_le_one (by positivity : 0 < x^2)).mpr hx2
        have he3 := (div_le_one (mul_pos hx hp)).mpr hR
        linarith only [he1,he2,he3]

private theorem abs_binetQuotient_small {a z x : ℝ} (ha : 0 < a) (hx : 0 < x) (hsmall : |x*z| ≤ 1) :
    |(Real.exp (-x*z)-1)/(Real.exp (a*x)-1)| ≤ 2*|z|/a := by
  have hNum := Real.exp_bound (n := 1) (x := -x*z) (by rwa [neg_mul, abs_neg]) (by decide)
  norm_num [Finset.sum_range_succ, neg_mul, abs_neg, abs_mul, abs_of_pos hx] at hNum
  have hd : a*x ≤ Real.exp (a*x)-1 := by linarith [Real.add_one_le_exp (a*x)]
  have hp : 0 < Real.exp (a*x)-1 := (mul_pos ha hx).trans_le hd
  rw [neg_mul, abs_div, abs_of_pos hp]
  calc
    _ ≤ (x * |z| * 2)/(a*x) := div_le_div₀ (by positivity) hNum (mul_pos ha hx) hd
    _ = _ := by field_simp [ha.ne',hx.ne']

private theorem abs_binetQuotient_tail {a z r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : r ≤ x) :
    |(Real.exp (-x*z)-1)/(Real.exp (a*x)-1)| ≤
      (Real.exp (-a*x) + Real.exp (-(a+z)*x))/(1-Real.exp (-a*r)) := by
  let c := 1-Real.exp (-a*r)
  have hc : 0 < c := by
    dsimp [c]
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith only [mul_pos ha hr])
  have hE : Real.exp (-a*x) ≤ Real.exp (-a*r) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx ha.le])
  have hD : 0 < c*Real.exp (a*x) := mul_pos hc (Real.exp_pos _)
  have hle : c*Real.exp (a*x) ≤ Real.exp (a*x)-1 := by
    calc
      _ ≤ (1-Real.exp (-a*x))*Real.exp (a*x) := mul_le_mul_of_nonneg_right (sub_le_sub_left hE _) (Real.exp_pos _).le
      _ = _ := by
        rw [sub_mul, one_mul, ← Real.exp_add, show -a*x+a*x=0 by ring, Real.exp_zero]
  rw [abs_div, abs_of_pos (hD.trans_le hle)]
  calc
    _ ≤ (Real.exp (-x*z)+1)/(c*Real.exp (a*x)) :=
      div_le_div₀ (by positivity)
        (by simpa only [abs_of_pos (Real.exp_pos _), abs_one] using abs_sub (Real.exp (-x*z)) 1)
        hD hle
    _ = _ := by
      have he : Real.exp (-(a+z)*x) = Real.exp (-x*z) / Real.exp (a*x) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      have hE' : Real.exp (-a*x) = (Real.exp (a*x))⁻¹ := by rw [neg_mul, Real.exp_neg]
      rw [he, hE']
      change _ = ( _ + _ ) / c
      field_simp [hc.ne',(Real.exp_pos (a*x)).ne']
      ring

/-- The Binet integral in the explicit constant exists on the full real
shift range used in DHR Theorem 5.1. -/
theorem integrableOn_specialY_binet {β z : ℝ} (hβ : 0 < β) (hz : -β/2 < z) :
    IntegrableOn (fun x : ℝ => binetKernel x *
      ((Real.exp (-x*z)-1)/(Real.exp (x*β/2)-1))) (Ioi 0) := by
  let a := β/2
  have ha : 0 < a := by dsimp [a]; positivity
  have haz : 0 < a+z := by dsimp [a]; linarith
  let f (x : ℝ) := binetKernel x * ((Real.exp (-x*z)-1)/(Real.exp (a*x)-1))
  have hf : Measurable f := by unfold f binetKernel; fun_prop
  have he (x : ℝ) : a*x = x*β/2 := by dsimp [a]; ring
  change IntegrableOn (fun x : ℝ => binetKernel x *
    ((Real.exp (-x*z)-1)/(Real.exp (x*β/2)-1))) (Ioi 0)
  have hfEq : (fun x : ℝ => binetKernel x * ((Real.exp (-x*z)-1)/(Real.exp (x*β/2)-1))) = f := by
    funext x
    dsimp only [f]
    rw [he]
  rw [hfEq]
  let r := (1+|z|)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  apply IntegrableOn.union
  · let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 r)) :=
      Real.isFiniteMeasure_restrict_Ioc _ _
    refine Integrable.of_bound hf.aestronglyMeasurable (3*(2*|z|/a)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 < x := hx.1
    have hxz : |x*z| ≤ 1 := by
      rw [abs_mul, abs_of_pos hx0]
      calc
        _ ≤ r*|z| := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
        _ = |z|/(1+|z|) := by dsimp [r]; ring
        _ ≤ _ := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
    change ‖binetKernel x * ((Real.exp (-x*z)-1)/(Real.exp (a*x)-1))‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_binetKernel_le hx0) (abs_binetQuotient_small ha hx0 hxz)
      (abs_nonneg _) (by norm_num)
  · let c := 1-Real.exp (-a*r)
    have hc : 0 < c := by
      dsimp [c]
      rw [sub_pos, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith only [mul_pos ha hr])
    have hI := ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) r).add
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos haz) r)).const_mul (3/c)
    refine hI.mono' hf.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hr.trans hx
    change ‖f x‖ ≤ _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ 3*((Real.exp (-a*x)+Real.exp (-(a+z)*x))/c) :=
        mul_le_mul (abs_binetKernel_le hx0) (abs_binetQuotient_tail ha hr hx.le) (abs_nonneg _) (by norm_num)
      _ = _ := by simp only [Pi.add_apply]; ring

end SineBetaMom

end
