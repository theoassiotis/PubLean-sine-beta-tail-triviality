module

public import SineBetaMom.CJHyperbolicMomentsBetaPrime
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem cjPearson_kernel_even (m r : ℝ) :
    (∫ x : ℝ, |x| ^ r * (1 + x ^ 2) ^ (-m)) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ r * (1 + x ^ 2) ^ (-m) := by
  have h : (fun x : ℝ => |x| ^ r * (1 + x ^ 2) ^ (-m)) =
      (fun x : ℝ => x ^ r * (1 + x ^ 2) ^ (-m)) ∘ abs := by
    funext x
    simp
  rw [h]
  simpa only [Function.comp_def] using
    (integral_comp_abs (f := fun x : ℝ => x ^ r * (1 + x ^ 2) ^ (-m)))

private theorem cjPearson_halfPower_substitution (m r : ℝ) :
    (∫ x in Ioi (0 : ℝ), x ^ r * (1 + x ^ 2) ^ (-m)) =
      (1 / 2 : ℝ) * ∫ y in Ioi (0 : ℝ),
        y ^ ((r + 1) / 2 - 1) * (1 + y) ^ (-m) := by
  rw [← integral_comp_rpow_Ioi_of_pos (p := (1 / 2 : ℝ)) (by norm_num), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change 0 < y at hy
  simp only [smul_eq_mul]
  have hsq : (y ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  rw [hsq, ← Real.rpow_mul hy.le]
  have hp : y ^ ((1 / 2 : ℝ) - 1) * y ^ ((1 / 2 : ℝ) * r) = y ^ ((r + 1) / 2 - 1) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  rw [← mul_assoc, mul_assoc (1 / 2 : ℝ), hp]
  ring

/-- The absolute-moment kernel of the symmetric Pearson-IV density. -/
theorem integral_cjPearson_kernel {m r : ℝ} (hr : -1 < r) (hm : (r + 1) / 2 < m) :
    (∫ x : ℝ, |x| ^ r * (1 + x ^ 2) ^ (-m)) =
      beta ((r + 1) / 2) (m - (r + 1) / 2) := by
  rw [cjPearson_kernel_even, cjPearson_halfPower_substitution]
  rw [show -m = -(((r + 1) / 2) + (m - (r + 1) / 2)) by ring,
    integral_cjBetaPrime_kernel (by linarith : 0 < (r + 1) / 2) (by linarith)]
  ring

private theorem cjPearson_constant_mul_beta {m : ℝ} (hm : 1 / 2 < m) :
    ((2 : ℝ) ^ (2 * m - 2) * Real.Gamma m ^ 2 /
      (Real.pi * Real.Gamma (2 * m - 1))) * beta (1 / 2) (m - 1 / 2) = 1 := by
  have hm₀ : 0 < m := by linarith
  have hmhalf : 0 < m - 1 / 2 := by linarith
  have h2m : 0 < 2 * m - 1 := by linarith
  have hDup := Real.Gamma_mul_Gamma_add_half (m - 1 / 2)
  rw [show m - 1 / 2 + 1 / 2 = m by ring,
    show 2 * (m - 1 / 2) = 2 * m - 1 by ring,
    show 1 - (2 * m - 1) = -(2 * m - 2) by ring] at hDup
  have hD : (2 : ℝ) ^ (2 * m - 2) * Real.Gamma m * Real.Gamma (m - 1 / 2) =
      Real.Gamma (2 * m - 1) * Real.sqrt Real.pi := by
    calc
      _ = (2 : ℝ) ^ (2 * m - 2) * (Real.Gamma (m - 1 / 2) * Real.Gamma m) := by ring
      _ = (2 : ℝ) ^ (2 * m - 2) *
          (Real.Gamma (2 * m - 1) * (2 : ℝ) ^ (-(2 * m - 2)) * Real.sqrt Real.pi) := by rw [hDup]
      _ = _ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 * m - 2)).ne']
  unfold beta
  rw [show (1 / 2 : ℝ) + (m - 1 / 2) = m by ring, Real.Gamma_one_half_eq]
  field_simp [(Real.Gamma_pos_of_pos hm₀).ne', (Real.Gamma_pos_of_pos h2m).ne',
    (Real.Gamma_pos_of_pos hmhalf).ne', Real.pi_ne_zero]
  rw [show 2 * (m - 1) = 2 * m - 2 by ring,
    show (2 * m - 1) / 2 = m - 1 / 2 by ring]
  linear_combination Real.sqrt Real.pi * hD +
    Real.Gamma (2 * m - 1) * Real.sq_sqrt Real.pi_pos.le

/-- All admissible absolute moments of the real symmetric Pearson-IV law.
For Fact 31 only r=1,2,4 are needed. -/
theorem integral_cjPearson_abs_rpow {m r : ℝ} (hm : 1 / 2 < m) (hr : -1 < r)
    (hrm : (r + 1) / 2 < m) :
    (∫ x, |x| ^ r ∂cjPearsonLaw m) =
      beta ((r + 1) / 2) (m - (r + 1) / 2) / beta (1 / 2) (m - 1 / 2) := by
  have hC : 0 < (2 : ℝ) ^ (2 * m - 2) * Real.Gamma m ^ 2 /
      (Real.pi * Real.Gamma (2 * m - 1)) := by
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))))
      (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by linarith)))
  have hB : 0 < beta (1 / 2) (m - 1 / 2) := beta_pos (by norm_num) (by linarith)
  rw [cjPearsonLaw, integral_withDensity_eq_integral_toReal_smul (by
      unfold cjPearsonDensity
      fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x : ℝ => (ENNReal.ofReal (cjPearsonDensity m x)).toReal • |x| ^ r) =
      fun x => ((2 : ℝ) ^ (2 * m - 2) * Real.Gamma m ^ 2 /
        (Real.pi * Real.Gamma (2 * m - 1))) * (|x| ^ r * (1 + x ^ 2) ^ (-m)) := by
    funext x
    rw [ENNReal.toReal_ofReal (by unfold cjPearsonDensity; positivity), smul_eq_mul]
    unfold cjPearsonDensity
    ring
  rw [he, integral_const_mul, integral_cjPearson_kernel hr hrm]
  have hc := (eq_div_iff hB.ne').2 (cjPearson_constant_mul_beta hm)
  rw [hc]
  ring

theorem integrable_cjPearson_abs_rpow {m r : ℝ} (hm : 1 / 2 < m) (hr : -1 < r)
    (hrm : (r + 1) / 2 < m) : Integrable (fun x => |x| ^ r) (cjPearsonLaw m) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_cjPearson_abs_rpow hm hr hrm]
  exact (div_pos (beta_pos (by linarith) (by linarith))
    (beta_pos (by norm_num) (by linarith))).ne'

/-- Absolute Pearson moments are the corresponding half-order beta-prime moments. -/
theorem integral_cjPearson_abs_rpow_eq_betaPrime {m r : ℝ} (hm : 1 / 2 < m) (hr : -1 < r)
    (hrm : (r + 1) / 2 < m) :
    (∫ x, |x| ^ r ∂cjPearsonLaw m) =
      ∫ y, y ^ (r / 2) ∂cjBetaPrimeLaw (1 / 2) (m - 1 / 2) := by
  rw [integral_cjPearson_abs_rpow hm hr hrm,
    integral_cjBetaPrime_rpow (by norm_num : 0 < (1 / 2 : ℝ))
      (by linarith : 0 < m - 1 / 2) (by linarith) (by linarith)]
  unfold beta
  rw [show (r + 1) / 2 + (m - (r + 1) / 2) = m by ring,
    show (1 / 2 : ℝ) + (m - 1 / 2) = m by ring,
    show (1 / 2 : ℝ) + r / 2 = (r + 1) / 2 by ring,
    show m - 1 / 2 - r / 2 = m - (r + 1) / 2 by ring]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < m)).ne']

/-- Exact two-step recurrence for admissible absolute Pearson moments. -/
theorem integral_cjPearson_abs_rpow_add_two {m r : ℝ} (hm : 1 / 2 < m) (hr : -1 < r)
    (hrm : (r + 3) / 2 < m) :
    (∫ x, |x| ^ (r + 2) ∂cjPearsonLaw m) =
      (r + 1) / (2 * m - r - 3) * ∫ x, |x| ^ r ∂cjPearsonLaw m := by
  rw [integral_cjPearson_abs_rpow_eq_betaPrime hm (by linarith : -1 < r + 2)
      (by linarith : (r + 2 + 1) / 2 < m),
    integral_cjPearson_abs_rpow_eq_betaPrime hm hr (by linarith)]
  rw [show (r + 2) / 2 = r / 2 + 1 by ring,
    integral_cjBetaPrime_rpow_add_one (by norm_num : 0 < (1 / 2 : ℝ))
      (by linarith : 0 < m - 1 / 2) (by linarith) (by linarith)]
  congr 1
  field_simp
  ring

theorem integrable_cjPearson_pow {m : ℝ} (hm : 1 / 2 < m) (k : ℕ)
    (hk : ((k : ℝ) + 1) / 2 < m) : Integrable (fun x => x ^ k) (cjPearsonLaw m) := by
  have hi := integrable_cjPearson_abs_rpow hm (r := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) hk
  simp only [Real.rpow_natCast] at hi
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_pow]
  exact le_rfl

/-- The symmetric Pearson-IV law has mean zero. Integrability is separate below. -/
theorem integral_cjPearson_id (m : ℝ) : (∫ x, x ∂cjPearsonLaw m) = 0 := by
  rw [cjPearsonLaw, integral_withDensity_eq_integral_toReal_smul (by
    unfold cjPearsonDensity
    fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let G (x : ℝ) := (ENNReal.ofReal (cjPearsonDensity m x)).toReal • x
  have hG : Measurable G := by unfold G cjPearsonDensity; fun_prop
  have h := integral_map (μ := (volume : Measure ℝ)) measurable_neg.aemeasurable hG.aestronglyMeasurable
  rw [Measure.map_neg_eq_self] at h
  have hOdd (x : ℝ) : G (-x) = -G x := by simp [G, cjPearsonDensity]
  change (∫ x, G x) = 0
  simp_rw [hOdd] at h
  rw [integral_neg] at h
  linarith

theorem integrable_cjPearson_id {m : ℝ} (hm : 1 < m) :
    Integrable (fun x => x) (cjPearsonLaw m) := by
  have hi := integrable_cjPearson_pow (m := m) (by linarith) 1 (by norm_num; linarith)
  simpa only [pow_one] using hi

/-- The second moment in Fact 31, at its sharp integrability threshold. -/
theorem integral_cjPearson_sq {m : ℝ} (hm : 3 / 2 < m) :
    (∫ x, x ^ (2 : ℕ) ∂cjPearsonLaw m) = 1 / (2 * m - 3) := by
  have h := integral_cjPearson_abs_rpow (m := m) (r := 2) (by linarith) (by norm_num) (by norm_num; linarith)
  have hPow : (fun x : ℝ => |x| ^ (2 : ℝ)) = fun x => x ^ (2 : ℕ) := by
    funext x
    norm_num [sq_abs]
  rw [hPow] at h
  rw [h]
  norm_num only [show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num]
  unfold beta
  rw [show (3 / 2 : ℝ) + (m - 3 / 2) = m by ring,
    show (1 / 2 : ℝ) + (m - 1 / 2) = m by ring]
  have hGh : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hGM : Real.Gamma (m - 1 / 2) = (m - 3 / 2) * Real.Gamma (m - 3 / 2) := by
    rw [show m - 1 / 2 = (m - 3 / 2) + 1 by ring,
      Real.Gamma_add_one (by linarith : m - 3 / 2 ≠ 0)]
  rw [hGh, hGM]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < m)).ne',
    (Real.Gamma_pos_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < m - 3 / 2)).ne',
    (by linarith : m - 3 / 2 ≠ 0), (by linarith : 2 * m - 3 ≠ 0)]
  ring_nf
  exact mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith : 0 < -3 / 2 + m)).ne'

/-- The fourth moment in Fact 31, at its sharp integrability threshold. -/
theorem integral_cjPearson_four {m : ℝ} (hm : 5 / 2 < m) :
    (∫ x, x ^ (4 : ℕ) ∂cjPearsonLaw m) = 3 / ((2 * m - 3) * (2 * m - 5)) := by
  have h := integral_cjPearson_abs_rpow (m := m) (r := 4) (by linarith) (by norm_num) (by norm_num; linarith)
  have hPow : (fun x : ℝ => |x| ^ (4 : ℝ)) = fun x => x ^ (4 : ℕ) := by
    funext x
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_abs x, sq_nonneg (x ^ 2)]
  rw [hPow] at h
  rw [h]
  norm_num only [show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num]
  unfold beta
  rw [show (5 / 2 : ℝ) + (m - 5 / 2) = m by ring,
    show (1 / 2 : ℝ) + (m - 1 / 2) = m by ring]
  have hGh : Real.Gamma (5 / 2) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.Gamma (1 / 2)) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hGM : Real.Gamma (m - 1 / 2) =
      (m - 3 / 2) * ((m - 5 / 2) * Real.Gamma (m - 5 / 2)) := by
    rw [show m - 1 / 2 = (m - 3 / 2) + 1 by ring, Real.Gamma_add_one (by linarith : m - 3 / 2 ≠ 0),
      show m - 3 / 2 = (m - 5 / 2) + 1 by ring, Real.Gamma_add_one (by linarith : m - 5 / 2 ≠ 0)]
  rw [hGh, hGM]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < m)).ne',
    (Real.Gamma_pos_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < m - 5 / 2)).ne',
    (by linarith : m - 3 / 2 ≠ 0), (by linarith : m - 5 / 2 ≠ 0),
    (by linarith : 2 * m - 3 ≠ 0), (by linarith : 2 * m - 5 ≠ 0)]
  ring_nf
  exact mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith : 0 < -5 / 2 + m)).ne'

/-- Li--Valkó v1, Fact 31, with real δ (Pearson skew parameter zero).
The source's m>5/2 range supplies all three integrable moments. -/
theorem cjFact31_pearson_real {m : ℝ} (hm : 5 / 2 < m) :
    Integrable (fun x => x) (cjPearsonLaw m) ∧ (∫ x, x ∂cjPearsonLaw m) = 0 ∧
    Integrable (fun x => x ^ (2 : ℕ)) (cjPearsonLaw m) ∧
      (∫ x, x ^ (2 : ℕ) ∂cjPearsonLaw m) = 1 / (2 * m - 3) ∧
    Integrable (fun x => x ^ (4 : ℕ)) (cjPearsonLaw m) ∧
      (∫ x, x ^ (4 : ℕ) ∂cjPearsonLaw m) = 3 / ((2 * m - 3) * (2 * m - 5)) := by
  exact ⟨integrable_cjPearson_id (by linarith), integral_cjPearson_id m,
    integrable_cjPearson_pow (by linarith) 2 (by norm_num; linarith), integral_cjPearson_sq (by linarith),
    integrable_cjPearson_pow (by linarith) 4 (by norm_num; linarith), integral_cjPearson_four hm⟩

end SineBetaMom

end
