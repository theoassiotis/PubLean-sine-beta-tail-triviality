module

public import SineBetaMom.CJGaussianHorizontal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

theorem cjGaussianHorizontal_memLp_increment {κ : Measure (ℝ × ℝ)}
    (hP : MemLp Prod.fst 2 κ) (hG : MemLp Prod.snd 2 κ) (clock c d : ℝ) :
    MemLp (fun a : ℝ × ℝ => Real.sqrt clock * (c * a.1 - d * a.2)) 2 κ := by
  convert ((hP.const_mul c).sub (hG.const_mul d)).const_mul (Real.sqrt clock) using 1

theorem cjGaussianHorizontal_mean_increment {κ : Measure (ℝ × ℝ)} [IsFiniteMeasure κ]
    (hP : MemLp Prod.fst 2 κ) (hG : MemLp Prod.snd 2 κ)
    (hMeanP : (∫ a, a.1 ∂κ) = 0) (hMeanG : (∫ a, a.2 ∂κ) = 0) (clock c d : ℝ) :
    (∫ a : ℝ × ℝ, Real.sqrt clock * (c * a.1 - d * a.2) ∂κ) = 0 := by
  rw [integral_const_mul,
    integral_sub ((hP.integrable (by norm_num)).const_mul c)
      ((hG.integrable (by norm_num)).const_mul d),
    integral_const_mul, integral_const_mul, hMeanP, hMeanG]
  ring

/-- The elementary coupled-pair variance estimate. It uses no independence
between p and g inside a pair. -/
theorem cjGaussianHorizontal_increment_variance_le {κ : Measure (ℝ × ℝ)}
    (hP : MemLp Prod.fst 2 κ) (hG : MemLp Prod.snd 2 κ)
    {clock : ℝ} (hClock : 0 ≤ clock) (c d : ℝ) :
    (∫ a : ℝ × ℝ, (Real.sqrt clock * (c * a.1 - d * a.2)) ^ (2 : ℕ) ∂κ) ≤
      2 * clock * (c ^ (2 : ℕ) * (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ) +
        (c - d) ^ (2 : ℕ) * (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ)) := by
  have hDiff : MemLp (fun a : ℝ × ℝ => a.1 - a.2) 2 κ := by convert hP.sub hG using 1
  have hI₁ := hDiff.integrable_sq.const_mul (c ^ (2 : ℕ))
  have hI₂ := hG.integrable_sq.const_mul ((c - d) ^ (2 : ℕ))
  have hBound : ∀ a : ℝ × ℝ,
      (Real.sqrt clock * (c * a.1 - d * a.2)) ^ (2 : ℕ) ≤
        2 * clock * (c ^ (2 : ℕ) * (a.1 - a.2) ^ (2 : ℕ) + (c - d) ^ (2 : ℕ) * a.2 ^ (2 : ℕ)) := by
    intro a
    rw [mul_pow, Real.sq_sqrt hClock]
    have hPair : (c * a.1 - d * a.2) ^ (2 : ℕ) ≤
        2 * (c ^ (2 : ℕ) * (a.1 - a.2) ^ (2 : ℕ) + (c - d) ^ (2 : ℕ) * a.2 ^ (2 : ℕ)) := by
      nlinarith [sq_nonneg (c * (a.1 - a.2) - (c - d) * a.2)]
    convert mul_le_mul_of_nonneg_left hPair hClock using 1 <;> ring
  calc
    _ ≤ ∫ a : ℝ × ℝ, 2 * clock * (c ^ (2 : ℕ) * (a.1 - a.2) ^ (2 : ℕ) +
        (c - d) ^ (2 : ℕ) * a.2 ^ (2 : ℕ)) ∂κ := by
      apply integral_mono (cjGaussianHorizontal_memLp_increment hP hG clock c d).integrable_sq
        ((hI₁.add hI₂).const_mul (2 * clock))
      exact hBound
    _ = _ := by
      rw [integral_const_mul, integral_add hI₁ hI₂, integral_const_mul, integral_const_mul]

/-- Bounds on the two coefficient errors give a direct variance budget. -/
theorem cjGaussianHorizontal_increment_budget {κ : Measure (ℝ × ℝ)}
    (hP : MemLp Prod.fst 2 κ) (hG : MemLp Prod.snd 2 κ)
    {clock c d M r e v : ℝ} (hClock : 0 ≤ clock) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hc : |c| ≤ M) (hcd : |c - d| ≤ r)
    (hError : (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ) ≤ e)
    (hGaussian : (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ) ≤ v) :
    (∫ a : ℝ × ℝ, (Real.sqrt clock * (c * a.1 - d * a.2)) ^ (2 : ℕ) ∂κ) ≤
      2 * clock * (M ^ (2 : ℕ) * e + r ^ (2 : ℕ) * v) := by
  have hcSq : c ^ (2 : ℕ) ≤ M ^ (2 : ℕ) := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg c) hM).mpr hc
  have hcdSq : (c - d) ^ (2 : ℕ) ≤ r ^ (2 : ℕ) := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (c-d)) hr).mpr hcd
  have hErr₀ : 0 ≤ (∫ a : ℝ × ℝ, (a.1 - a.2) ^ (2 : ℕ) ∂κ) := integral_nonneg fun a => sq_nonneg _
  have hG₀ : 0 ≤ (∫ a : ℝ × ℝ, a.2 ^ (2 : ℕ) ∂κ) := integral_nonneg fun a => sq_nonneg _
  apply (cjGaussianHorizontal_increment_variance_le hP hG hClock c d).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul hcSq hError hErr₀ (sq_nonneg M))
      (mul_le_mul hcdSq hGaussian hG₀ (sq_nonneg r))) (by positivity)

end SineBetaMom

end
