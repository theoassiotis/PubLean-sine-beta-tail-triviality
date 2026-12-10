module

public import SineBetaMom.CJDiffusionStepLaw
import SineBetaMom.CJHyperbolicCoefficientTerminal
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Filter

namespace SineBetaMom

private theorem integrable_cjBetaPrime_shifted_pow {s d e : ℝ} (hs : 4 < s) (hd : 0 ≤ d)
    (he : |e| ≤ 1) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun y => (y+e)^k) (cjBetaPrimeLaw s (s+d+1)) := by
  have hkr : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  let : IsProbabilityMeasure (cjBetaPrimeLaw s (s+d+1)) :=
    cjBetaPrimeLaw_isProbabilityMeasure (by linarith) (by linarith)
  have h₀ := integrable_cjBetaPrime_pow (s := s) (t := s+d+1) (by linarith) (by linarith) k (by linarith)
  refine ((h₀.norm.add (integrable_const 1)).const_mul (2^k)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  change ‖(y+e)^k‖ ≤ 2^k*(‖y^k‖+1)
  rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, abs_pow]
  let M := max (|y|) 1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_right _ _)
  have hAbs : |y+e| ≤ 2*M := by
    have h := (abs_add_le y e).trans (add_le_add (le_max_left |y| 1) (he.trans (le_max_right |y| 1)))
    linarith
  have hPow : M^k ≤ |y|^k+1 := by
    rcases le_total |y| 1 with h | h
    · rw [show M = 1 from max_eq_right h, one_pow]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [show M = |y| from max_eq_left h]
      exact le_add_of_nonneg_right zero_le_one
  calc
    _ ≤ (2*M)^k := pow_le_pow_left₀ (abs_nonneg _) hAbs _
    _ = (2:ℝ)^k * M^k := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

theorem integrable_cjDiffusionStep_vertical_pow {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d)
    {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun p => (p.1-1)^k) (cjDiffusionStepLaw s d) := by
  let : IsProbabilityMeasure (cjPearsonLaw (s+d/2+1)) := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have h := (integrable_cjBetaPrime_shifted_pow hs hd (e := -1) (by norm_num) hk).comp_fst
    (cjPearsonLaw (s+d/2+1))
  simpa only [cjDiffusionStepLaw, sub_eq_add_neg] using h

theorem integrable_cjDiffusionStep_horizontal_pow {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d)
    {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun p => ((p.1+1)*p.2)^k) (cjDiffusionStepLaw s d) := by
  have hkr : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  simp_rw [mul_pow]
  exact (integrable_cjBetaPrime_shifted_pow hs hd (e := 1) (by norm_num) hk).mul_prod
    (integrable_cjPearson_pow (m := s+d/2+1) (by linarith) k (by linarith))

theorem integrable_cjDiffusionStep_cross {s d : ℝ} (hs : 4 < s) (hd : 0 ≤ d) :
    Integrable (fun p => ((p.1+1)*p.2)*(p.1-1)) (cjDiffusionStepLaw s d) := by
  let : IsProbabilityMeasure (cjBetaPrimeLaw s (s+d+1)) :=
    cjBetaPrimeLaw_isProbabilityMeasure (by linarith) (by linarith)
  have h₀ := (integrable_cjBetaPrime_pow (s := s) (t := s+d+1) (by linarith) (by linarith) 2
    (by norm_num; linarith)).sub (integrable_const 1)
  have h₁ : Integrable (fun u : ℝ => u) (cjPearsonLaw (s+d/2+1)) := by
    simpa only [pow_one] using (integrable_cjPearson_pow (m := s+d/2+1) (by linarith) 1 (by norm_num; linarith))
  refine (h₀.mul_prod h₁).congr (Filter.Eventually.of_forall fun p => ?_)
  change (p.1^2-1)*p.2 = ((p.1+1)*p.2)*(p.1-1)
  ring

end SineBetaMom

end
