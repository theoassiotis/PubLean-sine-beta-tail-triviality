module

public import SineBetaMom.CJGaussianHorizontalProbability

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- A real epsilon-tail criterion for ENNReal-valued probabilities. -/
theorem cjGaussianHorizontalConvergence_zero_of_real_budgets {p : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, p n ≤ ENNReal.ofReal ε) :
    Tendsto p atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  filter_upwards [h (r : ℝ) hr'] with n hn
  exact hn.trans (by simpa only [ENNReal.ofReal_coe_nnreal] using hrε.le)

/-- Choose the height cutoff before the three small error parameters.
This is the precise epsilon squeezing behind the horizontal approximation. -/
theorem cjGaussianHorizontalConvergence_squeeze
    (p : ℕ → ℝ≥0∞) (heightBad prefixBad stepBad : ℕ → ℝ → ℝ≥0∞)
    {C R : ℝ} (hR : 0 < R)
    (hTight : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n in atTop, heightBad n B ≤ ENNReal.ofReal ε)
    (hPrefix : ∀ q : ℝ, 0 < q → Tendsto (fun n => prefixBad n q) atTop (𝓝 0))
    (hStep : ∀ a : ℝ, 0 < a → Tendsto (fun n => stepBad n a) atTop (𝓝 0))
    (hBound : ∀ B q a e : ℝ, 0 ≤ B → 0 < q → 0 < a → 0 < e →
      ∀ᶠ n in atTop, p n ≤ heightBad n B + prefixBad n q + stepBad n a +
        ENNReal.ofReal (2 * ((B * (1 + a / 2)) ^ (2 : ℕ) * e +
          (q + B * a / 2) ^ (2 : ℕ)) * C / R ^ (2 : ℕ))) :
    Tendsto p atTop (𝓝 0) := by
  apply cjGaussianHorizontalConvergence_zero_of_real_budgets
  intro ε hε
  have hε₄ : 0 < ε / 4 := by positivity
  obtain ⟨B,hB,hHeight⟩ := hTight (ε / 4) hε₄
  let t (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)
  have ht (N : ℕ) : 0 < t N := by dsimp [t]; positivity
  have htLim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (u : ℝ) := 2 * ((B * (1 + u / 2)) ^ (2 : ℕ) * u +
    (u + B * u / 2) ^ (2 : ℕ)) * C / R ^ (2 : ℕ)
  have hFCont : ContinuousAt F 0 := by dsimp [F]; fun_prop
  have hFLim : Tendsto (fun N => F (t N)) atTop (𝓝 0) := by
    have h := hFCont.tendsto.comp htLim
    simpa only [Function.comp_def, F, zero_div, add_zero, mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  obtain ⟨N,hN⟩ := (hFLim.eventually (eventually_lt_nhds hε₄)).exists
  have hPrefixSmall := (ENNReal.tendsto_nhds_zero.mp (hPrefix (t N) (ht N)))
    (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr hε₄)
  have hStepSmall := (ENNReal.tendsto_nhds_zero.mp (hStep (t N) (ht N)))
    (ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr hε₄)
  filter_upwards [hHeight, hPrefixSmall, hStepSmall,
    hBound B (t N) (t N) (t N) hB (ht N) (ht N) (ht N)] with n hH hP hS hBnd
  apply hBnd.trans
  calc
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) +
        ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
      add_le_add (add_le_add (add_le_add hH hP) hS) (ENNReal.ofReal_le_ofReal hN.le)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε₄.le hε₄.le,
        ← ENNReal.ofReal_add (by positivity) hε₄.le,
        ← ENNReal.ofReal_add (by positivity) hε₄.le]
      congr 1
      ring

end SineBetaMom

end
