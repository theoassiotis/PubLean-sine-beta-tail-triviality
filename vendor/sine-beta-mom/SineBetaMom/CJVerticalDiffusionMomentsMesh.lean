module

public import SineBetaMom.CJVerticalDiffusionMomentsLaw

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

theorem tendsto_cjVerticalStepIndex_ratio {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (cjVerticalStepIndex n t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hLower : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
  · apply Eventually.of_forall
    intro n
    have hNp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hFloor := Nat.lt_succ_floor (((n : ℝ) + 1) * t)
    have hInvN : (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := by field_simp
    apply (le_div_iff₀ hNp).2
    have hIndex : cjVerticalStepIndex n t = ⌊((n : ℝ) + 1) * t⌋₊ := by
      simp [cjVerticalStepIndex]
    rw [hIndex]
    push_cast at hFloor
    nlinarith
  · apply Eventually.of_forall
    intro n
    have hNp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hNp).2
    have hFloor := Nat.floor_le (mul_nonneg hNp.le ht)
    simpa only [cjVerticalStepIndex, Nat.cast_add, Nat.cast_one, mul_comm] using hFloor

/-- The fixed physical-time version of the vertical Gaussian log-MGF
limit, on precisely the `N=n+1` staircase used in (51). -/
theorem tendsto_log_mgf_cjVerticalStepY {β δ t : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (r : ℝ) :
    Tendsto (fun n => Real.log (∫ x, Real.exp (r * Real.log (cjVerticalStepY (n := n) x t))
      ∂cjVerticalSourceLaw β δ n)) atTop
      (𝓝 ((2*r*(2*δ+1-r)/β) * Real.log (1-t))) :=
  tendsto_log_mgf_cjVerticalY hβ hδ r (fun n => cjVerticalStepIndex_le ht₀ ht₁) ht₁
    (tendsto_cjVerticalStepIndex_ratio ht₀)

theorem eventually_integrable_exp_log_cjVerticalStepY {β δ t : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (r : ℝ) :
    ∀ᶠ n in atTop, Integrable (fun x => Real.exp (r * Real.log (cjVerticalStepY (n := n) x t)))
      (cjVerticalSourceLaw β δ n) :=
  eventually_integrable_exp_log_cjVerticalY hβ hδ r (fun n => cjVerticalStepIndex_le ht₀ ht₁) ht₁
    (tendsto_cjVerticalStepIndex_ratio ht₀)

end SineBetaMom

end
