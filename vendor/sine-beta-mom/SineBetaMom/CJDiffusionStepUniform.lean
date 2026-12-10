module

public import SineBetaMom.CJDiffusionStepScaling

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

/-- Uniform large-rank scaling on the compact initial part of the source mesh. -/
def CJDiffusionUniformMoment (β T : ℝ) (F : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ℕ, j+1 < N → (j:ℝ)/(N:ℝ) ≤ T →
    |(N:ℝ)*F (β/2*((N-j-1:ℕ):ℝ)) - (2*c/β)/(1-(j:ℝ)/(N:ℝ))| < ε

private theorem tendsto_scaled_cjDiffusion_vertical_variance {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun s : ℝ => s*((∫ p, (p.1-1)^(2:ℕ) ∂cjDiffusionStepLaw s d) -
      (∫ p, p.1-1 ∂cjDiffusionStepLaw s d)^2)) atTop (𝓝 2) := by
  let m (s : ℝ) := ∫ p, p.1-1 ∂cjDiffusionStepLaw s d
  have hMean : Tendsto (fun s : ℝ => s*m s) atTop (𝓝 (-d)) := tendsto_scaled_cjDiffusionStep_vertical hd
  have hCorrection : Tendsto (fun s : ℝ => s*(m s)^2) atTop (𝓝 0) := by
    have h := (hMean.pow 2).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    change (s*m s)^2*s⁻¹ = s*(m s)^2
    field_simp [hs.ne']
  have hVar := (tendsto_scaled_cjDiffusionStep_vertical_sq hd).sub hCorrection
  simpa only [sub_zero, mul_sub] using hVar

/-- The drift, diagonal covariance entries, and fourth moments have the
uniform bulk limits used in Li–Valkó v1 (53)–(56). -/
theorem cjDiffusionStep_uniform_moments {β δ T : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : T < 1) :
    CJDiffusionUniformMoment β T (fun s => ∫ p, p.1-1 ∂cjDiffusionStepLaw s (2*δ)) (-(2*δ)) ∧
    CJDiffusionUniformMoment β T (fun s => ∫ p, ((p.1+1)*p.2)^(2:ℕ) ∂cjDiffusionStepLaw s (2*δ)) 2 ∧
    CJDiffusionUniformMoment β T
      (fun s => (∫ p, (p.1-1)^(2:ℕ) ∂cjDiffusionStepLaw s (2*δ)) -
        (∫ p, p.1-1 ∂cjDiffusionStepLaw s (2*δ))^2) 2 ∧
    CJDiffusionUniformMoment β T (fun s => ∫ p, (p.1-1)^(4:ℕ) ∂cjDiffusionStepLaw s (2*δ)) 0 ∧
    CJDiffusionUniformMoment β T (fun s => ∫ p, ((p.1+1)*p.2)^(4:ℕ) ∂cjDiffusionStepLaw s (2*δ)) 0 := by
  have hd : 0 ≤ 2*δ := by positivity
  exact ⟨cjDiffusionStep_uniform_rescaling hβ hT (tendsto_scaled_cjDiffusionStep_vertical hd),
    cjDiffusionStep_uniform_rescaling hβ hT (tendsto_scaled_cjDiffusionStep_horizontal_sq hd),
    cjDiffusionStep_uniform_rescaling hβ hT (tendsto_scaled_cjDiffusion_vertical_variance hd),
    cjDiffusionStep_uniform_rescaling hβ hT (tendsto_scaled_cjDiffusionStep_vertical_four hd),
    cjDiffusionStep_uniform_rescaling hβ hT (tendsto_scaled_cjDiffusionStep_horizontal_four hd)⟩

end SineBetaMom

end
