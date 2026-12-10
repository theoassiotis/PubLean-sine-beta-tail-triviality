module

public import SineBetaMom.CJVerticalDiffusionMomentsMesh
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SineBetaMom

noncomputable def cjVerticalDiffusionTime (β t : ℝ) : ℝ := -(4/β) * Real.log (1-t)

theorem cjVerticalDiffusionTime_nonneg {β t : ℝ} (hβ : 0 < β) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    0 ≤ cjVerticalDiffusionTime β t := by
  have hLog : Real.log (1-t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  unfold cjVerticalDiffusionTime
  rw [neg_mul]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hLog)

/-- The precise one-time Gaussian law for the vertical logarithm. -/
noncomputable def cjVerticalDiffusionGaussian (β δ t : ℝ) (hβ : 0 < β) (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    Measure ℝ :=
  gaussianReal (-(δ+1/2) * cjVerticalDiffusionTime β t)
    (NNReal.mk (cjVerticalDiffusionTime β t) (cjVerticalDiffusionTime_nonneg hβ ht₀ ht₁))

theorem cgf_cjVerticalDiffusionGaussian {β δ t : ℝ} (hβ : 0 < β) (ht₀ : 0 ≤ t) (ht₁ : t < 1)
    (r : ℝ) :
    cgf id (cjVerticalDiffusionGaussian β δ t hβ ht₀ ht₁) r =
      (2*r*(2*δ+1-r)/β) * Real.log (1-t) := by
  change Real.log (mgf id (gaussianReal _ _) r) = _
  rw [mgf_id_gaussianReal, Real.log_exp]
  simp only [NNReal.coe_mk]
  dsimp [cjVerticalDiffusionTime]
  ring

/-- The exact finite log MGFs converge to those of the Gaussian whose
physical-time variance is `-(4/β)log(1-t)` and drift is `-(δ+1/2)`. -/
theorem tendsto_log_mgf_cjVerticalStepY_gaussian {β δ t : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (r : ℝ) :
    Tendsto (fun n => Real.log (∫ x, Real.exp (r * Real.log (cjVerticalStepY (n := n) x t))
      ∂cjVerticalSourceLaw β δ n)) atTop
      (𝓝 (cgf id (cjVerticalDiffusionGaussian β δ t hβ ht₀ ht₁) r)) := by
  rw [cgf_cjVerticalDiffusionGaussian]
  exact tendsto_log_mgf_cjVerticalStepY hβ hδ ht₀ ht₁ r

end SineBetaMom

end
