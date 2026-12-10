module

public import SineBetaMom.HyperbolicBrownianPath
public import SineBetaMom.DiracGreenContinuous
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

theorem continuousOn_hyperbolicPhysicalTime (β : ℝ) :
    ContinuousOn (hyperbolicPhysicalTime β) (Ico (0:ℝ) 1) := by
  intro t ht
  have h := (Real.continuousAt_log (sub_ne_zero.mpr ht.2.ne')).comp
    (continuous_const.sub continuous_id).continuousAt
  exact (continuousAt_const.mul h).continuousWithinAt

theorem continuousOn_hyperbolicLimitPath {β δ : ℝ} {B W : ℝ → ℝ}
    (hB : Continuous B) (hW : Continuous W) :
    ContinuousOn (hyperbolicLimitPath β δ B W).x (Ico (0:ℝ) 1) ∧
    ContinuousOn (hyperbolicLimitPath β δ B W).y (Ico (0:ℝ) 1) := by
  exact ⟨(hW.comp (continuous_hyperbolicClock hB _)).comp_continuousOn (continuousOn_hyperbolicPhysicalTime β),
    (continuous_hyperbolicHeight hB _).comp_continuousOn (continuousOn_hyperbolicPhysicalTime β)⟩

/-- The limiting Brownian Green kernel is square integrable with simple
nonzero eigenvalues. The radius-zero-rank path estimates handle time one. -/
theorem ae_hyperbolicBrownianPath_simpleSpectrum {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) :
    ∀ᵐ p ∂μ.prod ν,
      let P := hyperbolicLimitPath β δ (extendOneSidedPath p.1) (extendOneSidedPath p.2)
      let hMeas := measurable_hyperbolicLimitPath (continuous_extendOneSidedPath p.1)
        (continuous_extendOneSidedPath p.2) (β := β) (δ := δ)
      ∃ hK : Integrable (fun q => ‖diracResolventKernel P q‖^2) (diracTimeVolume.prod diracTimeVolume),
        ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
          (Module.End.eigenspace (diracResolventOperator P hMeas.1 hMeas.2 hK).toLinearMap a) ≤ 1 := by
  let c := hyperbolicDecayRate β δ
  have hc : 0 < c := by unfold c hyperbolicDecayRate; positivity
  let η := min (c/2) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηc : η < c := (min_le_left _ _).trans_lt (by linarith)
  have hη₄ : η ≤ 1/4 := min_le_right _ _
  filter_upwards [ae_diracPathBounds_hyperbolicBrownian hμ hν hβ hδ] with p hp
  obtain ⟨κ,hκ₁,hP⟩ := hp η hη hηc
  let P := hyperbolicLimitPath β δ (extendOneSidedPath p.1) (extendOneSidedPath p.2)
  have hκ : 0 < κ := zero_lt_one.trans_le hκ₁
  have hX := continuous_extendOneSidedPath p.1
  have hY := continuous_extendOneSidedPath p.2
  obtain ⟨hPX,hPY⟩ := measurable_hyperbolicLimitPath (β := β) (δ := δ) hX hY
  obtain ⟨hCX,hCY⟩ := continuousOn_hyperbolicLimitPath (β := β) (δ := δ) hX hY
  have h1 : -1 < c-η := by linarith
  have h2 : 0 ≤ c+η := by linarith
  have h3 : 0 < c-η := by linarith
  have h13 : c+η-2 < c-η := by linarith
  have h23 : c+η-1 < c-η := by linarith
  change DiracPathBounds P 0 (c-η) (c+η) (c-η) κ at hP
  let hK := integrable_diracResolventKernel_sq hκ h1 h3 h13 h23 hP hPX hPY
  exact ⟨hK, fun a ha => diracResolventOperator_finrank_le_one_of_continuous_pathBounds
    hP hκ h1 h2 h3 h23 hPX hPY hCX hCY hK ha⟩

end SineBetaMom

end
