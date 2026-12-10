module

public import SineBetaMom.BrownianAdaptedIntegralWeightedError

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem integral_brownianAdaptedWeightedIntegralRow_error_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M)
    {H : ℝ → P.Sample → ℝ} (hH : ∀ t, @Measurable _ _ (noisePast P t) _ (H t))
    {K : ℝ} (hHB : ∀ t ω, |H t ω| ≤ K)
    (σ : ℕ → ℝ) (hσ : Monotone σ) (k : ℕ)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ 0) (σ k)))
    {J : P.Sample → ℝ} (hJ : MemLp J 2 P.law)
    (hJT : Tendsto (fun r ↦ eLpNorm
      (brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F)
        (brownianAdaptedSubdivision σ r) (k*r) - J) 2 P.law) atTop (𝓝 0))
    {d η : ℝ} (hmesh : ∀ i < k, σ (i+1)-σ i < d)
    (hMod : ∀ s ∈ Icc (σ 0) (σ k), ∀ t ∈ Icc (σ 0) (σ k), dist s t < d →
      (∫ ω, (H s ω-H t ω)^2 ∂P.law) ≤ η) :
    (∫ ω, (brownianAdaptedWeightedIntegralRow hNoise hF hFB H σ hσ k hCont ω-J ω)^2 ∂P.law) ≤
      2*M^2*η*(σ k-σ 0) := by
  let R := brownianAdaptedWeightedIntegralRow hNoise hF hFB H σ hσ k hCont
  let T := brownianAdaptedWeightedFineSum P F H σ k
  let U (r : ℕ) := brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F)
    (brownianAdaptedSubdivision σ r) (k*r)
  obtain ⟨hR,hT,hTR⟩ := tendsto_brownianAdaptedWeightedFineSum_row hNoise hF hFB hH hHB σ hσ k hCont
  have hHF (t : ℝ) : @Measurable _ _ (noisePast P t) _ (brownianAdaptedMultiplyCoefficient H F t) :=
    (hH t).smul (hF t)
  have hU (r : ℕ) : MemLp (U r) 2 P.law :=
    brownianAdaptedPartitionSum_memLp hNoise hHF (brownianAdaptedMultiplyCoefficient_bound hHB hFB)
      _ (monotone_brownianAdaptedSubdivision hσ r) _
  have hTL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' T hT R hR).mpr hTR
  have hUL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU J hJ).mpr hJT
  have hSq := (hTL.sub hUL).norm.pow 2
  have hBound : ∀ᶠ r : ℕ in atTop,
      ‖(hT r).toLp (T r)-(hU r).toLp (U r)‖^2 ≤ 2*M^2*η*(σ k-σ 0) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    rw [← MemLp.toLp_sub, sq_norm_toLp_real]
    exact integral_brownianAdaptedWeightedFineSum_error_sq_le hNoise hF hFB hH hHB σ hσ k hr hmesh hMod
  have h := le_of_tendsto hSq hBound
  rwa [← MemLp.toLp_sub, sq_norm_toLp_real] at h

end SineBetaMom

end
