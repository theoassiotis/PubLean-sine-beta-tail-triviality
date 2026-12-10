module

public import SineBetaMom.HyperbolicReflectedRotationCoarse
public import SineBetaMom.BrownianAdaptedIntegralSubstitution

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SineBetaMom

/-- The reflected horizontal driver is the stopped bounded-coefficient
Brownian primitive with its exact compensator subtracted. On every
cutoff, its actual weighted left sums recover the reflected position. -/
theorem exists_hyperbolicReflectedSourceHorizontalDriver
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (h0 : ∀ ω, P.noise 0 ω = (0,0)) {T : ℝ} (hT : 0 < T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (q δ : ℝ)
    (hLeft : ∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω))) :
    ∃ I : ℝ → P.Sample → ℝ,
      (let τ := phaseEulerUniformGrid 0 T
       let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
       ∀ s ∈ Icc 0 T, TendstoInMeasure P.law (fun n ω =>
         ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
           ((F (τ n j) ω).1 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 +
             (F (τ n j) ω).2 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).2))
         atTop (I s)) ∧
      (∀ s ∈ Icc 0 T, AEMeasurable (hyperbolicReflectedSourceHorizontalDriver P X q δ I s) P.law) ∧
      (∀ s ∈ Icc 0 T, let τ := phaseEulerUniformGrid 0 s
        let W := hyperbolicReflectedSourceHorizontalDriver P X q δ I
        TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
          hyperbolicReflectedSourceHeight P X q δ (τ n j) ω *
            (W (τ n (j+1)) ω-W (τ n j) ω))
          atTop (fun ω => hyperbolicReflectedSourceHorizontal P X q δ s ω-
            hyperbolicReflectedSourceHorizontal P X q δ 0 ω)) := by
  let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
  have hF (t : ℝ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (F t) :=
    measurable_hyperbolicReflectedSourceHorizontalCoeff_past t q δ h0 hX
  have hFb (t : ℝ) (ω : P.Sample) : ‖F t ω‖ ≤ 1 :=
    norm_hyperbolicReflectedSourceHorizontalCoeff_le P X q δ t ω
  have hFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 T) := by
    filter_upwards [hCont,hP.2.1] with ω hXω hBω
    exact continuousOn_hyperbolicReflectedSourceHorizontalCoeff q δ hXω hBω.1
  let I := brownianAdaptedStoppedPrimitive hP hF hFb hFC
  have hIM (t : ℝ) : AEMeasurable (I t) P.law :=
    aemeasurable_brownianAdaptedStoppedPrimitive hP hF hFb hFC t
  have hI₂ (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (I t) 2 P.law ∧
      Tendsto (fun n => eLpNorm (brownianAdaptedUniformSum P F 0 t n-I t) 2 P.law) atTop (𝓝 0) := by
    have hC : ∀ᵐ ω ∂P.law, ContinuousOn (fun r => F r ω) (Icc 0 t) :=
      hFC.mono fun _ h => h.mono (Icc_subset_Icc le_rfl ht.2)
    dsimp only [I]
    rw [brownianAdaptedStoppedPrimitive_eq hP hF hFb hFC ht hC]
    exact (brownianAdaptedUniformIntegral_spec hP hF hFb ht.1 hC).2
  refine ⟨I, fun s hs => tendstoInMeasure_brownianAdaptedStoppedPrimitive_prefix hP hT hF hFb hFC hs,
    fun s hs => aemeasurable_hyperbolicReflectedSourceHorizontalDriver hP h0 hT.le hX hCont q δ hs (hIM s), ?_⟩
  intro s hs
  let W := hyperbolicReflectedSourceHorizontalDriver P X q δ I
  let τ := phaseEulerUniformGrid 0 s
  have hCs : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 s) :=
    hCont.mono fun _ h => h.mono (Icc_subset_Icc le_rfl hs.2)
  apply tendstoInMeasure_hyperbolicReflectedSourceLeftSum_of_clipped hP h0 hs.1 hX hCs q δ W
  intro τ' M
  let H := hyperbolicReflectedSourceClippedHeight P X q δ M
  let K (t : ℝ) (ω : P.Sample) := H t ω • F t ω
  have hH (t : ℝ) : @Measurable P.Sample ℝ (noisePast P t) _ (H t) :=
    measurable_hyperbolicReflectedSourceClippedHeight_past q δ M t h0 hX
  have hHb (t : ℝ) (ω : P.Sample) : |H t ω| ≤ (M:ℝ) :=
    abs_hyperbolicReflectedSourceClippedHeight_le P X q δ M t ω
  have hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => H t ω) (Icc 0 s) := by
    filter_upwards [hCs,hP.2.1] with ω hXω hBω
    exact continuousOn_hyperbolicReflectedSourceClippedHeight q δ M hXω hBω.1
  have hFCs : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => F t ω) (Icc 0 s) :=
    hFC.mono fun _ h => h.mono (Icc_subset_Icc le_rfl hs.2)
  have hK (t : ℝ) : @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (K t) :=
    (hH t).smul (hF t)
  have hKb (t : ℝ) (ω : P.Sample) : ‖K t ω‖ ≤ (M:ℝ) := by
    rw [show K t ω = H t ω • F t ω from rfl, norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (hHb t ω) (hFb t ω) (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have hKC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => K t ω) (Icc 0 s) := by
    filter_upwards [hHC,hFCs] with ω hHω hFω
    exact hHω.smul hFω
  let J := brownianAdaptedUniformIntegral hP hK hKb hs.1 hKC
  have hJ₂ := (brownianAdaptedUniformIntegral_spec hP hK hKb hs.1 hKC).2
  have hJ : TendstoInMeasure P.law (brownianAdaptedUniformSum P K 0 s) atTop J :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hJ₂.2
  have hStoch : TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      H (τ n j) ω*(I (τ n (j+1)) ω-I (τ n j) ω)) atTop J := by
    exact tendstoInMeasure_brownianAdaptedIntegral_substitution hP hF hFb hH hHb
      hs.1 hFCs hHC I (fun t ht => hI₂ t (Icc_subset_Icc le_rfl hs.2 ht)) hJ₂.1 hJ₂.2
  refine ⟨(fun ω => J ω-∫ t in 0..s, H t ω*hyperbolicReflectedSourceDrift P X q δ t ω), ?_,?_⟩
  · exact tendstoInMeasure_hyperbolicReflectedSourceCoarse_of_stochastic_substitution
      hP h0 hs.1 hX hCs q δ H hH hHC hIM hStoch
  · exact tendstoInMeasure_hyperbolicReflectedSourceWeightedPosition
      hP h0 hs.1 hX hCs q δ hLeft H hH hHC (Nat.cast_nonneg M) hHb hJ

end SineBetaMom

end
