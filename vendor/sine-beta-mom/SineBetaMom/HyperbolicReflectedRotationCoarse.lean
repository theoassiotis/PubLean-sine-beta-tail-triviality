module

public import SineBetaMom.HyperbolicReflectedRotationLeftSum

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

theorem aemeasurable_hyperbolicReflectedSourceHorizontalDriver
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (h0 : ∀ ω, P.noise 0 ω = (0,0)) {T : ℝ} (hT : 0 ≤ T) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (q δ : ℝ) {I : ℝ → P.Sample → ℝ} {s : ℝ} (hs : s ∈ Icc 0 T)
    (hI : AEMeasurable (I s) P.law) :
    AEMeasurable (hyperbolicReflectedSourceHorizontalDriver P X q δ I s) P.law := by
  apply hI.sub
  apply aemeasurable_intervalPrimitive_of_continuousOn hT hs
  · intro t _
    have h := (measurable_hyperbolicReflectedSourceHorizontalCoeff_past t q δ h0 hX).mono
      (noisePast_le_space hP t) le_rfl
    exact (measurable_const.mul h.snd).aemeasurable
  · filter_upwards [hCont,hP.2.1] with ω hω hBω
    exact continuousOn_const.mul (continuousOn_hyperbolicReflectedSourceHorizontalCoeff q δ hω hBω.1).snd

/-- The horizontal coefficient is substituted into the actual recentered
driver. The deterministic recentering primitive stays in the left sums. -/
theorem tendstoInMeasure_hyperbolicReflectedSourceCoarse_of_stochastic_substitution
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (h0 : ∀ ω, P.noise 0 ω = (0,0)) {s : ℝ} (hs : 0 ≤ s) {X : ℝ → P.Sample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc 0 s))
    (q δ : ℝ) (H : ℝ → P.Sample → ℝ)
    (hH : ∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (H t))
    (hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => H t ω) (Icc 0 s))
    {I : ℝ → P.Sample → ℝ} (hIM : ∀ t, AEMeasurable (I t) P.law) {J : P.Sample → ℝ}
    (hStoch : let τ := phaseEulerUniformGrid 0 s
      TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
        H (τ n j) ω*(I (τ n (j+1)) ω-I (τ n j) ω)) atTop J) :
    let τ := phaseEulerUniformGrid 0 s
    let W := hyperbolicReflectedSourceHorizontalDriver P X q δ I
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      H (τ n j) ω*(W (τ n (j+1)) ω-W (τ n j) ω))
      atTop (fun ω => J ω-∫ t in 0..s, H t ω*hyperbolicReflectedSourceDrift P X q δ t ω) := by
  intro τ W
  let G := hyperbolicReflectedSourceDrift P X q δ
  let L (t : ℝ) (ω : P.Sample) := ∫ u in 0..t, G u ω
  let A (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n,
    H (τ n j) ω*(I (τ n (j+1)) ω-I (τ n j) ω)
  let B (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n,
    H (τ n j) ω*(L (τ n (j+1)) ω-L (τ n j) ω)
  have hGM (t : ℝ) : AEMeasurable (G t) P.law := by
    have h := (measurable_hyperbolicReflectedSourceHorizontalCoeff_past t q δ h0 hX).mono
      (noisePast_le_space hP t) le_rfl
    exact (measurable_const.mul h.snd).aemeasurable
  have hGC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => G t ω) (Icc 0 s) := by
    filter_upwards [hCont,hP.2.1] with ω hω hBω
    exact continuousOn_const.mul (continuousOn_hyperbolicReflectedSourceHorizontalCoeff q δ hω hBω.1).snd
  have hHM (t : ℝ) : AEMeasurable (H t) P.law :=
    ((hH t).mono (noisePast_le_space hP t) le_rfl).aemeasurable
  have hL (t : ℝ) (ht : t ∈ Icc 0 s) : AEMeasurable (L t) P.law :=
    aemeasurable_intervalPrimitive_of_continuousOn hs ht (fun t _ => hGM t) hGC
  have hAM (n : ℕ) : AEMeasurable (A n) P.law :=
    Finset.aemeasurable_fun_sum _ fun j _ => (hHM _).mul ((hIM _).sub (hIM _))
  have hBM (n : ℕ) : AEMeasurable (B n) P.law :=
    Finset.aemeasurable_fun_sum _ fun j hj => (hHM _).mul
      ((hL _ (phaseEulerUniformGrid_mem_Icc_zero hs (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))).sub
        (hL _ (phaseEulerUniformGrid_mem_Icc_zero hs (Finset.mem_range.mp hj).le)))
  have hBD : TendstoInMeasure P.law B atTop (fun ω => ∫ u in 0..s, H u ω*G u ω) :=
    tendstoInMeasure_uniform_primitive_mul hs (fun t _ => hHM t) (fun t _ => hGM t) hHC hGC
  have hAB := tendstoInMeasure_map_continuous_real_pair hAM hBM hStoch hBD
    (φ := fun p => p.1-p.2) (by fun_prop)
  refine hAB.congr ?_ EventuallyEq.rfl
  intro n
  apply Eventually.of_forall
  intro ω
  change A n ω - B n ω = _
  unfold A B W hyperbolicReflectedSourceHorizontalDriver L
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end SineBetaMom

end
