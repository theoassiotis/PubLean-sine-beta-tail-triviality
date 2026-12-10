module

public import SineBetaMom.HyperbolicReflectedRotationDriverLaw
public import SineBetaMom.HyperbolicUpwardFiniteLawRealTime
public import SineBetaMom.HyperbolicEndpointSourceRotationTransport
import SineBetaMom.BrownianLeftSumLocalization

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

private theorem map_hyperbolicEndpointSourceNoise_finite {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {m : ℕ} (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i) :
    (hyperbolicEndpointSourceModel μB μW).law.map
        (fun p i => (hyperbolicEndpointSourceModel μB μW).noise (s i) p) =
      (μB.prod μW).map (fun p i => (p.2 (s i).toNNReal,p.1 (s i).toNNReal)) := by
  let D := hyperbolicEndpointSourcePositivePair
  let F (p : OneSidedRealPath × OneSidedRealPath) (i : Fin m) :=
    (p.2 (s i).toNNReal,p.1 (s i).toNNReal)
  have hD := measurePreserving_hyperbolicEndpointSourcePositivePair hB hW
  have hF : Measurable F := Measurable.of_eval fun i =>
    ((ContinuousMap.measurable_eval (s i).toNNReal).comp measurable_snd).prodMk
      ((ContinuousMap.measurable_eval (s i).toNNReal).comp measurable_fst)
  have hEq : (fun p i => (hyperbolicEndpointSourceModel μB μW).noise (s i) p) = F ∘ D :=
    funext fun p => funext fun i => hyperbolicEndpointSourceModel_noise_of_nonneg μB μW p (hs i)
  rw [hEq,← Measure.map_map hF hD.measurable,hD.map_eq]

private theorem exp_hyperbolicReflectedSourceVerticalDriver_add_time (P : PhaseModel)
    (X : ℝ → P.Sample → ℝ) (q δ t : ℝ) (ω : P.Sample) :
    Real.exp (hyperbolicReflectedSourceVerticalDriver P X q δ t ω+(δ+1/2)*t) =
      hyperbolicReflectedSourceHeight P X q δ t ω := by
  change Real.exp (Real.log (hyperbolicReflectedSourceHeight P X q δ t ω)-(δ+1/2)*t+(δ+1/2)*t) = _
  rw [sub_add_cancel, Real.exp_log]
  exact hyperbolicReflectedRotationY_pos q _ (hyperbolicEndpointSourceHeight_pos P δ t ω)

private theorem ae_sourcePosition_continuousOn {μB μW : Measure OneSidedRealPath}
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath}
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ∀ t : ℝ, X t p = H p t.toNNReal) (T : ℝ) :
    ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ContinuousOn (fun t => X t p) (Icc 0 T) := by
  filter_upwards [hEq] with p hp
  have h : (fun t => X t p) = extendOneSidedPath (H p) := funext hp
  rw [h]
  exact (continuous_extendOneSidedPath (H p)).continuousOn

/-- The rotated source left-sum limits identify the entire stopped
reflected geometry under the exact likelihood at that cutoff. -/
theorem hasLaw_hyperbolicReflectedUpwardStopped_of_prefix
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (q δ : ℝ) (hδ : δ+1 ≠ 0) (T : ℝ≥0)
    {H : HyperbolicEndpointSourceSample → OneSidedRealPath}
    {X I : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hX0 : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law, X 0 p = 0)
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law, ∀ t : ℝ, X t p = H p t.toNNReal) :
    let P := hyperbolicEndpointSourceModel μB μW
    (∀ t ≥ 0, @Measurable P.Sample ℝ (noisePast P t) _ (X t)) →
    (∀ a b, 0 ≤ a → a ≤ b →
      TendstoInMeasure P.law (hyperbolicNormalizedLeftSum P (δ+1/2) a b) atTop
        (fun ω => (X b ω-X a ω)/(hyperbolicEndpointSourceHeight P δ a ω))) →
    (let τ := phaseEulerUniformGrid 0 (T:ℝ)
     let F := hyperbolicReflectedSourceHorizontalCoeff P X q δ
     ∀ s ∈ Icc 0 (T:ℝ), TendstoInMeasure P.law (fun n ω =>
       ∑ j ∈ Finset.range (brownianUniformTiltPrefix (T:ℝ) s n),
         ((F (τ n j) ω).1 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).1 +
           (F (τ n j) ω).2 * (noiseIncrement P (τ n j) (τ n (j+1)) ω).2))
       atTop (I s)) →
    (∀ s ∈ Icc 0 (T:ℝ), AEMeasurable (hyperbolicReflectedSourceHorizontalDriver P X q δ I s) P.law) →
    (∀ s ∈ Icc 0 (T:ℝ), let τ := phaseEulerUniformGrid 0 s
      let W := hyperbolicReflectedSourceHorizontalDriver P X q δ I
      TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
        hyperbolicReflectedSourceHeight P X q δ (τ n j) ω *
          (W (τ n (j+1)) ω-W (τ n j) ω))
        atTop (fun ω => hyperbolicReflectedSourceHorizontal P X q δ s ω-
          hyperbolicReflectedSourceHorizontal P X q δ 0 ω)) →
    HasLaw (fun p => hyperbolicEndpointReflectedGeometry q (hyperbolicEndpointSourceStoppedGeometry δ T H p))
      ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T))
      (P.law.withDensity (fun p => ENNReal.ofReal (hyperbolicEndpointSourceLikelihood P X q δ T p))) := by
  intro P hX hLeft hI hWM hWeighted
  let L := fun p => ENNReal.ofReal (hyperbolicEndpointSourceLikelihood P X q δ T p)
  let ν := P.law.withDensity L
  let W := hyperbolicReflectedSourceHorizontalDriver P X q δ I
  let B := hyperbolicReflectedSourceVerticalDriver P X q δ
  let R := hyperbolicReflectedSourceHorizontal P X q δ
  let Y := hyperbolicReflectedSourceHeight P X q δ
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  have hP : IsBrownianNoise P := isBrownianNoise_hyperbolicEndpointSourceModel hB hW
  have h0 (p : P.Sample) : P.noise 0 p = (0,0) := hyperbolicEndpointSourceModel_noise_zero μB μW p
  have hCont := ae_sourcePosition_continuousOn hEq (T:ℝ)
  have hFD (m : ℕ) (s : Fin m → ℝ) (hs : ∀ i, s i ∈ Icc 0 (T:ℝ)) :
      HasLaw (fun p i => (W (s i) p,B (s i) p))
        ((μB.prod μW).map (fun p i => (p.2 (s i).toNNReal,p.1 (s i).toNNReal))) ν := by
    have hD := hasLaw_hyperbolicReflectedSourceDrivers_finite_of_prefix hP h0 T.coe_nonneg hX hX0 hCont
      q δ hδ hLeft hI hs
    rw [map_hyperbolicEndpointSourceNoise_finite hB hW s (fun i => (hs i).1)] at hD
    exact hD
  let s0 : Fin 0 → ℝ := Fin.elim0
  have hν := hFD 0 s0 (fun i => Fin.elim0 i)
  have hF0 : Measurable (fun (p : OneSidedRealPath × OneSidedRealPath) (i : Fin 0) =>
      (p.2 (s0 i).toNNReal,p.1 (s0 i).toNNReal)) := Measurable.of_eval fun i => Fin.elim0 i
  let : IsProbabilityMeasure
      ((μB.prod μW).map (fun (p : OneSidedRealPath × OneSidedRealPath) (i : Fin 0) =>
        (p.2 (s0 i).toNNReal,p.1 (s0 i).toNNReal))) :=
    (Measure.isProbabilityMeasure_map_iff hF0.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hAC : ν ≪ P.law := withDensity_absolutelyContinuous P.law L
  have hR0 : ∀ᵐ p ∂ν, R 0 p = 0 := by
    filter_upwards [hX0.filter_mono hAC.ae_le] with p hp
    exact hyperbolicReflectedSourceHorizontal_zero q δ (h0 p) hp
  have hY (t : ℝ) (p : P.Sample) : Real.exp (B t p+(δ+1/2)*t) = Y t p :=
    exp_hyperbolicReflectedSourceVerticalDriver_add_time P X q δ t p
  have hYMeas (s : ℝ) (hs : 0 ≤ s) : Measurable (Y s) :=
    (measurable_hyperbolicReflectedSourceHeight_past hs q δ h0 (hX s hs)).mono
      (noisePast_le_space hP s) le_rfl
  have hLim (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) :
      TendstoInMeasure ν (fun n ω =>
        let τ := phaseEulerUniformGrid 0 s
        ∑ j ∈ Finset.range n, Y (τ n j) ω * (W (τ n (j+1)) ω-W (τ n j) ω))
        atTop (fun ω => R s ω-R 0 ω) := by
    apply tendstoInMeasure_of_absolutelyContinuous hAC _ (hWeighted s hs)
    intro n
    apply Finset.aemeasurable_fun_sum
    intro j hj
    have hlt : j < n := Finset.mem_range.mp hj
    have hn : 0 < n := Nat.zero_lt_of_lt hlt
    let τ := phaseEulerUniformGrid 0 s n
    have hL := phaseEulerUniformGrid_mem_Icc hs.1 hn hlt.le
    have hR := phaseEulerUniformGrid_mem_Icc hs.1 hn (Nat.succ_le_of_lt hlt)
    exact (hYMeas (τ j) hL.1).aemeasurable.mul
      ((hWM (τ (j+1)) ⟨hR.1,hR.2.trans hs.2⟩).sub (hWM (τ j) ⟨hL.1,hL.2.trans hs.2⟩))
  let G (p : P.Sample) :=
    hyperbolicEndpointReflectedGeometry q (hyperbolicEndpointSourceStoppedGeometry δ T H p)
  have hG := ae_hyperbolicEndpointReflectedSourceStoppedGeometry_apply δ q T hEq L
  have hRender : ∀ᵐ p ∂ν, ∀ u : ℝ≥0, G p u =
      (R (min (u:ℝ) (T:ℝ)) p,Real.exp (B (min (u:ℝ) (T:ℝ)) p+(δ+1/2)*min (u:ℝ) (T:ℝ))) := by
    filter_upwards [hG] with p hp u
    have hArg : (↑(min u T) : ℝ) = min (u:ℝ) (T:ℝ) := NNReal.coe_min _ _
    rw [hY,← hArg]
    exact hp u
  have hLaw := hasLaw_hyperbolicUpwardGeometry_stopped_realTime hB hW δ T.coe_nonneg hFD hR0
    (fun s hs => by simpa only [hY] using hLim s hs) hRender
  simpa only [Real.toNNReal_coe] using hLaw

end SineBetaMom

end
