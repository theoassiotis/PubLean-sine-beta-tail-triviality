module

public import SineBetaMom.ReversedCanonicalStochasticResidualMesh

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The exact canonical moving-frame hypotheses imply the source phase
integral equation in probability. Compact regularity and the finite-
variation bound are pathwise; no extra stochastic moment is imposed. -/
theorem tendstoInMeasure_reversedCanonicalStochasticPhaseResidual
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b)
    (p : ℝ → P.Sample → ℝ × ℝ) (φ : ℝ → P.Sample → ℝ)
    (f : ℕ → ℕ → P.Sample → ℝ × ℝ) {J : ℝ → ℝ → P.Sample → ℝ}
    (hpM : ∀ t, AEMeasurable (p t) P.law)
    (hφA : ∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (φ t))
    (hfM : ∀ n j, AEMeasurable (f n j) P.law)
    (hJ : HyperbolicNormalizedLeftLimit P (δ+1/2) J)
    (hReg : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => p t ω) (Icc a b) ∧
      ContinuousOn (fun t => φ t ω) (Icc a b) ∧
      (∀ t ∈ Icc a b, p t ω ≠ 0) ∧
      (∀ t ∈ Icc a b, ∃ k : ℤ, φ t ω=canonicalPhasePrincipalAngle (p t ω)+4*Real.pi*(k : ℝ)))
    (hfB : ∀ᵐ ω ∂P.law, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j, j < n →
      ‖f n j ω‖ ≤ C*((b-a)/(n:ℝ)))
    (hStep : ∀ᵐ ω ∂P.law, ∀ n j, j < n →
      let s := phaseEulerUniformGrid a b n j
      let t := phaseEulerUniformGrid a b n (j+1)
      p t ω=(( (p s ω).1-J s t ω*(p s ω).2,
        Real.exp ((noiseIncrement P s t ω).2-(δ+1/2)*((b-a)/(n:ℝ)))*(p s ω).2)+f n j ω))
    (hFV : TendstoInMeasure P.law (fun n ω => reversedCanonicalStochasticFiniteVariationError
      β spectral a b (fun t => p t ω) (fun n j => f n j ω) n) atTop (fun _ => 0)) :
    TendstoInMeasure P.law (reversedCanonicalStochasticPhaseResidual P β δ spectral a b φ)
      atTop (fun _ => 0) := by
  let τ (n : ℕ) := phaseEulerUniformGrid a b n
  let V (n j : ℕ) (ω : P.Sample) := p (τ n (j+1)) ω-p (τ n j) ω
  let W (n j : ℕ) (ω : P.Sample) := reversedCanonicalStochasticNoiseVector (p (τ n j) ω)
    (noiseIncrement P (τ n j) (τ n (j+1)) ω)
  have hV (n j : ℕ) : AEMeasurable (V n j) P.law := (hpM _).sub (hpM _)
  have hW (n j : ℕ) : AEMeasurable (W n j) P.law := by
    have hM : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => reversedCanonicalStochasticNoiseVector q.1 q.2) := by
      unfold reversedCanonicalStochasticNoiseVector canonicalPhaseReversedNoiseOne canonicalPhaseReversedNoiseTwo
      fun_prop
    exact hM.comp_aemeasurable ((hpM _).prodMk (((hP.1 _).sub (hP.1 _)).aemeasurable))
  have hQv (n j : ℕ) : AEMeasurable
      (fun ω => canonicalPhaseAngleHessianQuadratic (p (τ n j) ω) (V n j ω)) P.law :=
    by
      have hPair : AEMeasurable (fun ω => (p (τ n j) ω,V n j ω)) P.law :=
        (hpM (τ n j)).prodMk (hV n j)
      simpa only [Function.comp_def] using
        measurable_reversedCanonicalStochastic_hessianQuadratic.comp_aemeasurable hPair
  have hQw (n j : ℕ) : AEMeasurable
      (fun ω => canonicalPhaseAngleHessianQuadratic (p (τ n j) ω) (W n j ω)) P.law :=
    by
      have hPair : AEMeasurable (fun ω => (p (τ n j) ω,W n j ω)) P.law :=
        (hpM (τ n j)).prodMk (hW n j)
      simpa only [Function.comp_def] using
        measurable_reversedCanonicalStochastic_hessianQuadratic.comp_aemeasurable hPair
  have hD (n j : ℕ) : AEMeasurable
      (fun ω => canonicalPhaseAngleDifferential (p (τ n j) ω) (V n j ω)) P.law :=
    by
      have hPair : AEMeasurable (fun ω => (p (τ n j) ω,V n j ω)) P.law :=
        (hpM (τ n j)).prodMk (hV n j)
      simpa only [Function.comp_def] using
        measurable_reversedCanonicalStochastic_differential.comp_aemeasurable hPair
  have hφ (t : ℝ) : Measurable (φ t) := (hφA t).mono (noisePast_le_space hP t) le_rfl
  have hTaylorM (n : ℕ) : AEStronglyMeasurable (fun ω =>
      reversedCanonicalStochasticTaylorMeshError (fun t => p t ω) (fun t => φ t ω) a b n) P.law := by
    unfold reversedCanonicalStochasticTaylorMeshError
    exact (Finset.aemeasurable_fun_sum _ fun j _ =>
      (((hφ _).aemeasurable.sub (hφ _).aemeasurable).sub (hD n j)).sub ((hQv n j).const_mul (1/2))).aestronglyMeasurable
  have hHessM (n : ℕ) : AEStronglyMeasurable (fun ω => ∑ j ∈ Finset.range n,
      (canonicalPhaseAngleHessianQuadratic (p (τ n j) ω) (V n j ω)-
        canonicalPhaseAngleHessianQuadratic (p (τ n j) ω) (W n j ω))) P.law :=
    (Finset.aemeasurable_fun_sum _ fun j _ => (hQv n j).sub (hQw n j)).aestronglyMeasurable
  obtain ⟨hCube,hCross⟩ := tendstoInMeasure_reversedCanonicalStochasticFrameTaylorErrors
    hP hab p f hpM hfM hJ (hReg.mono fun _ h => h.1) hfB hStep
  have hTaylor := tendstoInMeasure_reversedCanonicalStochasticTaylorMeshError hab p φ hTaylorM hReg hCube
  have hHess := tendstoInMeasure_reversedCanonicalStochasticHessianMesh hab p V W hHessM
    (hReg.mono fun _ h => ⟨h.1,h.2.2.1⟩) hCross
  have hHalf := reversedCanonicalStochastic_inMeasure_continuous_zero hHess
    (fun _ x => (1/2:ℝ)*x) (fun n => (hHessM n).const_mul (1/2))
    (fun _ => by fun_prop) (fun _ => by simp)
  have hQuad := tendstoInMeasure_reversedCanonicalStochasticQuadraticMesh hP hab φ hφA
  have hHorizontal := tendstoInMeasure_reversedCanonicalStochasticHorizontalMesh hP hab hJ φ hφA
  have hHeight := tendstoInMeasure_reversedCanonicalStochasticHeightMesh hP hab δ φ
  have hRiemann := tendstoInMeasure_reversedCanonicalStochasticDriftRiemann β δ spectral hab φ hφ
    (hReg.mono fun _ h => h.2.1)
  have hTotal := tendstoInMeasure_zero_add_real
    (tendstoInMeasure_zero_add_real
      (tendstoInMeasure_zero_add_real
        (tendstoInMeasure_zero_add_real
          (tendstoInMeasure_zero_add_real
            (tendstoInMeasure_zero_add_real hTaylor hHalf) hQuad) hHorizontal) hHeight) hFV) hRiemann
  apply hTotal.congr' _ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  filter_upwards [hReg,hStep] with ω hω hsω
  exact (reversedCanonicalStochastic_residual_mesh_identity β δ spectral a b p φ f J n hn ω
    (fun j hj => hω.2.2.1 _ (phaseEulerUniformGrid_mem_Icc hab hn hj.le))
    (fun j hj => hω.2.2.2 _ (phaseEulerUniformGrid_mem_Icc hab hn hj.le))
    (hsω n)).symm

end SineBetaMom

end
