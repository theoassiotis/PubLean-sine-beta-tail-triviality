module

public import SineBetaMom.ReversedCanonicalStochasticScalarMesh

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- Exact telescoping identity for a genuine phase lift on one finite
uniform mesh. The seven errors have independent checked limits. -/
theorem reversedCanonicalStochastic_residual_mesh_identity
    {P : PhaseModel} (β δ spectral a b : ℝ) (p : ℝ → P.Sample → ℝ × ℝ)
    (φ : ℝ → P.Sample → ℝ) (f : ℕ → ℕ → P.Sample → ℝ × ℝ)
    (J : ℝ → ℝ → P.Sample → ℝ) (n : ℕ) (hn : 0 < n) (ω : P.Sample)
    (hne : ∀ j < n, p (phaseEulerUniformGrid a b n j) ω ≠ 0)
    (hLift : ∀ j < n, ∃ k : ℤ, φ (phaseEulerUniformGrid a b n j) ω=
      canonicalPhasePrincipalAngle (p (phaseEulerUniformGrid a b n j) ω)+4*Real.pi*(k : ℝ))
    (hStep : ∀ j < n,
      let s := phaseEulerUniformGrid a b n j
      let t := phaseEulerUniformGrid a b n (j+1)
      p t ω=(( (p s ω).1-J s t ω*(p s ω).2,
        Real.exp ((noiseIncrement P s t ω).2-(δ+1/2)*((b-a)/(n:ℝ)))*(p s ω).2)+f n j ω)) :
    let τ := phaseEulerUniformGrid a b n
    let h := (b-a)/(n:ℝ)
    let v j := p (τ (j+1)) ω-p (τ j) ω
    let w j := noiseIncrement P (τ j) (τ (j+1)) ω
    reversedCanonicalStochasticPhaseResidual P β δ spectral a b φ n ω =
      reversedCanonicalStochasticTaylorMeshError (fun t => p t ω) (fun t => φ t ω) a b n +
      (1/2:ℝ)*(∑ j ∈ Finset.range n,
        (canonicalPhaseAngleHessianQuadratic (p (τ j) ω) (v j)-
          canonicalPhaseAngleHessianQuadratic (p (τ j) ω)
            (reversedCanonicalStochasticNoiseVector (p (τ j) ω) (w j)))) +
      (∑ j ∈ Finset.range n, ∑ i : Fin 3,
        reversedCanonicalStochasticQuadraticCoefficient i (φ (τ j) ω)*brownianQuadraticFeature i h (w j)) +
      (∑ j ∈ Finset.range n, (Real.cos (φ (τ j) ω)-1)*hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω) +
      (∑ j ∈ Finset.range n, Real.sin (φ (τ j) ω)*reversedCanonicalStochasticHeightRemainder δ h (w j).2) +
      reversedCanonicalStochasticFiniteVariationError β spectral a b (fun t => p t ω) (fun n j => f n j ω) n +
      (phaseEulerRiemannSum a b n (fun t => phaseDrift β δ spectral t (φ t ω))-
        ∫ t in Icc a b, phaseDrift β δ spectral t (φ t ω)) := by
  let τ := phaseEulerUniformGrid a b n
  let h := (b-a)/(n:ℝ)
  let v (j : ℕ) := p (τ (j+1)) ω-p (τ j) ω
  let w (j : ℕ) := noiseIncrement P (τ j) (τ (j+1)) ω
  have hCell (j : ℕ) (hj : j < n) :=
    reversedCanonicalStochastic_angle_step_identity β δ spectral (τ j) h (hne j hj) (hLift j hj)
      (v j) (w j) (f n j ω) (hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω)
      (by
        dsimp [v]
        rw [hStep j hj]
        simp only [hyperbolicWeightedStepError,w]
        congr 3 <;> ring)
  have hSum := Finset.sum_congr rfl (fun j hj => hCell j (Finset.mem_range.mp hj))
  have hTel := reversedCanonicalStochasticTaylorMeshError_eq_endpoints
    (fun t => p t ω) (fun t => φ t ω) a b hn
  dsimp only
  unfold reversedCanonicalStochasticPhaseResidual reversedCanonicalStochasticFiniteVariationError
    phaseEulerRiemannSum
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    phaseEulerUniformGrid_step] at hSum hTel ⊢
  dsimp [τ,h,v,w,reversedCanonicalStochasticNoiseVector] at hSum ⊢
  linear_combination -hTel+hSum

end SineBetaMom

end
