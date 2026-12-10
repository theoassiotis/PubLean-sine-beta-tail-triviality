module

public import SineBetaMom.ReversedCanonicalStochasticFrameMesh

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- Scalar finite-variation error in the exact canonical angle expansion. -/
noncomputable def reversedCanonicalStochasticFiniteVariationError
    (β spectral a b : ℝ) (p : ℝ → ℝ × ℝ) (f : ℕ → ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  let τ := phaseEulerUniformGrid a b n
  ∑ j ∈ Finset.range n, canonicalPhaseAngleDifferential (p (τ j))
    (f n j-((b-a)/(n:ℝ)) • canonicalPhaseReversedDrift β 0 spectral (τ j) (p (τ j)))

/-- The phase residual with the raw left Brownian sums. -/
noncomputable def reversedCanonicalStochasticPhaseResidual
    (P : PhaseModel) (β δ spectral a b : ℝ) (φ : ℝ → P.Sample → ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  φ b ω-φ a ω-(∫ t in Icc a b, phaseDrift β δ spectral t (φ t ω))-
    ∑ j ∈ Finset.range n,
      ((Real.cos (φ (phaseEulerUniformGrid a b n j) ω)-1)*
        (noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω).1+
       Real.sin (φ (phaseEulerUniformGrid a b n j) ω)*
        (noiseIncrement P (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) ω).2)

theorem measurable_reversedCanonicalStochastic_differential :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => canonicalPhaseAngleDifferential q.1 q.2) := by
  simp only [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  unfold canonicalPhaseRadiusSq
  change Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    2*q.1.2/(q.1.1^2+q.1.2^2)*q.2.1+(-2*q.1.1)/(q.1.1^2+q.1.2^2)*q.2.2)
  fun_prop

theorem measurable_reversedCanonicalStochastic_hessianQuadratic :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => canonicalPhaseAngleHessianQuadratic q.1 q.2) := by
  unfold canonicalPhaseAngleHessianQuadratic canonicalPhaseAngleHessian canonicalPhaseRadiusSq
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  change Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
    ((-4*q.1.1*q.1.2/(q.1.1^2+q.1.2^2)^2)*q.2.1+
      (2*(q.1.1^2-q.1.2^2)/(q.1.1^2+q.1.2^2)^2)*q.2.2)*q.2.1+
    ((2*(q.1.1^2-q.1.2^2)/(q.1.1^2+q.1.2^2)^2)*q.2.1+
      (4*q.1.1*q.1.2/(q.1.1^2+q.1.2^2)^2)*q.2.2)*q.2.2)
  fun_prop

end SineBetaMom

end
