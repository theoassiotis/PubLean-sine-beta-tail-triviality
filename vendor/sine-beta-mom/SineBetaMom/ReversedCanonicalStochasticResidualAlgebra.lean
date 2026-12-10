module

public import SineBetaMom.ReversedCanonicalStochasticLinearization

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The exact one-step angle expansion with the source drift, source
noise and every remaining error separated. -/
theorem reversedCanonicalStochastic_angle_step_identity
    (β δ spectral u h : ℝ) {p : ℝ × ℝ} (hp : p ≠ 0)
    {φ : ℝ} (hLift : ∃ k : ℤ, φ=canonicalPhasePrincipalAngle p+4*Real.pi*(k : ℝ))
    (v w f : ℝ × ℝ) (e : ℝ)
    (hStep : v=((p.1-(w.1+e)*p.2,Real.exp (w.2-(δ+1/2)*h)*p.2)+f)-p) :
    canonicalPhaseAngleDifferential p v+(1/2:ℝ)*canonicalPhaseAngleHessianQuadratic p v -
      h*phaseDrift β δ spectral u φ-((Real.cos φ-1)*w.1+Real.sin φ*w.2) =
      (1/2:ℝ)*(canonicalPhaseAngleHessianQuadratic p v-
        canonicalPhaseAngleHessianQuadratic p
          (w.1 • canonicalPhaseReversedNoiseOne p+w.2 • canonicalPhaseReversedNoiseTwo p)) +
      (∑ i : Fin 3, reversedCanonicalStochasticQuadraticCoefficient i φ*brownianQuadraticFeature i h w) +
      (Real.cos φ-1)*e+Real.sin φ*reversedCanonicalStochasticHeightRemainder δ h w.2+
      canonicalPhaseAngleDifferential p (f-h • canonicalPhaseReversedDrift β 0 spectral u p) := by
  obtain ⟨h1,h2,hD⟩ := canonicalPhaseAngle_coefficients_of_lift β δ spectral u hp hLift
  rw [canonicalPhaseAngleItoCorrection_eq_zero,add_zero] at hD
  have hR : (-e*p.2,reversedCanonicalStochasticHeightRemainder δ h w.2*p.2) =
      e • canonicalPhaseReversedNoiseOne p+
        reversedCanonicalStochasticHeightRemainder δ h w.2 • canonicalPhaseReversedNoiseTwo p := by
    apply Prod.ext <;> simp [canonicalPhaseReversedNoiseOne,canonicalPhaseReversedNoiseTwo]
  have hLin := congrArg (canonicalPhaseAngleDifferential p)
    (hStep.trans (reversedCanonicalStochastic_step_expansion β δ spectral u h p w f e))
  rw [hR] at hLin
  simp only [map_add,map_smul,smul_eq_mul,h1,h2,hD] at hLin
  have hQ := reversedCanonicalStochastic_quadratic_expansion hp hLift h w
  linear_combination hLin+hQ

end SineBetaMom

end
