module

public import SineBetaMom.ReversedCanonicalStochasticExponential
public import SineBetaMom.BrownianCubicMesh

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The three bounded centered-quadratic coefficients in the actual angle
expansion, including the exponential height correction. -/
noncomputable def reversedCanonicalStochasticQuadraticCoefficient (i : Fin 3) (φ : ℝ) : ℝ :=
  ![Real.sin φ*(1-Real.cos φ)/2,
    Real.cos φ*(Real.cos φ-1),Real.sin φ*Real.cos φ/2] i

theorem measurable_reversedCanonicalStochasticQuadraticCoefficient (i : Fin 3) :
    Measurable (reversedCanonicalStochasticQuadraticCoefficient i) := by
  fin_cases i <;> unfold reversedCanonicalStochasticQuadraticCoefficient <;> fun_prop

/-- The coefficients are bounded globally in phase, so no radius or
coordinate-chart localization is needed for the quadratic mesh isometry. -/
theorem abs_reversedCanonicalStochasticQuadraticCoefficient_le (i : Fin 3) (φ : ℝ) :
    |reversedCanonicalStochasticQuadraticCoefficient i φ| ≤ 2 := by
  have hS := Real.abs_sin_le_one φ
  have hC := Real.abs_cos_le_one φ
  have hC' : |Real.cos φ-1| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hC).1,(abs_le.mp hC).2]
  have hC'' : |1-Real.cos φ| ≤ 2 := by simpa only [abs_sub_comm] using hC'
  fin_cases i
  · change |Real.sin φ*(1-Real.cos φ)/2| ≤ 2
    rw [abs_div,abs_mul]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := mul_le_mul hS hC'' (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith
  · change |Real.cos φ*(Real.cos φ-1)| ≤ 2
    rw [abs_mul]
    exact (mul_le_mul hC hC' (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (by ring)
  · change |Real.sin φ*Real.cos φ/2| ≤ 2
    rw [abs_div,abs_mul]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := mul_le_mul hS hC (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith

/-- The entire angle Hessian and geometric-height correction are exactly
a linear combination of the three centered planar Brownian quadratic features.
The expected Hessian contribution cancels, as required by harmonicity. -/
theorem reversedCanonicalStochastic_quadratic_expansion {p : ℝ × ℝ} (hp : p ≠ 0)
    {φ : ℝ} (hLift : ∃ k : ℤ, φ = canonicalPhasePrincipalAngle p+4*Real.pi*(k : ℝ))
    (h : ℝ) (w : ℝ × ℝ) :
    (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic p
      (w.1 • canonicalPhaseReversedNoiseOne p+w.2 • canonicalPhaseReversedNoiseTwo p) +
      canonicalPhaseAngleDifferential p (0,(1/2:ℝ)*p.2*(w.2^2-h)) =
      ∑ i : Fin 3, reversedCanonicalStochasticQuadraticCoefficient i φ *
        brownianQuadraticFeature i h w := by
  obtain ⟨k,rfl⟩ := hLift
  have hShift : 4*Real.pi*(k : ℝ) = ((2*k : ℤ) : ℝ)*(2*Real.pi) := by push_cast; ring
  simp only [reversedCanonicalStochasticQuadraticCoefficient,hShift,
    Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  rw [sin_canonicalPhasePrincipalAngle hp,cos_canonicalPhasePrincipalAngle hp]
  simp [canonicalPhaseAngleHessianQuadratic,canonicalPhaseAngleHessian,
    canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient,
    canonicalPhaseReversedNoiseOne,canonicalPhaseReversedNoiseTwo,brownianQuadraticFeature,
    Fin.sum_univ_three]
  have hR := (canonicalPhaseRadiusSq_pos hp).ne'
  unfold canonicalPhaseRadiusSq at *
  field_simp [hR]
  ring

/-- The centered quadratic part of the canonical angle expansion vanishes
in mean square on every compact uniform grid, through logarithmic time zero.
Only the original raw-past adaptedness of the phase observations is required. -/
theorem tendsto_integral_reversedCanonicalStochasticQuadraticMesh_sq {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (φ : ℕ → ℕ → P.Sample → ℝ)
    (hφ : ∀ n j, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n j)) _ (φ n j)) :
    Tendsto (fun n : ℕ => ∫ ω, (∑ j ∈ Finset.range n, ∑ i : Fin 3,
      reversedCanonicalStochasticQuadraticCoefficient i (φ n j ω) *
        brownianQuadraticFeature i ((b-a)/(n : ℝ))
          (noiseIncrement P (phaseEulerUniformGrid a b n j)
            (phaseEulerUniformGrid a b n (j+1)) ω))^2 ∂P.law) atTop (𝓝 0) := by
  apply tendsto_integral_brownianQuadraticMesh_uniform_sq hP hab
  · intro n i j
    exact (measurable_reversedCanonicalStochasticQuadraticCoefficient i).comp (hφ n j)
  · intro n i j
    exact Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs] using abs_reversedCanonicalStochasticQuadraticCoefficient_le i (φ n j ω)

end SineBetaMom

end
