module

public import SineBetaMom.ReversedCanonicalStochasticHessian
public import SineBetaMom.BrownianQuadraticMeshProbability

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- Actual phase Taylor sums vanish in probability once the frame cubic
increment cost does. The radius lower bound and the mesh cutoff may both
be sample-dependent. -/
theorem tendstoInMeasure_reversedCanonicalStochasticTaylorMeshError
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (p : ℝ → Ω → ℝ × ℝ) (φ : ℝ → Ω → ℝ)
    (hM : ∀ n, AEStronglyMeasurable (fun ω =>
      reversedCanonicalStochasticTaylorMeshError (fun t => p t ω) (fun t => φ t ω) a b n) μ)
    (hReg : ∀ᵐ ω ∂μ, ContinuousOn (fun t => p t ω) (Icc a b) ∧
      ContinuousOn (fun t => φ t ω) (Icc a b) ∧
      (∀ t ∈ Icc a b, p t ω ≠ 0) ∧
      (∀ t ∈ Icc a b, ∃ k : ℤ, φ t ω=canonicalPhasePrincipalAngle (p t ω)+4*Real.pi*(k : ℝ)))
    (hCube : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n,
      ‖p (phaseEulerUniformGrid a b n (j+1)) ω-p (phaseEulerUniformGrid a b n j) ω‖^3)
      atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω =>
      reversedCanonicalStochasticTaylorMeshError (fun t => p t ω) (fun t => φ t ω) a b n)
      atTop (fun _ => 0) := by
  apply reversedCanonicalStochastic_inMeasure_of_ae_eventual_bound hM hCube
  filter_upwards [hReg] with ω hω
  obtain ⟨L,hL,hB⟩ := eventually_reversedCanonicalStochasticTaylorMeshError_bound hab
    hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
  refine ⟨L, hB.mono fun n hn => ?_⟩
  have hNon : 0 ≤ ∑ j ∈ Finset.range n,
      ‖p (phaseEulerUniformGrid a b n (j+1)) ω-p (phaseEulerUniformGrid a b n j) ω‖^3 :=
    Finset.sum_nonneg fun j _ => pow_nonneg (norm_nonneg _) 3
  simpa only [abs_of_nonneg hNon] using hn

/-- Replacing the actual frame increments by their Brownian linear part
in the Hessian is valid under the explicit cross-error bound. -/
theorem tendstoInMeasure_reversedCanonicalStochasticHessianMesh
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (p : ℝ → Ω → ℝ × ℝ)
    (v w : ℕ → ℕ → Ω → ℝ × ℝ)
    (hM : ∀ n, AEStronglyMeasurable (fun ω => ∑ j ∈ Finset.range n,
      (canonicalPhaseAngleHessianQuadratic (p (phaseEulerUniformGrid a b n j) ω) (v n j ω)-
        canonicalPhaseAngleHessianQuadratic (p (phaseEulerUniformGrid a b n j) ω) (w n j ω))) μ)
    (hReg : ∀ᵐ ω ∂μ, ContinuousOn (fun t => p t ω) (Icc a b) ∧
      ∀ t ∈ Icc a b, p t ω ≠ 0)
    (hCross : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n,
      (‖v n j ω‖+‖w n j ω‖)*‖v n j ω-w n j ω‖) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n,
      (canonicalPhaseAngleHessianQuadratic (p (phaseEulerUniformGrid a b n j) ω) (v n j ω)-
        canonicalPhaseAngleHessianQuadratic (p (phaseEulerUniformGrid a b n j) ω) (w n j ω)))
      atTop (fun _ => 0) := by
  apply reversedCanonicalStochastic_inMeasure_of_ae_eventual_bound hM hCross
  filter_upwards [hReg] with ω hω
  obtain ⟨C,hC,hBound⟩ := exists_reversedCanonicalStochasticHessian_compact_bound hω.1 hω.2
  refine ⟨2*C,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)),Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hP := hBound _ (phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hj).le)
  refine (reversedCanonicalStochasticHessian_difference_bound _ _ _).trans ?_
  calc
    _ ≤ 2*C*(‖v n j ω‖+‖w n j ω‖)*‖v n j ω-w n j ω‖ := by gcongr
    _ = _ := by ring

/-- The exponential-height error in the phase is bounded by its scalar
absolute sum, uniformly in the frame radius. -/
theorem reversedCanonicalStochasticHeightPhase_bound
    (p : ℕ → ℝ × ℝ) (φ R : ℕ → ℝ) (n : ℕ)
    (hne : ∀ j < n, p j ≠ 0)
    (hLift : ∀ j < n, ∃ k : ℤ, φ j=canonicalPhasePrincipalAngle (p j)+4*Real.pi*(k : ℝ)) :
    |∑ j ∈ Finset.range n, canonicalPhaseAngleDifferential (p j) (0,R j*(p j).2)| ≤
      ∑ j ∈ Finset.range n, |R j| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  obtain ⟨k,hk⟩ := hLift j hjn
  have hS : Real.sin (φ j) = -2*(p j).1*(p j).2/canonicalPhaseRadiusSq (p j) := by
    rw [hk,show 4*Real.pi*(k : ℝ)=((2*k : ℤ) : ℝ)*(2*Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi,sin_canonicalPhasePrincipalAngle (hne j hjn)]
  have hEq : canonicalPhaseAngleDifferential (p j) (0,R j*(p j).2)=Real.sin (φ j)*R j := by
    rw [hS]
    simp [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient]
    ring
  rw [hEq,abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _)

end SineBetaMom

end
