module

public import SineBetaMom.ReversedCanonicalStochasticMesh
public import SineBetaMom.BrownianWeightedIntegralUniform

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

/-- The actual second-order angle residual on the raw uniform time grid. -/
noncomputable def reversedCanonicalStochasticTaylorMeshError
    (p : ℝ → ℝ × ℝ) (φ : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  let τ := phaseEulerUniformGrid a b n
  ∑ j ∈ Finset.range n,
    (φ (τ (j+1))-φ (τ j)-canonicalPhaseAngleDifferential (p (τ j)) (p (τ (j+1))-p (τ j)) -
      (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic (p (τ j)) (p (τ (j+1))-p (τ j)))

theorem reversedCanonicalStochasticTaylorMeshError_eq_endpoints
    (p : ℝ → ℝ × ℝ) (φ : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    reversedCanonicalStochasticTaylorMeshError p φ a b n = φ b-φ a-
      ∑ j ∈ Finset.range n,
        (canonicalPhaseAngleDifferential (p (phaseEulerUniformGrid a b n j))
          (p (phaseEulerUniformGrid a b n (j+1))-p (phaseEulerUniformGrid a b n j)) +
        (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic (p (phaseEulerUniformGrid a b n j))
          (p (phaseEulerUniformGrid a b n (j+1))-p (phaseEulerUniformGrid a b n j))) := by
  unfold reversedCanonicalStochasticTaylorMeshError
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hTel := Finset.sum_range_sub (fun j => φ (phaseEulerUniformGrid a b n j)) n
  rw [Finset.sum_sub_distrib,phaseEulerUniformGrid_last a b hn,phaseEulerUniformGrid_zero] at hTel
  linear_combination hTel

/-- On a regular compact interval, every genuine continuous phase lift has
a single cubic mesh remainder bound eventually along all uniform ranks.
This includes intervals ending at logarithmic time zero. -/
theorem eventually_reversedCanonicalStochasticTaylorMeshError_bound
    {a b : ℝ} (hab : a ≤ b) {p : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hφ : ContinuousOn φ (Icc a b))
    (hne : ∀ t ∈ Icc a b, p t ≠ 0)
    (hLift : ∀ t ∈ Icc a b, ∃ k : ℤ,
      φ t = canonicalPhasePrincipalAngle (p t)+4*Real.pi*(k : ℝ)) :
    ∃ L > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      |reversedCanonicalStochasticTaylorMeshError p φ a b n| ≤ L*
        ∑ j ∈ Finset.range n,
          ‖p (phaseEulerUniformGrid a b n (j+1))-p (phaseEulerUniformGrid a b n j)‖^3 := by
  obtain ⟨L,hL,ε,hε,hTaylor⟩ := exists_reversedCanonicalStochasticPhase_compact_remainder
    isCompact_Icc (nonempty_Icc.mpr hab) hp hφ hne hLift
  have hStep : Tendsto (fun n : ℕ => (b-a)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  refine ⟨L,hL,?_⟩
  filter_upwards [hStep.eventually_lt_const hε,eventually_gt_atTop (0:ℕ)] with n hnε hn
  unfold reversedCanonicalStochasticTaylorMeshError
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hjn := Finset.mem_range.mp hj
  have hs := phaseEulerUniformGrid_mem_Icc hab hn hjn.le
  have ht := phaseEulerUniformGrid_mem_Icc hab hn (Nat.succ_le_of_lt hjn)
  have hDist : dist (phaseEulerUniformGrid a b n j) (phaseEulerUniformGrid a b n (j+1)) < ε := by
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j))),phaseEulerUniformGrid_step]
    exact hnε
  exact hTaylor _ hs _ ht hDist

end SineBetaMom

end
