module

public import SineBetaMom.ReversedCanonicalStochasticAngle
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

/-- A single mesh-size cutoff works for the actual continuous phase lift
on a compact set, including all crossings of the coordinate axes. -/
theorem reversedCanonicalStochasticPhase_compact_remainder
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {p : X → ℝ × ℝ} {φ : X → ℝ} (hp : ContinuousOn p K) (hφ : ContinuousOn φ K)
    (hLift : ∀ t ∈ K, ∃ k : ℤ, φ t = canonicalPhasePrincipalAngle (p t)+4*Real.pi*(k : ℝ))
    {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hBound : ∀ t ∈ K, ‖p t‖ ≤ M) (hRad : ∀ t ∈ K, r ≤ canonicalPhaseRadiusSq (p t)) :
    ∃ ε > (0 : ℝ), ∀ s ∈ K, ∀ t ∈ K, dist s t < ε →
      |φ t-φ s-canonicalPhaseAngleDifferential (p s) (p t-p s) -
        (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic (p s) (p t-p s)| ≤
          (20*(2*M/r)^3)*‖p t-p s‖^3 := by
  obtain ⟨ε₁,hε₁,h₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hp) (r/(4*M)) (by positivity)
  obtain ⟨ε₂,hε₂,h₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hφ) (2*Real.pi) (by positivity)
  refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro s hs t ht hst
  have hNear : ‖p t-p s‖ ≤ r/(4*M) := by
    simpa only [dist_eq_norm] using (h₁ t ht s hs (by rw [dist_comm]; exact hst.trans_le (min_le_left _ _))).le
  have hShort : |φ t-φ s| < 2*Real.pi := by
    simpa only [Real.dist_eq] using h₂ t ht s hs (by rw [dist_comm]; exact hst.trans_le (min_le_right _ _))
  have hT : ∃ k : ℤ, φ t = canonicalPhasePrincipalAngle (p s+(p t-p s))+4*Real.pi*(k : ℝ) := by
    simpa only [add_sub_cancel] using hLift t ht
  exact reversedCanonicalStochasticPhase_remainder_bound hM hr (hBound s hs) (hRad s hs)
    (p t-p s) hNear (hLift s hs) hT hShort

/-- Every continuous nonvanishing frame and continuous phase lift has a
uniform cubic local expansion on a compact interval or parameter set.
The radius lower bound follows from nonvanishing, rather than a selected chart. -/
theorem exists_reversedCanonicalStochasticPhase_compact_remainder
    {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K) (hNe : K.Nonempty)
    {p : X → ℝ × ℝ} {φ : X → ℝ} (hp : ContinuousOn p K) (hφ : ContinuousOn φ K)
    (hne : ∀ t ∈ K, p t ≠ 0)
    (hLift : ∀ t ∈ K, ∃ k : ℤ, φ t = canonicalPhasePrincipalAngle (p t)+4*Real.pi*(k : ℝ)) :
    ∃ L > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s ∈ K, ∀ t ∈ K, dist s t < ε →
      |φ t-φ s-canonicalPhaseAngleDifferential (p s) (p t-p s) -
        (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic (p s) (p t-p s)| ≤ L*‖p t-p s‖^3 := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hp
  have hRC : ContinuousOn (fun t => canonicalPhaseRadiusSq (p t)) K :=
    ((hp.fst.pow 2).add (hp.snd.pow 2))
  obtain ⟨s,hs,hMin⟩ := hK.exists_isMinOn hNe hRC
  let r := canonicalPhaseRadiusSq (p s)
  have hr : 0 < r := canonicalPhaseRadiusSq_pos (hne s hs)
  let M' := max 1 M
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB (t : X) (ht : t ∈ K) : ‖p t‖ ≤ M' := (hM t ht).trans (le_max_right _ _)
  have hR (t : X) (ht : t ∈ K) : r ≤ canonicalPhaseRadiusSq (p t) := hMin ht
  obtain ⟨ε,hε,hTaylor⟩ := reversedCanonicalStochasticPhase_compact_remainder hK hp hφ hLift hM' hr hB hR
  exact ⟨20*(2*M'/r)^3,by positivity,ε,hε,hTaylor⟩

end SineBetaMom

end
