module

public import SineBetaMom.HyperbolicUpwardFiniteLawStopped

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

theorem hyperbolicUpwardUniformSum_coe_eq_sum_range {Ω : Type*} (δ : ℝ)
    (W B : ℝ → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    let s := phaseEulerUniformGrid 0 (t:ℝ) n
    hyperbolicUpwardUniformSum δ (fun u => W u) (fun u => B u) t n ω =
      ∑ j ∈ Finset.range n, Real.exp (B (s j) ω+(δ+1/2)*s j) *
        (W (s (j+1)) ω-W (s j) ω) := by
  have hGrid (j : ℕ) : 0 ≤ phaseEulerUniformGrid 0 (t:ℝ) n j := by
    simpa only [phaseEulerUniformGrid_zero] using
      monotone_phaseEulerUniformGrid t.coe_nonneg n (Nat.zero_le j)
  simp only [hyperbolicUpwardUniformSum_eq_sum_range,hyperbolicUpwardHeight,Real.coe_toNNReal _ (hGrid _)]

/-- Real-time interface for stopping and transferring the reflected source
geometry. The input left sums are written directly on the phase uniform grid. -/
theorem hasLaw_hyperbolicUpwardGeometry_stopped_realTime
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (δ : ℝ) {T : ℝ} (hT : 0 ≤ T) {W B X : ℝ → Ω → ℝ}
    (hNoise : ∀ m (s : Fin m → ℝ), (∀ i, s i ∈ Icc 0 T) →
      HasLaw (fun ω i => (W (s i) ω,B (s i) ω))
        ((μB.prod μW).map (fun p i => (p.2 (s i).toNNReal,p.1 (s i).toNNReal))) ν)
    (hX0 : ∀ᵐ ω ∂ν, X 0 ω = 0)
    (hLeft : ∀ t ∈ Icc 0 T, TendstoInMeasure ν (fun n ω =>
      let s := phaseEulerUniformGrid 0 t n
      ∑ j ∈ Finset.range n, Real.exp (B (s j) ω+(δ+1/2)*s j) *
        (W (s (j+1)) ω-W (s j) ω)) atTop (fun ω => X t ω-X 0 ω))
    {G : Ω → HyperbolicEndpointGeometryPath}
    (hG : ∀ᵐ ω ∂ν, ∀ u : ℝ≥0, G ω u =
      (X (min (u:ℝ) T) ω,Real.exp (B (min (u:ℝ) T) ω+(δ+1/2)*min (u:ℝ) T))) :
    HasLaw G ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T.toNNReal)) ν := by
  have hN : HyperbolicPlanarFiniteLaw ν μB μW T.toNNReal (fun u => W u) (fun u => B u) := by
    intro m s hs
    have h := hNoise m (fun i => (s i:ℝ)) fun i =>
      ⟨(s i).coe_nonneg,(NNReal.coe_le_coe.mpr (hs i)).trans_eq (Real.coe_toNNReal T hT)⟩
    simpa only [Real.toNNReal_coe] using h
  refine hasLaw_hyperbolicUpwardGeometry_stopped hB hW δ (X := fun u => X (u:ℝ)) hN
    (by simpa only [NNReal.coe_zero] using hX0) ?_ ?_
  · intro t ht
    change TendstoInMeasure ν (fun n ω => hyperbolicUpwardUniformSum δ (fun u => W u)
      (fun u => B u) t n ω) atTop _
    simp_rw [hyperbolicUpwardUniformSum_coe_eq_sum_range,NNReal.coe_zero]
    exact hLeft t ⟨t.coe_nonneg,(NNReal.coe_le_coe.mpr ht).trans_eq (Real.coe_toNNReal T hT)⟩
  · simpa only [NNReal.coe_min,Real.coe_toNNReal T hT,hyperbolicUpwardHeight] using hG

end SineBetaMom

end
