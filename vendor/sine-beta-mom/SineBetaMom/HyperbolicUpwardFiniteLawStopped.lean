module

public import SineBetaMom.HyperbolicUpwardFiniteLaw
public import SineBetaMom.HyperbolicEndpointSourceFiniteGeometry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- The finite upward geometry laws identify a continuous stopped
geometry. Its simultaneous coordinate realization also supplies
measurability in the completed probability space. -/
theorem hasLaw_hyperbolicUpwardGeometry_stopped
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (δ : ℝ) {T : ℝ≥0} {W B X : ℝ≥0 → Ω → ℝ}
    (hNoise : HyperbolicPlanarFiniteLaw ν μB μW T W B)
    (hX0 : ∀ᵐ ω ∂ν, X 0 ω = 0)
    (hLeft : ∀ t ≤ T, TendstoInMeasure ν (hyperbolicUpwardUniformSum δ W B t) atTop
      (fun ω => X t ω-X 0 ω))
    {G : Ω → HyperbolicEndpointGeometryPath}
    (hG : ∀ᵐ ω ∂ν, ∀ u : ℝ≥0, G ω u =
      (X (min u T) ω,hyperbolicUpwardHeight δ (min u T) (B (min u T) ω))) :
    HasLaw G ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) ν := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let H := hyperbolicEndpointClockStoppedGeometry (-δ-1) T
  have hFin {m : ℕ} (s : Fin m → ℝ≥0) (hs : ∀ i, s i ≤ T) :=
    hasLaw_hyperbolicUpwardGeometry_finite hB hW δ hNoise hX0 hLeft s hs
  have hGM : AEMeasurable G ν := by
    apply NullMeasurable.aemeasurable
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    let s : Fin 1 → ℝ≥0 := fun _ => min u T
    have hL := hFin s (fun _ => min_le_right u T)
    have hEq : (fun ω => (X (min u T) ω,hyperbolicUpwardHeight δ (min u T) (B (min u T) ω))) =ᵐ[ν]
        fun ω => G ω u := hG.mono fun ω hω => (hω u).symm
    have hObs := ((measurable_pi_apply (0 : Fin 1)).comp_aemeasurable hL.aemeasurable).congr hEq
    exact hObs.nullMeasurable.measurable'
  have hH : Measurable H := measurable_hyperbolicEndpointClockStoppedGeometry (-δ-1) T
  have hStopG : ∀ᵐ ω ∂ν, ∀ u : ℝ≥0, G ω (min u T) = G ω u := by
    filter_upwards [hG] with ω hω u
    rw [hω u,hω (min u T),min_assoc,min_self]
    simp only [NNReal.coe_min,min_assoc,min_self]
  have hStopH : ∀ᵐ p ∂μB.prod μW, ∀ u : ℝ≥0, H p (min u T) = H p u :=
    Eventually.of_forall fun p u => hyperbolicEndpointStoppedGeometry_stop (-δ-1) T
      (p.1,hyperbolicHorizontalClockPath (-δ-1) p.1 p.2) u
  refine ⟨hGM,map_hyperbolicEndpointGeometry_eq_of_finite hGM hH.aemeasurable hStopG hStopH ?_⟩
  intro m s hs
  have hGObs : (fun ω i => G ω (s i)) =ᵐ[ν]
      fun ω i => (X (s i) ω,hyperbolicUpwardHeight δ (s i) (B (s i) ω)) := by
    filter_upwards [hG] with ω hω
    funext i
    simpa only [min_eq_left (hs i),min_eq_left (NNReal.coe_le_coe.mpr (hs i))] using hω (s i)
  have hHObs (p : OneSidedRealPath × OneSidedRealPath) (i : Fin m) :
      H p (s i) = (hyperbolicHorizontalClockPath (-δ-1) p.1 p.2 (s i),
        hyperbolicUpwardHeight δ (s i) (p.1 (s i))) := by
    change (hyperbolicHorizontalClockPath (-δ-1) p.1 p.2 (min (s i) T),
      hyperbolicHeight (-δ-1+1/2) (extendOneSidedPath p.1) ((min (s i) T : ℝ≥0):ℝ)) = _
    rw [min_eq_left (hs i),← hyperbolicUpwardHeight_eq_height]
  rw [Measure.map_congr hGObs]
  change _ = (μB.prod μW).map (fun p i => H p (s i))
  simpa only [hHObs] using (hFin s hs).map_eq

/-- Almost sure continuity of the stopped coordinates gives a measurable
path observation with the upward variance-clock law. -/
theorem exists_hyperbolicUpwardGeometry_stopped_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (δ : ℝ) {T : ℝ≥0} {W B X : ℝ≥0 → Ω → ℝ}
    (hNoise : HyperbolicPlanarFiniteLaw ν μB μW T W B)
    (hX0 : ∀ᵐ ω ∂ν, X 0 ω = 0)
    (hLeft : ∀ t ≤ T, TendstoInMeasure ν (hyperbolicUpwardUniformSum δ W B t) atTop
      (fun ω => X t ω-X 0 ω))
    (hCont : ∀ᵐ ω ∂ν, Continuous (fun u : ℝ≥0 =>
      (X (min u T) ω,hyperbolicUpwardHeight δ (min u T) (B (min u T) ω)))) :
    ∃ G : Ω → HyperbolicEndpointGeometryPath, Measurable G ∧
      HasLaw G ((μB.prod μW).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T)) ν ∧
      ∀ᵐ ω ∂ν, ∀ u : ℝ≥0, G ω u =
        (X (min u T) ω,hyperbolicUpwardHeight δ (min u T) (B (min u T) ω)) := by
  classical
  let v (ω : Ω) (u : ℝ≥0) :=
    (X (min u T) ω,hyperbolicUpwardHeight δ (min u T) (B (min u T) ω))
  let G (ω : Ω) : HyperbolicEndpointGeometryPath :=
    if h : Continuous (v ω) then ⟨v ω,h⟩ else 0
  have hG : ∀ᵐ ω ∂ν, ∀ u : ℝ≥0, G ω u = v ω u := by
    filter_upwards [hCont] with ω hω u
    have hω' : Continuous (v ω) := hω
    simp only [G,dite_eq_left hω',ContinuousMap.coe_mk]
  have hLaw := hasLaw_hyperbolicUpwardGeometry_stopped hB hW δ hNoise hX0 hLeft hG
  let E := hLaw.aemeasurable.mk G
  have hEq : G =ᵐ[ν] E := hLaw.aemeasurable.ae_eq_mk
  refine ⟨E,hLaw.aemeasurable.measurable_mk,hLaw.congr hEq.symm,?_⟩
  filter_upwards [hG,hEq] with ω hω hEqω u
  simpa only [← hEqω] using hω u

end SineBetaMom

end
