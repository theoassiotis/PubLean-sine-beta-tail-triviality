module

public import SineBetaMom.ReversedCanonicalCountReferenceSpectrum
public import SineBetaMom.ReversedCanonicalRawPastSpectrum
public import SineBetaMom.HyperbolicEndpointSourceGeometry
public import SineBetaMom.JacobiGreenBrownianReference

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped NNReal ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- A full positive-age geometry in horizontal-position and height order,
with its real terminal boundary retained as a separate coordinate. -/
def reversedCanonicalCountObservedDiracPath (β : ℝ) (w : ℝ × HyperbolicEndpointGeometryPath) : DiracPath where
  x t := (w.2 (reversedHyperbolicPhysicalTime β t).toNNReal).1
  y t := (w.2 (reversedHyperbolicPhysicalTime β t).toNNReal).2
  endpoint := w.1

private theorem measurable_reversedCanonicalCountObservedGeometry (β : ℝ) :
    Measurable (fun w : (ℝ × HyperbolicEndpointGeometryPath) × ℝ =>
      w.1.2 (reversedHyperbolicPhysicalTime β w.2).toNNReal) := by
  have ht : Measurable (fun t => (reversedHyperbolicPhysicalTime β t).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (Real.measurable_log.const_mul _)
  have hE : Continuous (fun w : HyperbolicEndpointGeometryPath × ℝ≥0 => w.1 w.2) := continuous_eval
  exact hE.measurable.comp ((measurable_snd.comp measurable_fst).prodMk (ht.comp measurable_snd))

theorem measurable_reversedCanonicalCountObservedDiracPath_x (β : ℝ)
    (w : ℝ × HyperbolicEndpointGeometryPath) : Measurable (reversedCanonicalCountObservedDiracPath β w).x :=
  (measurable_reversedCanonicalCountObservedGeometry β).fst.comp (measurable_const.prodMk measurable_id)

theorem measurable_reversedCanonicalCountObservedDiracPath_y (β : ℝ)
    (w : ℝ × HyperbolicEndpointGeometryPath) : Measurable (reversedCanonicalCountObservedDiracPath β w).y :=
  (measurable_reversedCanonicalCountObservedGeometry β).snd.comp (measurable_const.prodMk measurable_id)

/-- The complete joint rational count observation of an upward geometry and
its real terminal boundary. -/
def reversedCanonicalCountGeometryCounts (β : ℝ) (w : ℝ × HyperbolicEndpointGeometryPath)
    (ab : ℚ × ℚ) : ℝ≥0∞ :=
  (reciprocalSpectralPoints (diracReciprocalSpectrumValueOrZero (reversedCanonicalCountObservedDiracPath β w)
    (measurable_reversedCanonicalCountObservedDiracPath_x β w)
    (measurable_reversedCanonicalCountObservedDiracPath_y β w)) ∩
      Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal

theorem measurable_reversedCanonicalCountGeometryCounts (β : ℝ) :
    Measurable (reversedCanonicalCountGeometryCounts β) := by
  have hX := (measurable_reversedCanonicalCountObservedGeometry β).fst
  have hY := (measurable_reversedCanonicalCountObservedGeometry β).snd
  exact Measurable.of_eval fun _ => measurable_reciprocalSpectralPoints_encard
    (measurable_diracReciprocalSpectrumValueOrZero_family
      (P := reversedCanonicalCountObservedDiracPath β) hX hY measurable_fst
        (measurable_reversedCanonicalCountObservedDiracPath_x β)
        (measurable_reversedCanonicalCountObservedDiracPath_y β)) measurableSet_Ioo

/-- The full upward geometry driven by a continuous horizontal weighted
process in nonnegative physical time. -/
def reversedCanonicalCountUpwardGeometry (δ : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) : HyperbolicEndpointGeometryPath :=
  ⟨fun u => (X p u, hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1) u),
    (X p).continuous.prodMk
      ((continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) _).comp continuous_subtype_val)⟩

theorem measurable_reversedCanonicalCountUpwardGeometry (δ : ℝ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X) :
    Measurable (reversedCanonicalCountUpwardGeometry δ X) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have hu : Measurable (fun p : OneSidedRealPath × OneSidedRealPath => p.1 u) :=
    (ContinuousMap.measurable_eval u).comp measurable_fst
  have hM := ((ContinuousMap.measurable_eval u).comp hX).prodMk
    (Real.continuous_exp.measurable.comp (hu.sub_const (-(δ+1/2)*(u : ℝ))))
  simpa only [reversedCanonicalCountUpwardGeometry, ContinuousMap.coe_mk, hyperbolicHeight,
    extendOneSidedPath, Real.toNNReal_coe, Function.comp_apply] using hM

theorem map_reversedCanonicalCountUpwardGeometry_eq_clock
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (δ : ℝ) {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂μB.prod μW, X p 0 = 0)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) :
    (μB.prod μW).map (reversedCanonicalCountUpwardGeometry δ X) =
      (μB.prod μW).map (reversedCanonicalCountUpwardGeometry δ
        (fun p => hyperbolicHorizontalClockPath (-δ-1) p.1 p.2)) := by
  have hδ : -δ-1+1/2 = -(δ+1/2) := by ring
  have h := map_hyperbolicHorizontalPath_eq_clock hB hW (-δ-1) hX h0 (by simpa only [hδ] using hLeft)
  let G := reversedCanonicalCountUpwardGeometry δ (X := Prod.snd)
  have hG := measurable_reversedCanonicalCountUpwardGeometry δ (X := Prod.snd) measurable_snd
  have hC := measurable_hyperbolicHorizontalClockPath (-δ-1)
  have h' := congrArg (Measure.map G) h
  rw [Measure.map_map hG (measurable_fst.prodMk hX), Measure.map_map hG (measurable_fst.prodMk hC)] at h'
  exact h'

private theorem reversedCanonicalCountObservedDiracPath_upward_eq {β δ : ℝ} (hβ : 0 < β)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) (q : ℝ) :
    let P := reversedCanonicalUpwardDiracPath β δ X (fun _ => q) p
    let Q := reversedCanonicalCountObservedDiracPath β (q, reversedCanonicalCountUpwardGeometry δ X p)
    EqOn Q.x P.x (Ioo (0 : ℝ) 1) ∧ EqOn Q.y P.y (Ioo (0 : ℝ) 1) ∧ Q.endpoint = P.endpoint := by
  refine ⟨fun _ _ => rfl, ?_, rfl⟩
  intro t ht
  have hT := reversedHyperbolicPhysicalTime_nonneg hβ (Ioo_subset_Ioc_self ht)
  change hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1)
      ((reversedHyperbolicPhysicalTime β t).toNNReal : ℝ) =
    hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1) (reversedHyperbolicPhysicalTime β t)
  rw [Real.coe_toNNReal _ hT]

/-- For the source upward weighted geometry, the measurable joint count
observable is literally the level-set count of the canonical phase. -/
theorem reversedCanonicalCountGeometryCounts_eq_terminal {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (p : OneSidedRealPath × OneSidedRealPath) (q : ℝ) (hX₀ : X p 0 = 0) (hB₀ : p.1 0 = 0)
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X (fun _ => 0) p)
      (hyperbolicDecayRate β δ) (1/8)) :
    let pts : Set ℝ := {z | ∃ j : ℤ,
      reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) p (z,0) = cjTerminalPhase q + 2*Real.pi*(j : ℝ)}
    (∀ R : ℝ, (pts ∩ Icc (-R) R).Finite) ∧
      ∀ ab : ℚ × ℚ, reversedCanonicalCountGeometryCounts β (q, reversedCanonicalCountUpwardGeometry δ X p) ab =
        (pts ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal := by
  intro pts
  obtain ⟨hK,hxM,hyM,hSet,hFin⟩ :=
    reversedCanonicalUpwardLogPhase_terminalLevelSet_eq_spectrum hβ hδ hX p q hX₀ hB₀ hp
  obtain ⟨H₁,H₂,H₃⟩ := reversedCanonicalCountObservedDiracPath_upward_eq hβ X p q
  refine ⟨hFin, fun ab => ?_⟩
  unfold reversedCanonicalCountGeometryCounts
  rw [diracReciprocalSpectrumValueOrZero_eq_of_eqOn_Ioo _ _ hxM hyM H₁ H₂ H₃]
  simp only [diracReciprocalSpectrumValueOrZero, dite_eq_left hK]
  rw [← hSet]

/-- The deterministic reflection-rotation conjugacy transports the
complete rational count observable from the original Brownian operator. -/
theorem map_reversedCanonicalCountGeometryCounts_eq_downward
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (R : (OneSidedRealPath × OneSidedRealPath) → ℝ × HyperbolicEndpointGeometryPath)
    (hR : ∀ p, let P := diracReflectRotate (hyperbolicBrownianDiracPath β δ p)
      let Q := reversedCanonicalCountObservedDiracPath β (R p)
      EqOn Q.x P.x (Ioo (0 : ℝ) 1) ∧ EqOn Q.y P.y (Ioo (0 : ℝ) 1) ∧ Q.endpoint = P.endpoint) :
    (μB.prod μW).map (reversedCanonicalCountGeometryCounts β ∘ R) =
      (μB.prod μW).map (hyperbolicBrownianRationalCounts β δ) := by
  apply Measure.map_congr
  filter_upwards [ae_hyperbolicBrownianPath_simpleSpectrum hB hW hβ hδ] with p hp
  obtain ⟨hI, _⟩ := hp
  let P := hyperbolicBrownianDiracPath β δ p
  have hx : Measurable P.x := measurable_hyperbolicBrownianDiracPath_x β δ p
  have hy : Measurable P.y := measurable_hyperbolicBrownianDiracPath_y β δ p
  have hPos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < P.y t := fun t _ => Real.exp_pos _
  obtain ⟨h₁,h₂,h₃⟩ := hR p
  funext ab
  simp only [Function.comp_apply, reversedCanonicalCountGeometryCounts, hyperbolicBrownianRationalCounts]
  rw [diracReciprocalSpectrumValueOrZero_eq_of_eqOn_Ioo _ _
    (measurable_diracReflectRotate_x P hx hy) (measurable_diracReflectRotate_y P hx hy) h₁ h₂ h₃]
  have hRI := integrable_diracResolventKernel_reflectRotate hPos hI
  have hIP : Integrable (fun w => ‖diracResolventKernel (hyperbolicBrownianDiracPath β δ p) w‖^2)
      (diracTimeVolume.prod diracTimeVolume) := hI
  simp only [diracReciprocalSpectrumValueOrZero, dite_eq_left hRI, dite_eq_left hIP,
    diracResolventSpectrum_reflectRotate_intValue hx hy hPos hI]
  rfl

end SineBetaMom

end
