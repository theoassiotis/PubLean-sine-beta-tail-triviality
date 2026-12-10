module

public import SineBetaMom.ReversedCanonicalCountReferencePhase
public import SineBetaMom.HyperbolicEndpointSourceFullLaw
public import SineBetaMom.BrownianDiracMainResults

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- The independent real boundary and the reflected full clock geometry
of the downward Brownian operator, before changing canonical time. -/
def reversedCanonicalCountReflectedObservation (δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ × HyperbolicEndpointGeometryPath :=
  let q := (hyperbolicBrownianDiracPath 1 δ p).endpoint
  (q, hyperbolicEndpointReflectedGeometry q (hyperbolicEndpointClockGeometry δ p))

theorem measurable_reversedCanonicalCountReflectedObservation (δ : ℝ) :
    Measurable (reversedCanonicalCountReflectedObservation δ) := by
  have hq := (measurable_hyperbolicBrownianDiracPath 1 δ).2.2
  exact hq.prodMk (measurable_hyperbolicEndpointReflectedGeometry.comp
    (hq.prodMk (measurable_hyperbolicEndpointClockGeometry δ)))

/-- The remaining stochastic part of Lemma 41 in terms of the literal
upward clock geometry and the independent real Pearson boundary. -/
def ReversedCanonicalUpwardJointLaw (μ : Measure OneSidedRealPath) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ →
    (μ.prod μ).map (reversedCanonicalCountReflectedObservation δ) =
      (cjPearsonLaw (δ+1)).prod ((μ.prod μ).map (hyperbolicEndpointClockGeometry (-δ-1)))

/-- The equivalent finite-cutoff form needed by the source diffusion proof. -/
def ReversedCanonicalUpwardStoppedJointLaw (μ : Measure OneSidedRealPath) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → ∀ T : ℝ≥0,
    (μ.prod μ).map (fun p => ((hyperbolicBrownianDiracPath 1 δ p).endpoint,
      hyperbolicEndpointReflectedGeometry (hyperbolicBrownianDiracPath 1 δ p).endpoint
        (hyperbolicEndpointClockStoppedGeometry δ T p))) =
      (cjPearsonLaw (δ+1)).prod ((μ.prod μ).map (hyperbolicEndpointClockStoppedGeometry (-δ-1) T))

theorem reversedCanonicalUpwardJointLaw_of_stopped {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hUp : ReversedCanonicalUpwardStoppedJointLaw μ) : ReversedCanonicalUpwardJointLaw μ := by
  intro δ hδ
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  exact map_hyperbolicEndpointClockEndpoint_reflected_eq_prod_of_stopped (by linarith) (hUp δ hδ)

private theorem reversedCanonicalCountClockGeometry_atDiracTime (β δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) {v : ℝ≥0} {u : ℝ}
    (hv : (v : ℝ) = hyperbolicPhysicalTime β u) :
    hyperbolicEndpointClockGeometry δ p v =
      ((hyperbolicBrownianDiracPath β δ p).x u, (hyperbolicBrownianDiracPath β δ p).y u) := by
  rw [hyperbolicEndpointClockGeometry_apply, hyperbolicHorizontalClockPath_apply]
  simp only [hyperbolicBrownianDiracPath, hyperbolicLimitPath, hyperbolicHeight, extendOneSidedPath]
  rw [← hv, Real.toNNReal_coe]

private theorem reversedCanonicalCount_reflectedGeometry_atDiracTime
    (D : DiracPath) (G : HyperbolicEndpointGeometryPath) (hG : ∀ u, 0 < (G u).2)
    {v : ℝ≥0} {t : ℝ} (h : G v = (D.x (1-t), D.y (1-t))) :
    hyperbolicEndpointReflectedGeometry D.endpoint G v =
      ((diracReflectRotate D).x t, (diracReflectRotate D).y t) :=
  (hyperbolicEndpointReflectedGeometry_apply D.endpoint hG v).trans
    (congrArg (fun xy : ℝ × ℝ =>
      (hyperbolicReflectedRotationX D.endpoint xy.1 xy.2,
       hyperbolicReflectedRotationY D.endpoint xy.1 xy.2)) h)

private theorem reversedCanonicalCount_endpoint_eq (β δ : ℝ)
    (p : OneSidedRealPath × OneSidedRealPath) :
    (reversedCanonicalCountReflectedObservation δ p).1 = (hyperbolicBrownianDiracPath β δ p).endpoint := by
  simp only [reversedCanonicalCountReflectedObservation, hyperbolicBrownianDiracPath, hyperbolicLimitPath]

private theorem reversedCanonicalCount_age_eq_physicalTime {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((reversedHyperbolicPhysicalTime β t).toNNReal : ℝ) = hyperbolicPhysicalTime β (1-t) := by
  rw [Real.coe_toNNReal _ (reversedHyperbolicPhysicalTime_nonneg hβ (Ioo_subset_Ioc_self ht))]
  unfold reversedHyperbolicPhysicalTime hyperbolicPhysicalTime
  rw [show 1-(1-t) = t by ring]

private theorem reversedCanonicalCount_reflectedObservation_at {β : ℝ} (hβ : 0 < β)
    (δ : ℝ) (p : OneSidedRealPath × OneSidedRealPath) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (reversedCanonicalCountReflectedObservation δ p).2 (reversedHyperbolicPhysicalTime β t).toNNReal =
      ((diracReflectRotate (hyperbolicBrownianDiracPath β δ p)).x t,
       (diracReflectRotate (hyperbolicBrownianDiracPath β δ p)).y t) := by
  let D := hyperbolicBrownianDiracPath β δ p
  let G := hyperbolicEndpointClockGeometry δ p
  let v := (reversedHyperbolicPhysicalTime β t).toNNReal
  have hEnd := reversedCanonicalCount_endpoint_eq β δ p
  have hG : G v = (D.x (1-t), D.y (1-t)) :=
    reversedCanonicalCountClockGeometry_atDiracTime β δ p (reversedCanonicalCount_age_eq_physicalTime hβ ht)
  exact (congrArg (fun q : ℝ => hyperbolicEndpointReflectedGeometry q G v) hEnd).trans
    (reversedCanonicalCount_reflectedGeometry_atDiracTime D G (hyperbolicEndpointClockGeometry_height_pos δ p) hG)

/-- After the source time change, the literal observed geometry is the
path of the orthogonal conjugate in Lemma 41 on the whole physical interior. -/
theorem reversedCanonicalCountReflectedObservation_eq_reflectRotate {β : ℝ} (hβ : 0 < β)
    (δ : ℝ) (p : OneSidedRealPath × OneSidedRealPath) :
    let P := diracReflectRotate (hyperbolicBrownianDiracPath β δ p)
    let Q := reversedCanonicalCountObservedDiracPath β (reversedCanonicalCountReflectedObservation δ p)
    EqOn Q.x P.x (Ioo (0 : ℝ) 1) ∧ EqOn Q.y P.y (Ioo (0 : ℝ) 1) ∧ Q.endpoint = P.endpoint :=
  ⟨fun _t ht => congrArg Prod.fst (reversedCanonicalCount_reflectedObservation_at hβ δ p ht),
    fun _t ht => congrArg Prod.snd (reversedCanonicalCount_reflectedObservation_at hβ δ p ht),
    reversedCanonicalCount_endpoint_eq β δ p⟩

private theorem reversedCanonicalCountUpwardClockGeometry_eq (δ : ℝ) :
    reversedCanonicalCountUpwardGeometry δ (fun p => hyperbolicHorizontalClockPath (-δ-1) p.1 p.2) =
      hyperbolicEndpointClockGeometry (-δ-1) := by
  funext p
  ext1 t
  let X := hyperbolicHorizontalClockPath (-δ-1) p.1 p.2
  change (X t, hyperbolicHeight (-(δ+1/2)) (extendOneSidedPath p.1) t) =
    (X t, hyperbolicHeight (-δ-1+1/2) (extendOneSidedPath p.1) t)
  rw [show -δ-1+1/2 = -(δ+1/2) by ring]

/-- The exact Brownian phase-count reference follows from the two source
probability limits. The spectrum comparison is deterministic, and the
joint geometry law is transported through a measurable count array. -/
theorem brownianPhaseCountReference_of_reversedCanonicalJointLaw
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hUp : ReversedCanonicalUpwardJointLaw μ) (hResidual : ReversedCanonicalCountResidualReference μ) :
    BrownianPhaseCountReference μ μ := by
  intro β δ hβ hδ
  obtain ⟨P,hP,hLaw⟩ := exists_phaseModel_of_reversedCanonicalCountResidual hB hResidual hβ hδ
  rw [reversedCanonicalCountUpwardClockGeometry_eq] at hLaw
  refine ⟨P,hP,hLaw.trans ?_⟩
  have hComp := congrArg (Measure.map (reversedCanonicalCountGeometryCounts β)) (hUp δ hδ)
  rw [Measure.map_map (measurable_reversedCanonicalCountGeometryCounts β)
    (measurable_reversedCanonicalCountReflectedObservation δ)] at hComp
  exact hComp.symm.trans (map_reversedCanonicalCountGeometryCounts_eq_downward hB hB hβ hδ
    (reversedCanonicalCountReflectedObservation δ) (reversedCanonicalCountReflectedObservation_eq_reflectRotate hβ δ))

/-- An endpoint/geometry law proved on all compact cutoffs supplies the
same Brownian phase-count reference. -/
theorem brownianPhaseCountReference_of_reversedCanonicalStoppedJointLaw
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hUp : ReversedCanonicalUpwardStoppedJointLaw μ) (hResidual : ReversedCanonicalCountResidualReference μ) :
    BrownianPhaseCountReference μ μ :=
  brownianPhaseCountReference_of_reversedCanonicalJointLaw hB (reversedCanonicalUpwardJointLaw_of_stopped hB hUp) hResidual

end SineBetaMom

end
