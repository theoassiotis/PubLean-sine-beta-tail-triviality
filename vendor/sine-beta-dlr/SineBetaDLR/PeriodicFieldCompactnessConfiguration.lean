module

public import SineBetaDLR.PeriodicFieldCompactnessLaw
public import SineBetaDLR.ConfigurationStandardBorel
public import SineBetaDLR.VagueRootContinuity

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- Weak convergence of pushforwards along a topological embedding determines
weak convergence of the laws on its domain. -/
theorem tendsto_of_tendsto_probability_maps_embedding
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {e : X → Y} (he : IsEmbedding e) {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto (fun n => (P n).map e) atTop (𝓝 (Q.map e))) :
    Tendsto P atTop (𝓝 Q) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  obtain ⟨U, hU, rfl⟩ := he.isInducing.isOpen_iff.mp hG
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply he.continuous.measurable
    hU.measurableSet] using ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU

local instance periodicFieldConfiguration_topology : TopologicalSpace Configuration := Configuration.vagueTopology

abbrev ConfigurationCoordinateSpace := Configuration.CountTestIndex → ℝ

theorem isEmbedding_configuration_countCoordinates : IsEmbedding Configuration.countCoordinates :=
  (show IsInducing Configuration.countCoordinates from
    ⟨Configuration.vagueTopology_eq_induced_countCoordinates⟩).isEmbedding

theorem measurableEmbedding_configuration_countCoordinates :
    MeasurableEmbedding Configuration.countCoordinates :=
  isEmbedding_configuration_countCoordinates.continuous.measurable.measurableEmbedding
    isEmbedding_configuration_countCoordinates.injective

local instance periodicFieldConfiguration_nonempty : Nonempty Configuration := ⟨Configuration.ofTuple (n := 0) Fin.elim0⟩

variable {I : Type*} [Countable I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

/-- The joint topology is vague in the configuration and scalarwise weak in the
field coordinates. The limit remains on configurations, with exactly the given marginal. -/
theorem exists_configuration_weakSubsequence_of_hilbert_coordinate_bounds
    (P : ℕ → ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I))
    (Pinf : PointProcess) (hPinf : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 Pinf))
    (B : I → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂(P n).toMeasure) ≤ B i) :
    ∃ Q : ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I), ∃ s : ℕ → ℕ,
      StrictMono s ∧ Tendsto (P ∘ s) atTop (𝓝 Q) ∧ Q.map Prod.fst = Pinf ∧
      (∀ i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂Q.toMeasure) ≤ B i) ∧
      (∀ᵐ z ∂Q.toMeasure, ∀ i, z.2 i ∈ range (hilbertWeakCoordinates : H i → ℕ → ℝ)) := by
  let Y := HilbertFamilyCoordinateSpace I
  let e : Configuration × Y → ConfigurationCoordinateSpace × Y :=
    Prod.map Configuration.countCoordinates id
  have he : IsEmbedding e := isEmbedding_configuration_countCoordinates.prodMap .id
  have hem : MeasurableEmbedding e := measurableEmbedding_configuration_countCoordinates.prodMap .id
  let D : ConfigurationCoordinateSpace × Y → Configuration × Y :=
    Prod.map measurableEmbedding_configuration_countCoordinates.invFun id
  have hD : Measurable D := measurableEmbedding_configuration_countCoordinates.measurable_invFun.prodMap
    measurable_id
  let Pcode : ℕ → ProbabilityMeasure (ConfigurationCoordinateSpace × Y) := fun n => (P n).map e
  have hC : Measurable Configuration.countCoordinates := measurableEmbedding_configuration_countCoordinates.measurable
  have he_cont : Continuous Configuration.countCoordinates := isEmbedding_configuration_countCoordinates.continuous
  have hPC : Tendsto (fun n => (Pcode n).map Prod.fst) atTop (𝓝 (Pinf.map Configuration.countCoordinates)) := by
    have hEq (n : ℕ) : (Pcode n).map Prod.fst = ((P n).map Prod.fst).map Configuration.countCoordinates := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.fst (Measure.map e (P n).toMeasure) =
        Measure.map Configuration.countCoordinates (Measure.map Prod.fst (P n).toMeasure)
      rw [Measure.map_map measurable_fst hem.measurable, Measure.map_map hC measurable_fst]
      rfl
    simp_rw [hEq]
    exact ((ProbabilityMeasure.continuous_map he_cont).tendsto Pinf).comp hPinf
  have hCodeInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂(Pcode n).toMeasure) ≤ B i := by
    intro n i
    have hi : Measurable (fun z : ConfigurationCoordinateSpace × Y =>
        hilbertWeakCoordinateSq (H := H i) (z.2 i)) := (measurable_hilbertWeakCoordinateSq (H := H i)).comp
          ((measurable_pi_apply i).comp measurable_snd)
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hi hem.measurable]
    exact hInt n i
  obtain ⟨Qcode, s, hs, hsQ, hm, hQ, hRange⟩ :=
    exists_weakSubsequence_of_hilbert_coordinate_bounds Pcode _ hPC B hB hCodeInt
  have hSupport : ∀ᵐ z ∂Qcode.toMeasure, z.1 ∈ range Configuration.countCoordinates := by
    have hM := measurableEmbedding_configuration_countCoordinates.measurableSet_range
    have ha := ae_map_mem_range (μ := Pinf.toMeasure) hM hC.aemeasurable
    rw [← ProbabilityMeasure.toMeasure_map, ← hm, ProbabilityMeasure.toMeasure_map] at ha
    exact (ae_map_iff measurable_fst.aemeasurable hM).mp ha
  have hED : e ∘ D =ᵐ[Qcode.toMeasure] id := by
    filter_upwards [hSupport] with z hz
    obtain ⟨γ, hγ⟩ := hz
    refine Prod.ext ?_ ?_
    · change Configuration.countCoordinates (measurableEmbedding_configuration_countCoordinates.invFun z.1) = z.1
      rw [← hγ, measurableEmbedding_configuration_countCoordinates.leftInverse_invFun]
    · rfl
  let Q := Qcode.map D
  have hQE : Q.map e = Qcode := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map e (Measure.map D Qcode.toMeasure) = Qcode.toMeasure
    rw [Measure.map_map hem.measurable hD, Measure.map_congr hED, Measure.map_id]
  have hConv : Tendsto (P ∘ s) atTop (𝓝 Q) := by
    apply tendsto_of_tendsto_probability_maps_embedding he
    rw [hQE]
    exact hsQ
  have hM : Q.map Prod.fst = Pinf := by
    apply ProbabilityMeasure.toMeasure_injective
    apply measurableEmbedding_configuration_countCoordinates.map_injective
    have hm' := congrArg ProbabilityMeasure.toMeasure (hQE ▸ hm)
    change Measure.map Prod.fst (Measure.map e Q.toMeasure) = Measure.map Configuration.countCoordinates
      Pinf.toMeasure at hm'
    change Measure.map Configuration.countCoordinates (Measure.map Prod.fst Q.toMeasure) = _
    rw [Measure.map_map hC measurable_fst, ← hm', Measure.map_map measurable_fst hem.measurable]
    rfl
  refine ⟨Q, s, hs, hConv, hM, fun i => ?_, ?_⟩
  · change (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂Measure.map D Qcode.toMeasure) ≤ B i
    have hi : Measurable (fun z : Configuration × Y => hilbertWeakCoordinateSq (H := H i) (z.2 i)) :=
      (measurable_hilbertWeakCoordinateSq (H := H i)).comp ((measurable_pi_apply i).comp measurable_snd)
    rw [lintegral_map hi hD]
    exact hQ i
  · rw [ae_all_iff] at hRange ⊢
    intro i
    have hMeas : MeasurableSet {z : Configuration × Y |
        z.2 i ∈ range (hilbertWeakCoordinates : H i → ℕ → ℝ)} :=
      ((measurableEmbedding_hilbertWeakCoordinates (H := H i)).measurableSet_range).preimage
        ((measurable_pi_apply i).comp measurable_snd)
    exact (ae_map_iff hD.aemeasurable hMeas).mpr (hRange i)

/-- A continuous symmetry survives this joint weak limit. -/
theorem probability_map_eq_self_of_configuration_weak_limit
    {P : ℕ → ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I)}
    {Q : ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I)}
    (h : Tendsto P atTop (𝓝 Q)) {T : Configuration × HilbertFamilyCoordinateSpace I →
      Configuration × HilbertFamilyCoordinateSpace I} (hT : Continuous T)
    (hP : ∀ n, (P n).map T = P n) :
    Q.map T = Q := by
  let e : Configuration × HilbertFamilyCoordinateSpace I →
      ConfigurationCoordinateSpace × HilbertFamilyCoordinateSpace I :=
    Prod.map Configuration.countCoordinates id
  have he : IsEmbedding e := isEmbedding_configuration_countCoordinates.prodMap .id
  have hem : MeasurableEmbedding e := measurableEmbedding_configuration_countCoordinates.prodMap .id
  have hi : Function.Injective (fun μ : ProbabilityMeasure
      (Configuration × HilbertFamilyCoordinateSpace I) => μ.map e) := by
    intro μ ν hμν
    apply ProbabilityMeasure.toMeasure_injective
    exact hem.map_injective (congrArg ProbabilityMeasure.toMeasure hμν)
  let : T2Space (ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I)) :=
    T2Space.of_injective_continuous hi (ProbabilityMeasure.continuous_map he.continuous)
  exact tendsto_nhds_unique (by
    have ht := ((ProbabilityMeasure.continuous_map hT).tendsto Q).comp h
    have hEq : (fun ν : ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I) => ν.map T) ∘ P = P :=
      funext hP
    rwa [hEq] at ht) h

end

end SineBetaDLR

end
