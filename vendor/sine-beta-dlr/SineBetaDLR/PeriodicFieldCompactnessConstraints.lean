module

public import SineBetaDLR.PeriodicFieldCompactnessConfiguration

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

variable {I : Type*} [Countable I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

omit [Countable I] in
/-- Linear observations are continuous in the weak coordinates on any product
of coordinate norm balls. -/
theorem isCompact_hilbertCoordinate_pairingGraph
    (R : I → ℝ) (T : Finset I) (v : ∀ i, H i) :
    IsCompact {p : HilbertFamilyCoordinateSpace I × ℝ |
      p.1 ∈ univ.pi (fun i => hilbertWeakCoordinates '' Metric.closedBall (0 : H i) (R i)) ∧
      p.2 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (p.1 i) : H i) (v i)} := by
  let K (i : I) : Set (WeakDual ℝ (H i)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (H i)) (R i)
  let L : Set (∀ i, WeakDual ℝ (H i)) := univ.pi K
  let e : (∀ i, WeakDual ℝ (H i)) → HilbertFamilyCoordinateSpace I × ℝ :=
    fun w => (fun i k => w i (denseSeq (H i) k), ∑ i ∈ T, w i (v i))
  have hL : IsCompact L := isCompact_univ_pi fun i =>
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ (H i)) (R i)
  have he : Continuous e := by
    apply Continuous.prodMk
    · exact continuous_pi fun i => continuous_pi fun k =>
        (WeakDual.eval_continuous (denseSeq (H i) k)).comp (continuous_apply i)
    · change Continuous (fun w : ∀ i, WeakDual ℝ (H i) => ∑ i ∈ T, w i (v i))
      induction T using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert i J hi hJ =>
        simp only [Finset.sum_insert hi]
        exact ((WeakDual.eval_continuous (v i)).comp (continuous_apply i)).add hJ
  have hWeak (w : ∀ i, WeakDual ℝ (H i)) (i : I) :
      hilbertWeakEmbedding ((InnerProductSpace.toDual ℝ (H i)).symm (w i).toStrongDual) = w i := by
    simp only [hilbertWeakEmbedding, LinearIsometryEquiv.apply_symm_apply,
      WeakDual.toWeakDual_toStrongDual]
  have hEq : e '' L = {p : HilbertFamilyCoordinateSpace I × ℝ |
      p.1 ∈ univ.pi (fun i => hilbertWeakCoordinates '' Metric.closedBall (0 : H i) (R i)) ∧
      p.2 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (p.1 i) : H i) (v i)} := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      let u (i : I) : H i := (InnerProductSpace.toDual ℝ (H i)).symm (w i).toStrongDual
      have hU (i : I) : u i ∈ Metric.closedBall (0 : H i) (R i) := by
        have hi : (w i).toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ (H i)) (R i) :=
          mem_univ_pi.mp hw i
        simpa only [u, Metric.mem_closedBall, dist_zero_right,
          (InnerProductSpace.toDual ℝ (H i)).symm.norm_map] using hi
      have hCode (i : I) : hilbertWeakCoordinates (u i) = (e w).1 i := by
        funext k
        change hilbertWeakEmbedding (u i) (denseSeq (H i) k) = w i (denseSeq (H i) k)
        rw [hWeak]
      refine ⟨mem_univ_pi.mpr fun i => ⟨u i, hU i, hCode i⟩, ?_⟩
      simp only [← hCode, hilbertWeakCoordinateDecode_coordinates, u, hWeak]
      rfl
    · intro hp
      change p.1 ∈ univ.pi (fun i => hilbertWeakCoordinates '' Metric.closedBall (0 : H i) (R i)) ∧
        p.2 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (p.1 i) : H i) (v i) at hp
      choose u hu hU using mem_univ_pi.mp hp.1
      let w (i : I) : WeakDual ℝ (H i) := hilbertWeakEmbedding (u i)
      refine ⟨w, mem_univ_pi.mpr fun i => ?_, Prod.ext (funext hU) ?_⟩
      simpa only [K, w, hilbertWeakEmbedding, mem_preimage, StrongDual.toStrongDual_toWeakDual,
        Metric.mem_closedBall, dist_zero_right, (InnerProductSpace.toDual ℝ (H i)).norm_map] using hu i
      change (∑ i ∈ T, hilbertWeakEmbedding (u i) (v i)) = p.2
      rw [hp.2]
      simp_rw [← hU, hilbertWeakCoordinateDecode_coordinates]
  rw [← hEq]
  exact hL.image he

/-- Uniform coordinate second moments let a finite weak linear identity pass
to a weak limit of joint laws whenever its right side varies continuously. -/
theorem ae_hilbertCoordinate_pairing_eq_of_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed (X × HilbertFamilyCoordinateSpace I)]
    {P : ℕ → ProbabilityMeasure (X × HilbertFamilyCoordinateSpace I)}
    {Q : ProbabilityMeasure (X × HilbertFamilyCoordinateSpace I)}
    (h : Tendsto P atTop (𝓝 Q)) (B : I → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂(P n).toMeasure) ≤ B i)
    (T : Finset I) (v : ∀ i, H i) {a : X → ℝ} (ha : Continuous a)
    (hEq : ∀ n, ∀ᵐ z ∂(P n).toMeasure,
      a z.1 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i) : H i) (v i)) :
    ∀ᵐ z ∂Q.toMeasure,
      a z.1 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i) : H i) (v i) := by
  let Y := HilbertFamilyCoordinateSpace I
  let A : Set (X × Y) := {z | a z.1 =
    ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i) : H i) (v i)}
  have hGood (n : ℕ) : (P n).toMeasure Aᶜ = 0 := mem_ae_iff.mp (hEq n)
  have hMapInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z i)
      ∂Measure.map Prod.snd (P n).toMeasure) ≤ B i := by
    intro n i
    have hm : Measurable (fun z : Y => hilbertWeakCoordinateSq (H := H i) (z i)) :=
      (measurable_hilbertWeakCoordinateSq (H := H i)).comp (measurable_pi_apply i)
    rw [lintegral_map hm measurable_snd]
    exact hInt n i
  apply mem_ae_iff.mpr
  change Q.toMeasure Aᶜ = 0
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  change Q.toMeasure Aᶜ ≤ 0 + (ε : ℝ≥0∞)
  rw [zero_add]
  obtain ⟨R, hR⟩ := exists_hilbertCoordinate_closedBalls_measure_compl_le
    (fun n => Measure.map Prod.snd (P n).toMeasure) B hB hMapInt (ENNReal.coe_pos.mpr hε)
  let K : Set Y := univ.pi (fun i => hilbertWeakCoordinates '' Metric.closedBall (0 : H i) (R i))
  have hK : IsCompact K :=
    isCompact_univ_pi (fun i => isCompact_image_hilbertWeakCoordinates_closedBall (R i))
  let F : Set (X × Y) := A ∩ Prod.snd ⁻¹' K
  have hClosed : IsClosed F := by
    have hGraph := (isCompact_hilbertCoordinate_pairingGraph R T v).isClosed
    have hc : Continuous (fun z : X × Y => (z.2, a z.1)) :=
      continuous_snd.prodMk (ha.comp continuous_fst)
    convert hGraph.preimage hc using 1
    ext z
    exact and_comm
  have hMass (n : ℕ) : (P n).toMeasure Fᶜ ≤ ε := by
    rw [show Fᶜ = Aᶜ ∪ Prod.snd ⁻¹' Kᶜ from compl_inter _ _]
    apply (measure_union_le _ _).trans
    rw [hGood, zero_add, ← Measure.map_apply measurable_snd hK.isClosed.measurableSet.compl]
    exact hR n
  have hSub : Aᶜ ⊆ Fᶜ := compl_subset_compl.mpr inter_subset_left
  refine (measure_mono hSub).trans ?_
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hClosed.isOpen_compl).trans ?_
  simpa only [liminf_const] using (liminf_le_liminf (f := (atTop : Filter ℕ))
    (Eventually.of_forall hMass))

local instance periodicFieldConstraints_configurationTopology : TopologicalSpace Configuration := Configuration.vagueTopology

theorem ae_configuration_hilbertCoordinate_pairing_eq_of_tendsto
    {P : ℕ → ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I)}
    {Q : ProbabilityMeasure (Configuration × HilbertFamilyCoordinateSpace I)}
    (h : Tendsto P atTop (𝓝 Q)) (B : I → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂(P n).toMeasure) ≤ B i)
    (T : Finset I) (v : ∀ i, H i) {a : Configuration → ℝ} (ha : Continuous a)
    (hEq : ∀ n, ∀ᵐ z ∂(P n).toMeasure,
      a z.1 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i) : H i) (v i)) :
    ∀ᵐ z ∂Q.toMeasure,
      a z.1 = ∑ i ∈ T, hilbertWeakEmbedding (hilbertWeakCoordinateDecode (z.2 i) : H i) (v i) := by
  let : MetrizableSpace Configuration :=
    isEmbedding_configuration_countCoordinates.metrizableSpace
  exact ae_hilbertCoordinate_pairing_eq_of_tendsto h B hB hInt T v ha hEq

end

end SineBetaDLR

end
