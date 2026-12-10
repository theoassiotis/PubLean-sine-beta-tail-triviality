module

public import SineBetaTailTriviality.PhaseEndpointDecoupling
public import SineBetaTailTriviality.RawEndpointBridge
public import SineBetaTailTriviality.QualitativeCountCluster
import Mathlib.Tactic

/-! Exact transfer of phase count-atom convergence to the raw dilated native
configuration law. The half-open endpoint convention is changed only on the
checked null singleton events. -/

@[expose] public section

namespace SineBetaTailTriviality

open Filter MeasureTheory Set SineBetaDLR
open scoped ENNReal Topology

noncomputable section

theorem sineBeta_raw_intervalCountAtom_measure_law (β : ℝ) (hβ : 0 < β)
    (P : SineBetaMom.PhaseModel) (hP : SineBetaMom.IsPhaseModel P β 0)
    {m : ℕ} (I : Fin m → ClusterInterval) (k : Fin m → ℕ) :
    (((sineBetaLaw β hβ) : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))) (intervalCountAtom I k) =
      P.law (rawPhaseCountAtom P (fun i => (I i).lower) (fun i => (I i).upper) k) := by
  let μ := ((sineBetaLaw β hβ) : Measure Configuration).map
    (Configuration.dilate (2*Real.pi) (by positivity))
  let X (γ : Configuration) (i : Fin m) : ℝ≥0∞ := γ.count (I i).carrier
  let Y (ω : P.Sample) (i : Fin m) : ℝ≥0∞ :=
    SineBetaMom.pointCount P (Ioc (I i).lower (I i).upper) ω
  have hX : Measurable X := measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      (Configuration.measurable_count (I i).measurableSet_carrier)
  have hY : Measurable Y := measurable_pi_iff.mpr fun i =>
    hP.2.2.2.2.2.2.1 _ measurableSet_Ioc
  have hRaw : X =ᵐ[μ] (fun γ i => γ.measure (Ioc (I i).lower (I i).upper)) := by
    have hEnds := ae_all_iff.mpr fun i : Fin m =>
      (sineBeta_raw_ae_measure_singleton_eq_zero β hβ (I i).lower).and
        (sineBeta_raw_ae_measure_singleton_eq_zero β hβ (I i).upper)
    filter_upwards [hEnds] with γ hγ
    funext i
    change (γ.count (I i).carrier : ℝ≥0∞) = _
    rw [← γ.measure_eq_count (I i).measurableSet_carrier (I i).bounded_carrier]
    exact measure_Ico_eq_Ioc_of_endpoints (hγ i).1 (hγ i).2
  have hLaw : μ.map X = P.law.map Y := by
    rw [Measure.map_congr hRaw]
    exact sineBeta_raw_joint_Ioc_measure_law β hβ P hP _ _
  have hAtomX : X ⁻¹' {fun i => (k i : ℝ≥0∞)} = intervalCountAtom I k := by
    ext γ
    simp only [mem_preimage, mem_singleton_iff, intervalCountAtom, mem_ofPred_eq,
      funext_iff, X, Nat.cast_inj]
  have hAtomY : Y ⁻¹' {fun i => (k i : ℝ≥0∞)} =
      rawPhaseCountAtom P (fun i => (I i).lower) (fun i => (I i).upper) k := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, rawPhaseCountAtom, mem_ofPred_eq,
      funext_iff, Y]
  have h := congrArg (fun ν : Measure (Fin m → ℝ≥0∞) => ν {fun i => (k i : ℝ≥0∞)}) hLaw
  rwa [Measure.map_apply hX (measurableSet_singleton _),
    Measure.map_apply hY (measurableSet_singleton _), hAtomX, hAtomY] at h

theorem intervalCountAtom_addCases {p q : ℕ} (I : Fin p → ClusterInterval)
    (J : Fin q → ClusterInterval) (k : Fin p → ℕ) (l : Fin q → ℕ) :
    intervalCountAtom (Fin.addCases I J) (Fin.addCases k l) =
      intervalCountAtom I k ∩ intervalCountAtom J l := by
  ext γ
  simp only [intervalCountAtom, mem_ofPred_eq, mem_inter_iff, funext_iff]
  rw [Fin.forall_fin_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

theorem rawPhaseCountAtom_cluster_addCases (P : SineBetaMom.PhaseModel)
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval)
    (k : Fin p → ℕ) (l : Fin q → ℕ) :
    rawPhaseCountAtom P (fun i : Fin (p+q) => (Fin.addCases I J i : ClusterInterval).lower)
      (fun i : Fin (p+q) => (Fin.addCases I J i : ClusterInterval).upper) (Fin.addCases k l) =
      rawPhaseCountAtom P (fun i => (I i).lower) (fun i => (I i).upper) k ∩
        rawPhaseCountAtom P (fun j => (J j).lower) (fun j => (J j).upper) l := by
  ext ω
  simp only [rawPhaseCountAtom, mem_ofPred_eq, mem_inter_iff]
  rw [Fin.forall_fin_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

                                                                            
                                                                             
                   
theorem sineBeta_raw_jointCountAtomDecay_of_phase
    (β : ℝ) (hβ : 0 < β) (P : SineBetaMom.PhaseModel)
    (hP : SineBetaMom.IsPhaseModel P β 0) (hAtoms : RawJointCountAtomConvergence P) :
    RawOppositeHalfLineJointCountAtomDecay
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) := by
  let μ := ((sineBetaLaw β hβ) : Measure Configuration).map
    (Configuration.dilate (2*Real.pi) (by positivity))
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (Configuration.measurable_dilate (by positivity)).aemeasurable).2 inferInstance
  intro p q _hp _hq I J _hI _hJ _hLeft _hRight k l
  have hMargI := sineBeta_raw_intervalCountAtom_measure_law β hβ P hP I k
  have hMargJ := sineBeta_raw_intervalCountAtom_measure_law β hβ P hP J l
  change μ (intervalCountAtom I k) = _ at hMargI
  change μ (intervalCountAtom J l) = _ at hMargJ
  have hJoint (r : ℝ) : μ (intervalCountAtom I k ∩
      intervalCountAtom (fun j => (J j).shift r) l) =
      P.law (rawPhaseCountAtom P (fun i => (I i).lower) (fun i => (I i).upper) k ∩
        rawPhaseCountAtom P (fun j => r+(J j).lower) (fun j => r+(J j).upper) l) := by
    have h := sineBeta_raw_intervalCountAtom_measure_law β hβ P hP
      (Fin.addCases I (fun j => (J j).shift r)) (Fin.addCases k l)
    rw [intervalCountAtom_addCases, rawPhaseCountAtom_cluster_addCases] at h
    simpa only [ClusterInterval.shift, add_comm] using h
  have hPhase := hAtoms p q (fun i => (I i).lower) (fun i => (I i).upper)
    (fun j => (J j).lower) (fun j => (J j).upper)
    (fun i => (I i).ordered.le) (fun j => (J j).ordered.le) k l
  have hEN : Tendsto (fun r : ℝ => μ (intervalCountAtom I k ∩
      intervalCountAtom (fun j => (J j).shift r) l)) atTop
      (𝓝 (μ (intervalCountAtom I k) * μ (intervalCountAtom J l))) := by
    simpa only [hJoint, hMargI, hMargJ] using hPhase
  have ht := (ENNReal.continuousAt_toReal
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).tendsto.comp hEN
  change Tendsto (fun r : ℝ =>
    (μ (intervalCountAtom I k ∩ intervalCountAtom (fun j => (J j).shift r) l)).toReal)
    atTop (𝓝 ((μ (intervalCountAtom I k)).toReal * (μ (intervalCountAtom J l)).toReal))
  simpa only [ENNReal.toReal_mul, Function.comp_def] using ht

end

end SineBetaTailTriviality

end
