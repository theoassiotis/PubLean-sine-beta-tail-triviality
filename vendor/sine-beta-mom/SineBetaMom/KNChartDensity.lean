module

public import SineBetaMom.KNChartVolume
public import SineBetaMom.SpectralWeightGammaOrdered
public import SineBetaMom.KillipNenciuJacobian
public import SineBetaMom.ChartDensityChange

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace SineBetaMom

noncomputable def knSourceChartLaw (β : ℝ) (n : ℕ) : Measure (KNChart n) :=
  (spectralGammaOrderedSourceLaw β n).map (knPhysicalCoordinateEquiv n).symm

noncomputable def knTargetChartLaw (β : ℝ) (n : ℕ) : Measure (KNChart n) :=
  (spectralGammaTargetLaw β n).map (knCoefficientCoordinateEquiv n).symm

noncomputable def knSourceChartDensity (β : ℝ) {n : ℕ} (x : KNChart n) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralGammaSourceDensity β (knChartAngle x) (knChartWeight x))

noncomputable def knTargetChartDensity (β : ℝ) {n : ℕ} (x : KNChart n) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralGammaTargetDensity β (x (knMassIndex n))
    (fun j : Fin n => knChartCoefficient x j.val))

noncomputable def knTargetChartDomain (n : ℕ) : Set (KNChart n) :=
  knCoefficientCoordinateEquiv n ⁻¹' spectralGammaTargetDomain n

theorem knSortedSpectralChart_eq_physical_preimage (n : ℕ) :
    knSortedSpectralChart n = knPhysicalCoordinateEquiv n ⁻¹' spectralGammaOrderedSourceDomain n := by
  ext x
  simp only [knSortedSpectralChart, mem_ofPred_eq, mem_preimage,
    knPhysicalCoordinateEquiv_apply, spectralGammaOrderedSourceDomain, mem_prod,
    spectralGammaOrderedAngles, spectralGammaPositiveWeightSet]
  tauto

private theorem measurable_spectralGammaSourceDensity {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Measurable (fun p : SpectralGammaSource n => ENNReal.ofReal (spectralGammaSourceDensity β p.1 p.2)) := by
  unfold spectralGammaSourceDensity
  have hG : Measurable (fun w : Fin (n+1) → ℝ => ∏ i, gammaPDFReal (β/2) 1 (w i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_gammaPDFReal _ _).comp (measurable_pi_apply i)
  exact ((measurable_const.mul ((continuous_circularWeight hβ.le _).measurable.comp
    measurable_fst)).mul (hG.comp measurable_snd)).ennreal_ofReal

private theorem measurable_spectralGammaTargetDensity (β : ℝ) (n : ℕ) :
    Measurable (fun p : SpectralGammaTarget n => ENNReal.ofReal (spectralGammaTargetDensity β p.1 p.2.1)) := by
  unfold spectralGammaTargetDensity
  have hG : Measurable (fun a : Fin n → ℂ => ∏ j, spectralGammaDiskDensity β j (a j)) :=
    Finset.measurable_prod _ fun j _ => (measurable_spectralGammaDiskDensity β j).comp (measurable_pi_apply j)
  exact (((measurable_gammaPDFReal _ _).comp measurable_fst).mul
    (hG.comp (measurable_fst.comp measurable_snd))).div_const _ |>.ennreal_ofReal

theorem knSourceChartLaw_eq_withDensity {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    knSourceChartLaw β n = (volume.restrict (knSortedSpectralChart n)).withDensity (knSourceChartDensity β) := by
  let e := knPhysicalCoordinateEquiv n
  have hV : (volume : Measure (SpectralGammaSource n)).map e.symm = volume :=
    (volume_preserving_knPhysicalCoordinateEquiv n).symm.map_eq
  have hDom : e.symm ⁻¹' knSortedSpectralChart n = spectralGammaOrderedSourceDomain n := by
    rw [knSortedSpectralChart_eq_physical_preimage, ← Set.preimage_comp]
    exact congrArg (fun f => f ⁻¹' spectralGammaOrderedSourceDomain n) e.self_comp_symm
  unfold knSourceChartLaw spectralGammaOrderedSourceLaw
  rw [spectralGammaOrderedSourceVolume_eq_restrict, map_withDensity_chartEquiv _ _
    (measurable_spectralGammaSourceDensity hβ n), ← hDom,
    ← Measure.restrict_map e.symm.measurable (isOpen_knSortedSpectralChart n).measurableSet, hV]
  congr 1
  funext x
  simp [knSourceChartDensity]

theorem knTargetChartLaw_eq_withDensity {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    knTargetChartLaw β n = (volume.restrict (knTargetChartDomain n)).withDensity (knTargetChartDensity β) := by
  let e := knCoefficientCoordinateEquiv n
  have hV : (volume : Measure (SpectralGammaTarget n)).map e.symm = volume :=
    (volume_preserving_knCoefficientCoordinateEquiv n).symm.map_eq
  have hDom : e.symm ⁻¹' knTargetChartDomain n = spectralGammaTargetDomain n := by
    unfold knTargetChartDomain
    rw [← Set.preimage_comp]
    exact congrArg (fun f => f ⁻¹' spectralGammaTargetDomain n) e.self_comp_symm
  have hT : MeasurableSet (knTargetChartDomain n) :=
    (isOpen_spectralGammaTargetDomain n).measurableSet.preimage e.measurable
  unfold knTargetChartLaw
  rw [spectralGammaTargetLaw_eq_withDensity hβ, spectralGammaTargetVolume_eq_restrict,
    map_withDensity_chartEquiv _ _ (measurable_spectralGammaTargetDensity β n), ← hDom,
    ← Measure.restrict_map e.symm.measurable hT, hV]
  congr 1
  funext x
  rw [Function.comp_apply, MeasurableEquiv.symm_symm, knCoefficientCoordinateEquiv_apply]
  rfl

theorem measurable_knSourceChartDensity {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Measurable (knSourceChartDensity (n := n) β) := by
  change Measurable (fun x : KNChart n =>
    ENNReal.ofReal (spectralGammaSourceDensity β (knChartAngle x) (knChartWeight x)))
  simpa only [Function.comp_def, knPhysicalCoordinateEquiv_apply, knSourceChartDensity] using
    (measurable_spectralGammaSourceDensity hβ n).comp (knPhysicalCoordinateEquiv n).measurable

theorem measurable_knTargetChartDensity (β : ℝ) (n : ℕ) :
    Measurable (knTargetChartDensity (n := n) β) := by
  change Measurable (fun x : KNChart n => ENNReal.ofReal (spectralGammaTargetDensity β
    (x (knMassIndex n)) (fun j : Fin n => knChartCoefficient x j.val)))
  simpa only [Function.comp_def, knCoefficientCoordinateEquiv_apply, knTargetChartDensity] using
    (measurable_spectralGammaTargetDensity β n).comp (knCoefficientCoordinateEquiv n).measurable

theorem knSourceChartLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (knSourceChartLaw β n) := by
  have := spectralGammaOrderedSourceLaw_isProbabilityMeasure hβ n
  exact (Measure.isProbabilityMeasure_map_iff (knPhysicalCoordinateEquiv n).symm.measurable.aemeasurable).mpr
    inferInstance

theorem knTargetChartLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (knTargetChartLaw β n) := by
  have := spectralGammaTargetLaw_isProbabilityMeasure hβ n
  exact (Measure.isProbabilityMeasure_map_iff (knCoefficientCoordinateEquiv n).symm.measurable.aemeasurable).mpr
    inferInstance

private theorem knChartDensity_identity {β : ℝ} (hβ : 0 < β) {n : ℕ} {x : KNChart n}
    (hx : x ∈ knSortedSpectralChartSlit n) :
    knSourceChartDensity β x =
      ENNReal.ofReal |(fderiv ℝ knSpectralToCoefficient x).det| *
        knTargetChartDensity β (knSpectralToCoefficient x) := by
  let α (j : Fin n) := knChartVerblunsky x j.val
  have hα (j : Fin n) : ‖α j‖ < 1 :=
    norm_finiteVerblunsky_lt_one (knChartNode_norm x) (knSortedSpectralChart_node_injective hx.1)
      hx.1.1 (show j.val+1 < n+1 by omega)
  have hDet := killipNenciu_lemma4_1_circular_normalized (Nat.succ_pos n)
    (knSortedSpectralChart_angleInterval hx.1) hx.1.2.2.injective hx.1.1
  change (∏ i, knChartWeight x i) * circularWeight 2 (knChartAngle x) /
    (∑ i, knChartWeight x i)^(n+1) = ∏ j ∈ Finset.range n,
      (1-‖knChartVerblunsky x j‖^2)^(n-j) at hDet
  rw [← Fin.prod_univ_eq_prod_range (fun j =>
    (1-‖knChartVerblunsky x j‖^2)^(n-j))] at hDet
  have hD := spectralGammaSourceDensity_eq_target_mul_jacobian hβ (knChartAngle x) (knChartWeight x)
    α hx.1.1 hα hDet
  have hJ := abs_det_fderiv_knSpectralToCoefficient_of_locally_eq hx.1
    (differentiableAt_knSpectralToCoefficient hx) (by
      filter_upwards [(isOpen_knSortedSpectralChart n).mem_nhds hx.1] with y hy
      exact knCoefficientLaurentMoments_comp_spectral hy)
  unfold knSourceChartDensity knTargetChartDensity
  rw [knSpectralToCoefficient_mass, show (fun j : Fin n => knChartCoefficient (knSpectralToCoefficient x)
      j.val) = α from funext fun j =>
    knChartCoefficient_of_spectral_eq x hx.1.1 (knSortedSpectralChart_node_injective hx.1) j.isLt.le]
  rw [hD, mul_comm _ (spectralGammaJacobianFactor _ _ _), ← hJ, ENNReal.ofReal_mul (abs_nonneg _)]

theorem mapsTo_knSpectralToCoefficient {n : ℕ} :
    MapsTo knSpectralToCoefficient (knSortedSpectralChartSlit n) (knTargetChartDomain n) := by
  intro x hx
  rw [knTargetChartDomain, mem_preimage, knCoefficientCoordinateEquiv_apply, spectralGammaTargetDomain]
  refine ⟨knSpectralToCoefficient_mass_pos hx.1, ⟨?_, knSpectralToCoefficient_terminal_mem_Ioo hx⟩⟩
  intro j _
  change knChartCoefficient (knSpectralToCoefficient x) j.val ∈ Metric.ball (0 : ℂ) 1
  rw [knChartCoefficient_of_spectral_eq x hx.1.1 (knSortedSpectralChart_node_injective hx.1) j.isLt.le,
    Metric.mem_ball, dist_zero_right]
  exact knChartVerblunsky_disk_norm_lt hx.1 j

theorem knSourceChartLaw_eq_withDensity_slit {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (hCut : ∀ᵐ x ∂(volume : Measure (KNChart n)).restrict (knSortedSpectralChart n),
      x ∈ knSortedSpectralChartSlit n) :
    knSourceChartLaw β n = (volume.restrict (knSortedSpectralChartSlit n)).withDensity
      (knSourceChartDensity β) := by
  have hs : MeasurableSet (knSortedSpectralChartSlit n) :=
    (isOpen_knSortedSpectralChartSlit n).measurableSet
  have hIncl : knSortedSpectralChartSlit n ⊆ knSortedSpectralChart n := fun _ hx => hx.1
  have hVol : (volume : Measure (KNChart n)).restrict (knSortedSpectralChartSlit n) =
      volume.restrict (knSortedSpectralChart n) := by
    calc
      _ = (volume.restrict (knSortedSpectralChart n)).restrict (knSortedSpectralChartSlit n) := by
        rw [Measure.restrict_restrict hs, inter_eq_left.mpr hIncl]
      _ = _ := Measure.restrict_eq_self_of_ae_mem hCut
  rw [hVol, knSourceChartLaw_eq_withDensity hβ]

/-- With the branch cut removed on a set of full measure, the ordered
spectral chart has the independent mass, disk and terminal target law. -/
theorem map_knSpectralToCoefficient {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (hCut : ∀ᵐ x ∂(volume : Measure (KNChart n)).restrict (knSortedSpectralChart n),
      x ∈ knSortedSpectralChartSlit n) :
    (knSourceChartLaw β n).map knSpectralToCoefficient = knTargetChartLaw β n := by
  have hS := knSourceChartLaw_eq_withDensity_slit hβ n hCut
  have hT := knTargetChartLaw_eq_withDensity hβ n
  let : IsProbabilityMeasure ((volume.restrict (knSortedSpectralChartSlit n)).withDensity
    (knSourceChartDensity β)) := hS ▸ knSourceChartLaw_isProbabilityMeasure hβ n
  let : IsProbabilityMeasure ((volume.restrict (knTargetChartDomain n)).withDensity
    (knTargetChartDensity β)) := hT ▸ knTargetChartLaw_isProbabilityMeasure hβ n
  rw [hS,hT]
  exact map_chartDensity_eq (isOpen_knSortedSpectralChartSlit n).measurableSet
    measurable_knSpectralToCoefficient knSpectralToCoefficient_injOn_slit
    mapsTo_knSpectralToCoefficient (fun _ hx =>
      (differentiableAt_knSpectralToCoefficient hx).hasFDerivAt.hasFDerivWithinAt)
    (measurable_knSourceChartDensity hβ n) (measurable_knTargetChartDensity β n)
    (fun _ hx => knChartDensity_identity hβ hx)

theorem measurePreserving_spectralGammaChart_of_ae_cut {β : ℝ} (hβ : 0 < β) (n : ℕ)
    (hCut : ∀ᵐ x ∂(volume : Measure (KNChart n)).restrict (knSortedSpectralChart n),
      x ∈ knSortedSpectralChartSlit n) :
    MeasurePreserving (knCoefficientCoordinateEquiv n ∘ knSpectralToCoefficient ∘
      (knPhysicalCoordinateEquiv n).symm) (spectralGammaOrderedSourceLaw β n)
        (spectralGammaTargetLaw β n) := by
  let e := knPhysicalCoordinateEquiv n
  let c := knCoefficientCoordinateEquiv n
  have hm := measurable_knSpectralToCoefficient (n := n)
  refine ⟨c.measurable.comp (hm.comp e.symm.measurable), ?_⟩
  change (spectralGammaOrderedSourceLaw β n).map (c ∘ knSpectralToCoefficient ∘ e.symm) = _
  calc
    _ = ((knSourceChartLaw β n).map knSpectralToCoefficient).map c := by
      rw [knSourceChartLaw, Measure.map_map hm e.symm.measurable,
        Measure.map_map c.measurable (hm.comp e.symm.measurable)]
    _ = (knTargetChartLaw β n).map c := by rw [map_knSpectralToCoefficient hβ n hCut]
    _ = _ := by
      rw [knTargetChartLaw, Measure.map_map c.measurable c.symm.measurable, c.self_comp_symm,
        Measure.map_id]

end SineBetaMom

end
