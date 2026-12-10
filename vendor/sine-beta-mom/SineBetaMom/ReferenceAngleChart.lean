module

public import SineBetaMom.CircleRotation
public import SineBetaMom.FiniteAngleObservation
public import SineBetaMom.SineIndexedSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

local instance : Fact (0 < radianPeriod) := ⟨Real.two_pi_pos⟩

/-- The half-open principal representative of any radian angle. -/
noncomputable def principalAngle (x : ℝ) : ℝ :=
  AddCircle.equivIco radianPeriod (-Real.pi) (x : AddCircle radianPeriod)

private theorem chart_upperEndpoint : -Real.pi + radianPeriod = Real.pi := by
  unfold radianPeriod
  ring

theorem principalAngle_mem (x : ℝ) : principalAngle x ∈ angleInterval := by
  simpa only [principalAngle, angleInterval, chart_upperEndpoint] using
    (AddCircle.equivIco radianPeriod (-Real.pi) (x : AddCircle radianPeriod)).property

theorem principalAngle_eq_self_of_mem {x : ℝ} (hx : x ∈ angleInterval) : principalAngle x = x := by
  apply AddCircle.equivIco_coe_of_mem
  simpa only [angleInterval, chart_upperEndpoint] using hx

private theorem principalAngle_quotient (x : ℝ) :
    ((principalAngle x : ℝ) : AddCircle radianPeriod) = (x : AddCircle radianPeriod) :=
  AddCircle.coe_equivIco

private theorem radianRepresentative_mem (s : AddCircle radianPeriod) :
    radianRepresentative s ∈ Ioc (-Real.pi) Real.pi := by
  simpa only [radianRepresentative, chart_upperEndpoint] using
    (AddCircle.equivIoc radianPeriod (-Real.pi) s).property

private theorem principalAngle_eq_ite (x : ℝ) :
    principalAngle x = if rotateAngle 0 x = Real.pi then -Real.pi else rotateAngle 0 x := by
  let s : AddCircle radianPeriod := x
  let y := radianRepresentative s
  have hY : rotateAngle 0 x = y := by
    simp [rotateAngle, y, s]
  have hYq : (y : AddCircle radianPeriod) = (x : AddCircle radianPeriod) :=
    AddCircle.coe_equivIoc
  have hy := radianRepresentative_mem s
  rw [hY]
  by_cases hEnd : y = Real.pi
  · rw [ite_eq_left hEnd]
    have hp : ((Real.pi : ℝ) : AddCircle radianPeriod) = ((-Real.pi : ℝ) : AddCircle radianPeriod) := by
      simpa only [chart_upperEndpoint] using AddCircle.coe_add_period radianPeriod (-Real.pi)
    have hSame : ((-Real.pi : ℝ) : AddCircle radianPeriod) = (x : AddCircle radianPeriod) :=
      hp.symm.trans (hEnd ▸ hYq)
    have hEndMem : -Real.pi ∈ angleInterval := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    calc
      principalAngle x = principalAngle (-Real.pi) := by unfold principalAngle; rw [hSame]
      _ = -Real.pi := principalAngle_eq_self_of_mem hEndMem
  · rw [ite_eq_right hEnd]
    have hMem : y ∈ angleInterval := ⟨hy.1.le, lt_of_le_of_ne hy.2 hEnd⟩
    calc
      principalAngle x = principalAngle y := by unfold principalAngle; rw [hYq]
      _ = y := principalAngle_eq_self_of_mem hMem

theorem measurable_principalAngle : Measurable principalAngle := by
  have hRot := (measurePreserving_rotateAngle 0).measurable
  have hEnd : MeasurableSet {x | rotateAngle 0 x = Real.pi} :=
    measurableSet_eq_fun hRot measurable_const
  rw [show principalAngle = fun x => if rotateAngle 0 x = Real.pi then -Real.pi else rotateAngle 0 x
    from funext principalAngle_eq_ite]
  exact Measurable.ite hEnd measurable_const hRot

theorem unitPoint_principalAngle (x : ℝ) : unitPoint (principalAngle x) = unitPoint x := by
  have hh : ((principalAngle x - x : ℝ) : AddCircle radianPeriod) = 0 := by
    rw [AddCircle.coe_sub, principalAngle_quotient, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := radianPeriod)).mp hh
  rw [unitPoint_eq_circleExp, unitPoint_eq_circleExp]
  exact congrArg Subtype.val (Circle.exp_eq_exp.mpr ⟨n, by
    rw [zsmul_eq_mul] at hn
    dsimp only [radianPeriod] at hn
    linarith⟩)

/-- The scaled principal representatives are exactly the cut of the
periodic spectral lifts by the scaled principal chart. -/
theorem range_scaledPrincipalAngles {N : ℕ} (hN : 0 < N) (θ : Angles N) :
    Set.range (fun i => (N : ℝ) * principalAngle (θ i)) =
      {x | ∃ (i : Fin N) (k : ℤ), x = (N : ℝ) * (θ i + (k : ℝ) * radianPeriod)} ∩
        spatialInterval N := by
  have hRank : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hScale (y : ℝ) : (N : ℝ) * y ∈ spatialInterval N ↔ y ∈ angleInterval := by
    simp only [spatialInterval, angleInterval, Set.mem_Ico]
    rw [mul_comm (-Real.pi), mul_comm Real.pi,
      mul_le_mul_iff_right₀ hRank, mul_lt_mul_iff_right₀ hRank]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    have hDiff : ((principalAngle (θ i) - θ i : ℝ) : AddCircle radianPeriod) = 0 := by
      rw [AddCircle.coe_sub, principalAngle_quotient, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := radianPeriod)).mp hDiff
    rw [zsmul_eq_mul] at hk
    have hShift : principalAngle (θ i) = θ i + (k : ℝ) * radianPeriod := by linarith
    exact ⟨⟨i, k, congrArg ((N : ℝ) * ·) hShift⟩,
      (hScale _).mpr (principalAngle_mem _)⟩
  · rintro ⟨⟨i, k, rfl⟩, hx⟩
    have hChart := (hScale _).mp hx
    have hShift : ((θ i + (k : ℝ) * radianPeriod : ℝ) : AddCircle radianPeriod) =
        (θ i : AddCircle radianPeriod) := by
      rw [← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
        AddCircle.coe_period, zsmul_zero, add_zero]
    have hRep : principalAngle (θ i + (k : ℝ) * radianPeriod) = principalAngle (θ i) := by
      unfold principalAngle
      rw [hShift]
    exact ⟨i, congrArg ((N : ℝ) * ·) (hRep.symm.trans (principalAngle_eq_self_of_mem hChart))⟩

/-- The real angle chart used for the source joint density. -/
noncomputable def referenceAngleVolume : Measure ℝ :=
  volume.restrict (Ico (0 : ℝ) radianPeriod)

noncomputable def referenceAnglesVolume (N : ℕ) : Measure (Angles N) :=
  Measure.pi (fun _ => referenceAngleVolume)

theorem referenceAnglesVolume_eq_restrict_openBox (N : ℕ) :
    referenceAnglesVolume N = volume.restrict
      (univ.pi fun _ : Fin N => Ioo (0 : ℝ) (2 * Real.pi)) := by
  unfold referenceAnglesVolume referenceAngleVolume
  rw [volume_pi, Measure.restrict_pi_pi]
  congr 1
  funext j
  exact restrict_Ioo_eq_restrict_Ico.symm

private theorem measurePreserving_rotateZero_from_reference :
    MeasurePreserving (rotateAngle 0) referenceAngleVolume angleVolume := by
  have hRef : MeasurePreserving (fun x : ℝ => (x : AddCircle radianPeriod))
      referenceAngleVolume (volume : Measure (AddCircle radianPeriod)) := by
    unfold referenceAngleVolume
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk radianPeriod (0 : ℝ)
  have hRep : MeasurePreserving radianRepresentative volume angleVolume := by
    have hEq : angleVolume = volume.restrict (Ioc (-Real.pi) (-Real.pi + radianPeriod)) := by
      rw [chart_upperEndpoint, angleVolume, angleInterval, restrict_Ico_eq_restrict_Ioc]
    rw [hEq]
    exact (measurePreserving_subtype_coe (μa := volume) measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc radianPeriod)
  have hComp : rotateAngle 0 = radianRepresentative ∘ (fun x : ℝ => (x : AddCircle radianPeriod)) := by
    funext x
    simp [rotateAngle]
  rw [hComp]
  exact hRep.comp hRef

theorem measurePreserving_principalAngle :
    MeasurePreserving principalAngle referenceAngleVolume angleVolume := by
  have hRot := measurePreserving_rotateZero_from_reference
  have hEndpoint : ∀ᵐ y ∂angleVolume, y ≠ Real.pi := by
    rw [ae_iff]
    simp [angleVolume]
  refine ⟨measurable_principalAngle, ?_⟩
  have hSame : principalAngle =ᵐ[referenceAngleVolume] rotateAngle 0 := by
    filter_upwards [hRot.quasiMeasurePreserving.ae hEndpoint] with x hx
    exact (principalAngle_eq_ite x).trans (ite_eq_right hx)
  exact (Measure.map_congr hSame).trans hRot.map_eq

theorem measurePreserving_principalAngles (N : ℕ) :
    MeasurePreserving (fun (θ : Angles N) i => principalAngle (θ i))
      (referenceAnglesVolume N) (anglesVolume N) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_principalAngle)

private theorem measurePreserving_normalizedWeight {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} {F : α → γ} (hF : MeasurePreserving F μ ν)
    {W : γ → ℝ} (hW : Measurable W) :
    MeasurePreserving F
      (μ.withDensity (fun x => ENNReal.ofReal (W (F x) / ∫ y, W (F y) ∂μ)))
      (ν.withDensity (fun z => ENNReal.ofReal (W z / ∫ y, W y ∂ν))) := by
  have hZ : (∫ y, W (F y) ∂μ) = ∫ y, W y ∂ν := by
    rw [← integral_map hF.measurable.aemeasurable hW.aestronglyMeasurable, hF.map_eq]
  rw [hZ]
  let ρ (x : γ) := ENNReal.ofReal (W x / ∫ y, W y ∂ν)
  have hρ : Measurable ρ := (hW.div_const _).ennreal_ofReal
  exact ⟨hF.measurable, by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hF.measurable hA, withDensity_apply _ (hF.measurable hA),
      withDensity_apply _ hA]
    exact hF.setLIntegral_comp_preimage hA hρ⟩

/-- Change representatives of the circular ensemble from [0, 2π) to the
principal chart. The source normalizing integral is built into its law. -/
theorem measurePreserving_principalCircularLaw {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    MeasurePreserving (fun (θ : Angles N) i => principalAngle (θ i))
      ((referenceAnglesVolume N).withDensity
        (fun θ => ENNReal.ofReal (circularWeight β θ /
          ∫ η, circularWeight β η ∂referenceAnglesVolume N)))
      (circularLaw β N) := by
  have hWeight (θ : Angles N) :
      circularWeight β (fun i => principalAngle (θ i)) = circularWeight β θ := by
    simp only [circularWeight, unitPoint_principalAngle]
  simpa only [hWeight, circularLaw, circularZ] using
    measurePreserving_normalizedWeight (measurePreserving_principalAngles N)
      (continuous_circularWeight hβ N).measurable

/-- The analogous change of representatives for the finite circular Jacobi law. -/
theorem measurePreserving_principalJacobiLaw {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    MeasurePreserving (fun (θ : Angles N) i => principalAngle (θ i))
      ((referenceAnglesVolume N).withDensity
        (fun θ => ENNReal.ofReal (jacobiWeight β δ θ /
          ∫ η, jacobiWeight β δ η ∂referenceAnglesVolume N)))
      (jacobiLaw β δ N) := by
  have hWeight (θ : Angles N) :
      jacobiWeight β δ (fun i => principalAngle (θ i)) = jacobiWeight β δ θ := by
    simp only [jacobiWeight, circularWeight, characteristic, unitPoint_neg,
      unitPoint_principalAngle]
  simpa only [hWeight, jacobiLaw, jacobiZ] using
    measurePreserving_normalizedWeight (measurePreserving_principalAngles N)
      (continuous_jacobiWeight hβ hδ N).measurable

private theorem measurable_pushforward_principalAngle :
    Measurable (fun μ : Measure ℝ => μ.map principalAngle) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [Measure.map_apply measurable_principalAngle hA]
  exact Measure.measurable_coe (measurable_principalAngle hA)

private theorem map_angleCountingMeasure_principalAngle {N : ℕ} (θ : Angles N) :
    (angleCountingMeasure θ).map principalAngle =
      angleCountingMeasure (fun i => principalAngle (θ i)) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_principalAngle hA,
    angleCountingMeasure_apply θ (measurable_principalAngle hA), angleCountingMeasure_apply _ hA]
  apply Finset.sum_congr rfl
  intro i _
  have hMem : θ i ∈ principalAngle ⁻¹' A ↔ principalAngle (θ i) ∈ A := Iff.rfl
  by_cases h : principalAngle (θ i) ∈ A
  · rw [Set.indicator_of_mem (hMem.mpr h), Set.indicator_of_mem h, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun hm => h (hMem.mp hm)), Set.indicator_of_notMem h]

/-- A source law for unlabelled points in [0, 2π) gives the exact sorted
principal-chart law after taking representatives and order statistics. -/
theorem measurePreserving_principalSorted_of_countingLaw {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {μ₀ μ₁ : Measure (Angles N)} {X : Ω → Measure ℝ}
    (hX : MeasurePreserving X ν (μ₀.map (angleCountingMeasure (N := N))))
    (hChart : MeasurePreserving (fun (θ : Angles N) i => principalAngle (θ i)) μ₀ μ₁) :
    MeasurePreserving (fun ω => anglesFromCountingMeasure N ((X ω).map principalAngle))
      ν (μ₁.map (sortAngles (N := N))) := by
  let F (μ : Measure ℝ) := μ.map principalAngle
  have hF : Measurable F := measurable_pushforward_principalAngle
  have hCount := measurable_angleCountingMeasure N
  have hChartCount : MeasurePreserving (F ∘ X) ν (μ₁.map (angleCountingMeasure (N := N))) := by
    refine ⟨hF.comp hX.measurable, ?_⟩
    rw [← Measure.map_map hF hX.measurable, hX.map_eq, Measure.map_map hF hCount,
      ← hChart.map_eq, Measure.map_map hCount hChart.measurable]
    exact Measure.map_congr (Eventually.of_forall map_angleCountingMeasure_principalAngle)
  exact measurePreserving_anglesFromCountingMeasure hChartCount

/-- Construct the project's labelled local spectral coupling from indexed
operator spectra and the source law of the unlabelled angle measures. -/
theorem sineSpectralCoupling_of_referenceUnlabelledAngles {β : ℝ} {S : PhaseModel}
    [IsProbabilityMeasure S.law] (hβ : 0 ≤ β) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {phaseSample : Ω → S.Sample} (hPhase : MeasurePreserving phaseSample ν S.law)
    {θ : (N : ℕ) → Ω → Angles N} {limitIndex : Ω → ℤ → ℝ} {finiteIndex : ℕ → Ω → ℤ → ℝ}
    (hCountLaw : ∀ N, 0 < N → MeasurePreserving (fun ω => angleCountingMeasure (θ N ω)) ν
      (((referenceAnglesVolume N).withDensity (fun η => ENNReal.ofReal (circularWeight β η /
        ∫ ξ, circularWeight β ξ ∂referenceAnglesVolume N))).map angleCountingMeasure))
    (hLimit : ∀ᵐ ω ∂ν, StrictMono (limitIndex ω) ∧
      (∀ x : ℝ, ∃ k : ℤ, limitIndex ω k < x) ∧
      (∀ x : ℝ, ∃ k : ℤ, x < limitIndex ω k) ∧
      Set.range (limitIndex ω) = phasePoints S (phaseSample ω))
    (hFinite : ∀ᵐ ω ∂ν, ∀ N : ℕ, 0 < N → StrictMono (finiteIndex N ω) ∧
      Function.Injective (fun i => unitPoint (θ N ω i)) ∧
      Set.range (finiteIndex N ω) =
        {x | ∃ (i : Fin N) (k : ℤ), x = (N : ℝ) * (θ N ω i + (k : ℝ) * radianPeriod)})
    (hConv : ∀ᵐ ω ∂ν, ∀ k : ℤ, Tendsto (fun N => finiteIndex N ω k) atTop (𝓝 (limitIndex ω k))) :
    Nonempty (SineSpectralCoupling β S) := by
  let principal (N : ℕ) (ω : Ω) (i : Fin N) := principalAngle (θ N ω i)
  let sorted (N : ℕ) (ω : Ω) := sortAngles (principal N ω)
  refine sineSpectralCoupling_of_indexed hβ {
    Sample := Ω
    space := inferInstance
    law := ν
    phaseSample := phaseSample
    phaseLaw := hPhase
    sortedAngles := sorted
    sortedLaw := ?_
    limitIndex := limitIndex
    finiteIndex := finiteIndex
    orderedSpectra := ?_
    spectrumSets := ?_
    indexConvergence := hConv }
  · intro N hN
    have hLaw := measurePreserving_principalSorted_of_countingLaw
      (hCountLaw N hN) (measurePreserving_principalCircularLaw hβ N)
    have hEq : (fun ω : Ω => anglesFromCountingMeasure N ((angleCountingMeasure (θ N ω)).map principalAngle))
        = sorted N := by
      funext ω
      rw [map_angleCountingMeasure_principalAngle, anglesFromCountingMeasure_angles]
    rwa [hEq] at hLaw
  · filter_upwards [hLimit, hFinite] with ω hL hF
    refine ⟨hL.1, hL.2.1, hL.2.2.1, (fun N hN => (hF N hN).1), ?_⟩
    intro N hN
    obtain ⟨σ, hσ⟩ := exists_sortAngles_comp_perm (principal N ω)
    change Function.Injective (sortAngles (principal N ω))
    rw [hσ]
    apply Function.Injective.comp _ σ.injective
    intro i j hEq
    apply (hF N hN).2.1
    change unitPoint (θ N ω i) = unitPoint (θ N ω j)
    rw [← unitPoint_principalAngle (θ N ω i), ← unitPoint_principalAngle (θ N ω j)]
    exact congrArg unitPoint hEq
  · filter_upwards [hLimit, hFinite] with ω hL hF
    refine ⟨hL.2.2.2, ?_⟩
    intro N hN
    obtain ⟨σ, hσ⟩ := exists_sortAngles_comp_perm (principal N ω)
    have hRange : Set.range (fun i => (N : ℝ) * sorted N ω i) =
        Set.range (fun i => (N : ℝ) * principal N ω i) := by
      change Set.range (fun i => (N : ℝ) * sortAngles (principal N ω) i) = _
      rw [hσ]
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨σ.symm i, by simp⟩
    exact hRange.trans ((range_scaledPrincipalAngles hN (θ N ω)).trans
      (congrArg (fun A : Set ℝ => A ∩ spatialInterval N) (hF N hN).2.2.symm))

end SineBetaMom

end
