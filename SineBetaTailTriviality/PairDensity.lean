module

public import SineBetaTailTriviality.ProofInputs
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import SineBetaMom.FiniteCorrelationBound
public import SineBetaMom.ReferenceMainResults
public import SineBetaMom.FiniteFactorial
public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.VagueIntervalCount
public import SineBetaDLR.DLRCircularLimit
public import SineBetaDLR.MainTheoremFiniteEnergy
public import SineBetaDLR.VagueCompactFamily
public import SineBetaDLR.DLRSimplicity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology CompactlySupported

namespace SineBetaTailTriviality

open SineBetaDLR OrbitalBetaRandomEntire

/-- A finite scalar Lebesgue domination is sufficient for the density formulation
of equation (3). This isolates the probabilistic circular-limit bridge. -/
theorem boundedTwoPointDensity_of_le_volume (P : PointProcess)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (M : ℝ≥0∞) (hM : M < ⊤)
    (hBound : meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ))) :
    BoundedTwoPointDensity P := by
  let μ := meanSimpleOrderedPairs P
  let ν : Measure (ℝ × ℝ) := volume
  have : SigmaFinite (M • ν) := by
    rw [← ENNReal.coe_toNNReal hM.ne]
    exact inferInstanceAs (SigmaFinite (M.toNNReal • ν))
  have : SigmaFinite μ := Measure.sigmaFinite_of_le (M • ν) hBound
  have hAC : μ ≪ ν := (Measure.absolutelyContinuous_of_le hBound).trans
    Measure.smul_absolutelyContinuous
  refine ⟨hSimple, μ.rnDeriv ν, M, Measure.measurable_rnDeriv _ _, hM, ?_,
    (Measure.withDensity_rnDeriv_eq μ ν hAC).symm⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv μ ν) fun s hs _ => ?_
  rw [setLIntegral_const]
  exact (Measure.setLIntegral_rnDeriv_le s).trans (hBound s)

                                                                             
                                                                       
theorem BoundedTwoPointDensity.exists_le_volume {P : PointProcess}
    (h : BoundedTwoPointDensity P) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧
      meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨_, ρ, M, _, hM, hρ, hEq⟩ := h
  refine ⟨M, hM, ?_⟩
  rw [hEq, ← withDensity_const]
  exact withDensity_mono hρ

/-- The moment library's checked finite bound yields a uniform domination of
raw circular factorial measures, before the intensity-one dilation. -/
theorem finiteFactorialMeasure_le_volume {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N : ℕ, m < N →
      SineBetaMom.finiteFactorialMeasure β N m ≤ C • (volume : Measure (Fin m → ℝ)) := by
  obtain ⟨C, _, hC⟩ :=
    SineBetaMom.finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11
      SineBetaMom.prove_lemma2_6 SineBetaMom.prove_theorem2_11 β m hβ hm
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun N hN => ?_⟩
  rw [SineBetaMom.finiteFactorialMeasure_eq_withDensity hβ.le (by omega) hN.le,
    ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hC N hN x))

/-- The two checked libraries use the same angular probability measure. -/
theorem labelledCircularLaw_eq_momentCircularLaw {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    labelledCircularLaw β N = SineBetaMom.circularLaw β N := by
  let c : ℝ≥0∞ := (volume (Ico (-Real.pi) Real.pi))⁻¹
  let w : (Fin N → ℝ) → ℝ≥0∞ := fun θ =>
    ENNReal.ofReal (SineBetaMom.circularWeight β θ)
  have hw : Measurable w := (SineBetaMom.continuous_circularWeight hβ.le N).measurable.ennreal_ofReal
  have : IsProbabilityMeasure (uniformOn (Ico (-Real.pi) Real.pi)) :=
    uniformOn_probability circularAngleWindow
  have hRef : independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)) =
      c ^ N • SineBetaMom.anglesVolume N := by
    unfold independentCoordinates
    apply Measure.pi_eq fun s hs => ?_
    simp only [Measure.smul_apply, smul_eq_mul, SineBetaMom.anglesVolume,
      Measure.pi_pi, uniformOn, c, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, SineBetaMom.angleVolume, SineBetaMom.angleInterval]
  have hc : c ≠ 0 := by
    dsimp [c]
    exact ENNReal.inv_ne_zero.mpr (ne_of_lt (Metric.isBounded_Ico _ _).measure_lt_top)
  have hcTop : c ≠ ⊤ := by
    dsimp [c]
    apply ENNReal.inv_ne_top.mpr
    rw [Real.volume_Ico, ENNReal.ofReal_ne_zero_iff]
    linarith [Real.pi_pos]
  have hWeight : labelledCircularWeight β = w := rfl
  have hZ : ∫⁻ θ, w θ ∂SineBetaMom.anglesVolume N =
      ENNReal.ofReal (SineBetaMom.circularZ β N) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · exact SineBetaMom.integrable_anglesVolume_of_continuous
        (SineBetaMom.continuous_circularWeight hβ.le N)
    · exact ae_of_all _ (SineBetaMom.circularWeight_nonneg β)
  rw [labelledCircularLaw, hWeight, hRef, lintegral_smul_measure, hZ,
    withDensity_smul_measure, smul_smul, smul_eq_mul, ENNReal.mul_inv (Or.inl (pow_ne_zero N hc))
      (Or.inl (ENNReal.pow_ne_top hcTop)), mul_right_comm,
    ENNReal.inv_mul_cancel (pow_ne_zero N hc) (ENNReal.pow_ne_top hcTop), one_mul]
  unfold SineBetaMom.circularLaw
  rw [← withDensity_smul _ hw]
  congr 1
  funext θ
  change (ENNReal.ofReal (SineBetaMom.circularZ β N))⁻¹ *
    ENNReal.ofReal (SineBetaMom.circularWeight β θ) = _
  rw [ENNReal.ofReal_div_of_pos (SineBetaMom.circularZ_pos hβ.le N)]
  exact mul_comm _ _

private noncomputable def twoEmbeddingEquiv (N : ℕ) :
    (Fin 2 ↪ Fin N) ≃ {p : Fin N × Fin N // p.1 ≠ p.2} where
  toFun e := ⟨(e 0, e 1), fun h => (by simpa using e.injective h : False)⟩
  invFun p := ⟨![p.1.1, p.1.2], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p.property, Ne.symm p.property]⟩
  left_inv e := by ext i; fin_cases i <;> rfl
  right_inv p := by rfl

private theorem sum_two_embeddings {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin N × Fin N → M) :
    (∑ e : Fin 2 ↪ Fin N, f (e 0, e 1)) =
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then f (i,j) else 0 := by
  classical
  rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N => if p.1 ≠ p.2 then f p else 0)]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun p : Fin N × Fin N => p.1 ≠ p.2) _ (by simp) f]
  exact (twoEmbeddingEquiv N).sum_comp (fun p => f p.1)

open MeasureTheory Set
open scoped ENNReal

theorem orderedPairMeasure_ofTuple_le {N : ℕ} (u : Fin N → ℝ) :
    ((SineBetaDLR.Configuration.ofTuple u).measure.prod
      (SineBetaDLR.Configuration.ofTuple u).measure).restrict
        {z : ℝ × ℝ | z.1 ≠ z.2} ≤
      ∑ e : Fin 2 ↪ Fin N, Measure.dirac (u (e 0), u (e 1)) := by
  classical
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA]
  change ((∑ i, Measure.dirac (u i)).prod (∑ i, Measure.dirac (u i)))
    (A ∩ {z : ℝ × ℝ | z.1 ≠ z.2}) ≤ _
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum]
  have hAD : MeasurableSet (A ∩ {z : ℝ × ℝ | z.1 ≠ z.2}) :=
    hA.inter (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.sum_apply _ hAD, Measure.sum_apply _ hA]
  simp only [tsum_fintype, Measure.dirac_prod_dirac]
  rw [sum_two_embeddings (fun p => Measure.dirac (u p.1, u p.2) A)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · simp only [ite_eq_left hij]
    exact measure_mono inter_subset_left

noncomputable def pairNormalizationMap (x : Fin 2 → ℝ) : ℝ × ℝ :=
  (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi))

theorem measurable_pairNormalizationMap : Measurable pairNormalizationMap := by
  exact ((measurable_pi_apply 0).div_const _).prodMk ((measurable_pi_apply 1).div_const _)

theorem map_volume_pairNormalizationMap :
    (volume : Measure (Fin 2 → ℝ)).map pairNormalizationMap =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) • (volume : Measure (ℝ × ℝ)) := by
  let r : ℝ := (2 * Real.pi)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (by positivity)
  have hf : pairNormalizationMap =
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ∘ (r • ·) := by
    funext x
    simp [pairNormalizationMap, MeasurableEquiv.finTwoArrow, r, div_eq_mul_inv, mul_comm]
  rw [hf, ← Measure.map_map MeasurableEquiv.finTwoArrow.measurable (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul _ MeasurableEquiv.finTwoArrow.measurable.aemeasurable,
    (volume_preserving_finTwoArrow ℝ).map_eq]
  congr 2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, r, ← inv_pow, inv_inv,
    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 2)]

theorem measurable_orderedPairMeasure :
    Measurable (fun γ : Configuration =>
      (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) := by
  let κ := (countingKernel.prod countingKernel).restrict
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  convert κ.measurable using 1
  funext γ
  rw [ProbabilityTheory.Kernel.restrict_apply, ProbabilityTheory.Kernel.prod_apply]
  rfl


theorem finite_meanOrderedPairs_le (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    (circularConfigurationLaw β N).bind (fun γ =>
      (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) ≤
      (SineBetaMom.finiteFactorialMeasure β N 2).map pairNormalizationMap := by
  let T : (Fin N → ℝ) → Configuration := fun θ =>
    Configuration.ofTuple (fun i => (N : ℝ) / (2 * Real.pi) * θ i)
  have hT : Measurable T := (Configuration.measurable_ofTuple N).comp
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_mul _)
  have hg (e : Fin 2 ↪ Fin N) : Measurable (fun θ : Fin N → ℝ =>
      ((N : ℝ) / (2 * Real.pi) * θ (e 0), (N : ℝ) / (2 * Real.pi) * θ (e 1))) := by
    exact ((measurable_pi_apply _).const_mul _).prodMk ((measurable_pi_apply _).const_mul _)
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.bind_apply hA measurable_orderedPairMeasure.aemeasurable,
    circularConfigurationLaw, labelledCircularLaw_eq_momentCircularLaw hβ N]
  change (∫⁻ γ, (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2} A
    ∂(SineBetaMom.circularLaw β N).map T) ≤ _
  have hEval : Measurable (fun γ : Configuration =>
      ((γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) A) :=
    (Measure.measurable_coe hA).comp measurable_orderedPairMeasure
  rw [lintegral_map hEval hT]
  calc
    _ ≤ ∫⁻ θ, (∑ e : Fin 2 ↪ Fin N,
        Measure.dirac ((N : ℝ) / (2 * Real.pi) * θ (e 0),
          (N : ℝ) / (2 * Real.pi) * θ (e 1))) A ∂SineBetaMom.circularLaw β N := by
      apply lintegral_mono
      intro θ
      exact orderedPairMeasure_ofTuple_le (fun i => (N : ℝ) / (2 * Real.pi) * θ i) A
    _ = _ := by
      simp only [Measure.finsetSum_apply]
      have hgd (e : Fin 2 ↪ Fin N) : Measurable (fun θ : Fin N → ℝ =>
          Measure.dirac ((N : ℝ) / (2 * Real.pi) * θ (e 0),
            (N : ℝ) / (2 * Real.pi) * θ (e 1)) A) :=
        (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (hg e))
      rw [lintegral_finsetSum _ (fun e _ => hgd e)]
      rw [SineBetaMom.finiteFactorialMeasure, Measure.map_finset_sum'
        measurable_pairNormalizationMap.aemeasurable]
      rw [Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro e _
      have hm : Measurable (fun θ : Fin N → ℝ => fun i : Fin 2 =>
          (N : ℝ) * θ (e i)) := measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply _).const_mul _
      rw [Measure.map_map measurable_pairNormalizationMap hm]
      have heq : (pairNormalizationMap ∘ fun θ : Fin N → ℝ => fun i : Fin 2 =>
          (N : ℝ) * θ (e i)) = fun θ =>
          ((N : ℝ) / (2 * Real.pi) * θ (e 0), (N : ℝ) / (2 * Real.pi) * θ (e 1)) := by
        funext θ
        simp only [Function.comp_apply, pairNormalizationMap]
        congr 1 <;> ring
      rw [heq, ← Measure.bind_dirac_eq_map _ (hg e)]
      exact (Measure.bind_apply hA (show Measurable (fun θ : Fin N → ℝ =>
        Measure.dirac ((N : ℝ) / (2 * Real.pi) * θ (e 0),
          (N : ℝ) / (2 * Real.pi) * θ (e 1))) from
            Measure.measurable_dirac.comp (hg e)).aemeasurable).symm

theorem circular_meanOrderedPairs_uniform_le_volume {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ N : ℕ, 2 < N →
      (circularConfigurationLaw β N).bind (fun γ =>
        (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) ≤
          C • (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨C, hC, hBound⟩ := finiteFactorialMeasure_le_volume hβ (m := 2) (by decide)
  refine ⟨C * ENNReal.ofReal ((2 * Real.pi) ^ 2),
    ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top, fun N hN => ?_⟩
  apply (finite_meanOrderedPairs_le β hβ N).trans
  have hh := Measure.map_mono (hBound N hN) measurable_pairNormalizationMap
  rwa [Measure.map_smul _ measurable_pairNormalizationMap.aemeasurable,
    map_volume_pairNormalizationMap, smul_smul] at hh

theorem orderedPairMeasure_rectangle (γ : Configuration) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hDisj : Disjoint A B) :
    ((γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) (A ×ˢ B) =
      γ.measure A * γ.measure B := by
  have hSub : A ×ˢ B ⊆ {z : ℝ × ℝ | z.1 ≠ z.2} := by
    intro z hz heq
    exact Set.disjoint_left.mp hDisj hz.1 (heq ▸ hz.2)
  rw [Measure.restrict_apply (hA.prod hB), inter_eq_left.mpr hSub, Measure.prod_prod]


noncomputable local instance pairDensityVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

theorem pair_rectangle_bound_of_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P : PointProcess} (hI : UnitIntensity P)
    {X : ℕ → Ω → Configuration} {Y : Ω → Configuration}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hYLaw : μ.map Y = (P : Measure Configuration))
    (hConv : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {C : ℝ≥0∞}
    (hBound : ∀ᶠ n : ℕ in atTop,
      (μ.map (X n)).bind (fun γ =>
        (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) ≤
          C • (volume : Measure (ℝ × ℝ)))
    (a b c d : ℝ) (hDisj : Disjoint (Icc a b) (Icc c d)) :
    meanSimpleOrderedPairs P (Icc a b ×ˢ Icc c d) ≤
      C * volume (Icc a b ×ˢ Icc c d) := by
  let A := Icc a b ×ˢ Icc c d
  let f : Configuration → ℝ≥0∞ := fun γ =>
    γ.measure (Icc a b) * γ.measure (Icc c d)
  have hf : Measurable f :=
    (Configuration.measurable_apply measurableSet_Icc).mul
      (Configuration.measurable_apply measurableSet_Icc)
  have hEnds (x : ℝ) : ∀ᵐ ω ∂μ, (Y ω).measure {x} = 0 := by
    have hh := ae_measure_singleton_eq_zero hI x
    rw [← hYLaw] at hh
    exact ae_of_ae_map hY.aemeasurable hh
  have he : (fun ω => f (Y ω)) =ᵐ[μ] fun ω => liminf (fun n => f (X n ω)) atTop := by
    filter_upwards [hConv, hEnds a, hEnds b, hEnds c, hEnds d]
      with ω hω h₁ h₂ h₃ h₄
    have ha := Configuration.eventually_count_Icc_eq hω h₁ h₂
    have hb := Configuration.eventually_count_Icc_eq hω h₃ h₄
    have hEq : (fun n => f (X n ω)) =ᶠ[atTop] fun _ => f (Y ω) := by
      filter_upwards [ha, hb] with n hn hn'
      dsimp [f]
      rw [(X n ω).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
        (X n ω).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hn, hn',
        ← (Y ω).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
        ← (Y ω).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact (tendsto_const_nhds.congr' hEq.symm).liminf_eq.symm
  rw [meanSimpleOrderedPairs, Measure.bind_apply (measurableSet_Icc.prod measurableSet_Icc)
    measurable_orderedPairMeasure.aemeasurable]
  simp_rw [orderedPairMeasure_rectangle _ measurableSet_Icc measurableSet_Icc hDisj]
  change (∫⁻ γ, f γ ∂(P : Measure Configuration)) ≤ _
  rw [← hYLaw, lintegral_map hf hY, lintegral_congr_ae he]
  apply (lintegral_liminf_le (fun n => hf.comp (hX n))).trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards [hBound] with n hn
  have hh := hn A
  rw [Measure.bind_apply (measurableSet_Icc.prod measurableSet_Icc)
    measurable_orderedPairMeasure.aemeasurable, Measure.smul_apply] at hh
  simp_rw [orderedPairMeasure_rectangle _ measurableSet_Icc measurableSet_Icc hDisj] at hh
  rwa [lintegral_map hf (hX n)] at hh

theorem sineBeta_pair_rectangle_bound (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a b c d : ℝ,
      Disjoint (Icc a b) (Icc c d) →
      meanSimpleOrderedPairs (sineBetaLaw β hβ) (Icc a b ×ˢ Icc c d) ≤
        C * volume (Icc a b ×ˢ Icc c d) := by
  obtain ⟨C, hC, hBound⟩ := circular_meanOrderedPairs_uniform_le_volume hβ
  refine ⟨C, hC, fun a b c d hDisj => ?_⟩
  apply pair_rectangle_bound_of_coupling
    (nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter : Measure OV.InterlacingArray)
    ((isSineBeta_nativeHuaPickrell β hβ).unitIntensity hβ)
    measurable_nativeHuaPickrellCayleyRow measurable_nativeHuaPickrellCayleyBoundary rfl
    (nativeHuaPickrellCayleyRow_ae_tendsto β hβ) ?_ a b c d hDisj
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with n hn
  rw [nativeHuaPickrellCayleyRow_law β hβ n]
  exact hBound n hn

/-- Product counting measures converge against continuous compact plane tests
whenever the underlying configurations converge vaguely. -/
theorem tendsto_product_counting_integral
    {ι : Type*} {l : Filter ι} {γs : ι → Configuration} {γ : Configuration}
    (h : Tendsto γs l (𝓝 γ)) (f : C_c(ℝ × ℝ, ℝ)) :
    Tendsto (fun i => ∫ x, ∫ y, f (x,y) ∂(γs i).measure ∂(γs i).measure) l
      (𝓝 (∫ x, ∫ y, f (x,y) ∂γ.measure ∂γ.measure)) := by
  let K₁ := Prod.fst '' tsupport f
  let K₂ := Prod.snd '' tsupport f
  have hK₁ : IsCompact K₁ := f.hasCompactSupport.image continuous_fst
  have hK₂ : IsCompact K₂ := f.hasCompactSupport.image continuous_snd
  have hZero₁ (x y : ℝ) (hx : x ∉ K₁) : f (x,y) = 0 := by
    by_contra hn
    exact hx ⟨(x,y), subset_tsupport f hn, rfl⟩
  have hZero₂ (x y : ℝ) (hy : y ∉ K₂) : f (x,y) = 0 := by
    by_contra hn
    exact hy ⟨(x,y), subset_tsupport f hn, rfl⟩
  let G : Configuration → ℝ → ℝ := fun ζ x => ∫ y, f (x,y) ∂ζ.measure
  have hGc : Continuous (fun p : Configuration × ℝ => G p.1 p.2) :=
    Configuration.continuous_integral_compact_family f.continuous hK₂ hZero₂
  have hGc' (ζ : Configuration) : Continuous (G ζ) :=
    hGc.comp (continuous_const.prodMk continuous_id)
  have hGs (ζ : Configuration) : HasCompactSupport (G ζ) := by
    apply HasCompactSupport.of_support_subset_isCompact hK₁
    intro x hx
    by_contra hn
    exact hx (by dsimp [G]; simp only [hZero₁ x _ hn, integral_zero])
  have hGi (ζ : Configuration) : Integrable (G ζ) ζ.measure :=
    (hGc' ζ).integrable_of_hasCompactSupport (hGs ζ)
  obtain ⟨χ, hχK, hχS, _, hχB⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK₁ isOpen_univ (subset_univ K₁)
  have hχ1 {x : ℝ} (hx : x ∈ K₁) : χ x = 1 := by simpa using hχK hx
  let M := ∫ x, χ x ∂γ.measure
  have hM : 0 ≤ M := integral_nonneg fun x => (hχB x).1
  have hMass : Tendsto (fun i => ∫ x, χ x ∂(γs i).measure) l (𝓝 M) :=
    (Configuration.continuous_integral_test χ χ.continuous hχS).tendsto γ |>.comp h
  have hFixed : Tendsto (fun i => ∫ x, G γ x ∂(γs i).measure) l
      (𝓝 (∫ x, G γ x ∂γ.measure)) :=
    (Configuration.continuous_integral_test (G γ) (hGc' γ) (hGs γ)).tendsto γ |>.comp h
  have hUniform := Configuration.tendstoUniformlyOn_integral_compact_family h
    f.continuous hK₂ hK₁ hZero₂
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ * (M + 1) = ε / 2 := by dsimp [δ]; field_simp
  have hMass' := hMass.eventually (Iio_mem_nhds (lt_add_one M))
  have hFixed' := Metric.tendsto_nhds.mp hFixed (ε/2) (half_pos hε)
  have hUniform' := (Metric.tendstoUniformlyOn_iff.mp hUniform) δ hδ
  filter_upwards [hMass', hFixed', hUniform'] with i hiM hiF hiU
  have hDiff (x : ℝ) : ‖G (γs i) x - G γ x‖ ≤ δ * χ x := by
    by_cases hx : x ∈ K₁
    · rw [hχ1 hx, mul_one]
      have hh : ‖G (γs i) x - G γ x‖ < δ := by
        simpa [G, Real.dist_eq, Real.norm_eq_abs, abs_sub_comm] using hiU x hx
      exact hh.le
    · have hZ (ζ : Configuration) : G ζ x = 0 := by dsimp [G]; simp [hZero₁ x _ hx]
      rw [hZ, hZ, sub_self, norm_zero]
      exact mul_nonneg hδ.le (hχB x).1
  have hErr : ‖(∫ x, G (γs i) x ∂(γs i).measure) -
      (∫ x, G γ x ∂(γs i).measure)‖ ≤ δ * (∫ x, χ x ∂(γs i).measure) := by
    rw [← integral_sub (hGi _) ((hGc' γ).integrable_of_hasCompactSupport (hGs γ))]
    calc
      _ ≤ ∫ x, ‖G (γs i) x - G γ x‖ ∂(γs i).measure := norm_integral_le_integral_norm _
      _ ≤ ∫ x, δ * χ x ∂(γs i).measure := integral_mono
        ((hGi _).sub ((hGc' γ).integrable_of_hasCompactSupport (hGs γ))).norm
        ((χ.continuous.integrable_of_hasCompactSupport hχS).const_mul δ) hDiff
      _ = _ := integral_const_mul _ _
  have hSmall := hErr.trans_lt ((mul_lt_mul_of_pos_left hiM hδ).trans_eq hδε)
  have hTri := dist_triangle (∫ x, G (γs i) x ∂(γs i).measure)
    (∫ x, G γ x ∂(γs i).measure) (∫ x, G γ x ∂γ.measure)
  change dist (∫ x, G (γs i) x ∂(γs i).measure) (∫ x, G γ x ∂γ.measure) < ε
  rw [← dist_eq_norm] at hSmall
  linarith

noncomputable def orderedPairTest (f : C_c(ℝ × ℝ, ℝ)) (γ : Configuration) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (f z) ∂(γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}

theorem measurable_orderedPairTest (f : C_c(ℝ × ℝ, ℝ)) : Measurable (orderedPairTest f) :=
  (Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
    measurable_orderedPairMeasure

theorem orderedPairTest_eq_ofReal (f : C_c(ℝ × ℝ, ℝ)) (hf : ∀ z, 0 ≤ f z)
    (hDiag : ∀ x : ℝ, f (x,x) = 0) (γ : Configuration) :
    orderedPairTest f γ = ENNReal.ofReal
      (∫ x, ∫ y, f (x,y) ∂γ.measure ∂γ.measure) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hi : Integrable f (γ.measure.prod γ.measure) := f.integrable
  have he : {z : ℝ × ℝ | z.1 ≠ z.2}.indicator (fun z => ENNReal.ofReal (f z)) =
      fun z => ENNReal.ofReal (f z) := by
    funext z
    by_cases hz : z.1 ≠ z.2
    · simp [hz]
    · simp only [not_not] at hz
      have hez : z = (z.1, z.1) := Prod.ext rfl hz.symm
      rw [hez]
      simp [hDiag]
  rw [orderedPairTest, ← lintegral_indicator hm, he,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf), integral_prod _ hi]

theorem orderedPairTest_tendsto
    {ι : Type*} {l : Filter ι} {γs : ι → Configuration} {γ : Configuration}
    (h : Tendsto γs l (𝓝 γ)) (f : C_c(ℝ × ℝ, ℝ)) (hf : ∀ z, 0 ≤ f z)
    (hDiag : ∀ x : ℝ, f (x,x) = 0) :
    Tendsto (fun i => orderedPairTest f (γs i)) l (𝓝 (orderedPairTest f γ)) := by
  simp_rw [orderedPairTest_eq_ofReal f hf hDiag]
  exact ENNReal.continuous_ofReal.tendsto _ |>.comp (tendsto_product_counting_integral h f)


theorem meanPairs_test_le_of_coupling
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {P : PointProcess} {X : ℕ → Ω → Configuration} {Y : Ω → Configuration}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hYLaw : μ.map Y = (P : Measure Configuration))
    (hConv : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {C : ℝ≥0∞}
    (hBound : ∀ᶠ n : ℕ in atTop,
      (μ.map (X n)).bind (fun γ =>
        (γ.measure.prod γ.measure).restrict {z : ℝ × ℝ | z.1 ≠ z.2}) ≤
          C • (volume : Measure (ℝ × ℝ)))
    (f : C_c(ℝ × ℝ, ℝ)) (hf : ∀ z, 0 ≤ f z) (hDiag : ∀ x : ℝ, f (x,x) = 0) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂meanSimpleOrderedPairs P) ≤
      C * ∫⁻ z, ENNReal.ofReal (f z) ∂volume := by
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := f.continuous.measurable.ennreal_ofReal
  have he : (fun ω => orderedPairTest f (Y ω)) =ᵐ[μ]
      fun ω => liminf (fun n => orderedPairTest f (X n ω)) atTop := by
    filter_upwards [hConv] with ω hω
    exact (orderedPairTest_tendsto hω f hf hDiag).liminf_eq.symm
  rw [meanSimpleOrderedPairs, Measure.lintegral_bind measurable_orderedPairMeasure.aemeasurable
    hfm.aemeasurable]
  change (∫⁻ γ, orderedPairTest f γ ∂(P : Measure Configuration)) ≤ _
  rw [← hYLaw, lintegral_map (measurable_orderedPairTest f) hY, lintegral_congr_ae he]
  apply (lintegral_liminf_le (fun n => (measurable_orderedPairTest f).comp (hX n))).trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards [hBound] with n hn
  have hh := lintegral_mono' hn (le_refl (fun z => ENNReal.ofReal (f z)))
  rw [Measure.lintegral_bind measurable_orderedPairMeasure.aemeasurable hfm.aemeasurable,
    lintegral_smul_measure] at hh
  change (∫⁻ γ, orderedPairTest f γ ∂μ.map (X n)) ≤ _ at hh
  rwa [lintegral_map (measurable_orderedPairTest f) (hX n)] at hh

theorem sineBeta_pair_compactTest_bound (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : C_c(ℝ × ℝ, ℝ),
      (∀ z, 0 ≤ f z) → (∀ x : ℝ, f (x,x) = 0) →
      (∫⁻ z, ENNReal.ofReal (f z) ∂meanSimpleOrderedPairs (sineBetaLaw β hβ)) ≤
        C * ∫⁻ z, ENNReal.ofReal (f z) ∂volume := by
  obtain ⟨C, hC, hBound⟩ := circular_meanOrderedPairs_uniform_le_volume hβ
  refine ⟨C, hC, fun f hf hDiag => ?_⟩
  apply meanPairs_test_le_of_coupling
    (nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter : Measure OV.InterlacingArray)
    measurable_nativeHuaPickrellCayleyRow measurable_nativeHuaPickrellCayleyBoundary rfl
    (nativeHuaPickrellCayleyRow_ae_tendsto β hβ) ?_ f hf hDiag
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with n hn
  rw [nativeHuaPickrellCayleyRow_law β hβ n]
  exact hBound n hn

theorem pair_compact_offDiagonal_le_of_test
    (μ ν : Measure (ℝ × ℝ)) [ν.OuterRegular]
    (hTest : ∀ f : C_c(ℝ × ℝ, ℝ), (∀ z, 0 ≤ f z) →
      (∀ x : ℝ, f (x,x) = 0) →
      (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂ν)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKD : K ⊆ {z : ℝ × ℝ | z.1 ≠ z.2}) :
    μ K ≤ ν K := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hν => ?_
  obtain ⟨U, hKU, hU, hνU⟩ := exists_isOpen_le_add K ν (ENNReal.coe_pos.mpr hε).ne'
  have hD : IsOpen {z : ℝ × ℝ | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  obtain ⟨g, hgK, hgS, hgU, hgB⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK (hU.inter hD)
      (subset_inter hKU hKD)
  let f : C_c(ℝ × ℝ, ℝ) := ⟨g, hgS⟩
  have hf0 : ∀ z, 0 ≤ f z := fun z => (hgB z).1
  have hfDiag : ∀ x : ℝ, f (x,x) = 0 := by
    intro x
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact (hgU hx).2 rfl
  have hKf : K.indicator (fun _ => (1 : ℝ≥0∞)) ≤ fun z => ENNReal.ofReal (f z) := by
    intro z
    by_cases hz : z ∈ K
    · simp [hz, show f z = 1 from hgK hz]
    · simp [hz]
  have hfU : (fun z => ENNReal.ofReal (f z)) ≤ U.indicator (fun _ => (1 : ℝ≥0∞)) := by
    intro z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      exact ENNReal.ofReal_le_one.mpr (hgB z).2
    · have hgz : f z = 0 := image_eq_zero_of_notMem_tsupport fun hs => hz (hgU hs).1
      simp [hgz, hz]
  calc
    μ K = ∫⁻ z, K.indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by simp [lintegral_indicator hK.measurableSet]
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂μ := lintegral_mono hKf
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂ν := hTest f hf0 hfDiag
    _ ≤ ∫⁻ z, U.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν := lintegral_mono hfU
    _ = ν U := by simp [lintegral_indicator hU.measurableSet]
    _ ≤ ν K + ε := hνU



theorem pair_measure_le_of_offDiagonal_test
    (μ ν : Measure (ℝ × ℝ)) [ν.OuterRegular] [IsFiniteMeasureOnCompacts ν]
    (hOff : μ {z : ℝ × ℝ | z.1 ≠ z.2}ᶜ = 0)
    (hTest : ∀ f : C_c(ℝ × ℝ, ℝ), (∀ z, 0 ≤ f z) →
      (∀ x : ℝ, f (x,x) = 0) →
      (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂ν) :
    μ ≤ ν := by
  have hCompact (K : Set (ℝ × ℝ)) (hK : IsCompact K) : μ K ≤ ν K := by
    let Kₙ : ℕ → Set (ℝ × ℝ) := fun n => K ∩ {z | 1 / ((n : ℝ) + 1) ≤ |z.1-z.2|}
    have hKn (n : ℕ) : IsCompact (Kₙ n) := hK.inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
    have hKnD (n : ℕ) : Kₙ n ⊆ {z : ℝ × ℝ | z.1 ≠ z.2} := by
      intro z hz heq
      have hh : 1 / ((n : ℝ)+1) ≤ |z.1-z.2| := hz.2
      rw [heq, sub_self, abs_zero] at hh
      exact (by positivity : 0 < 1 / ((n : ℝ)+1)).not_ge hh
    have hMono : Monotone Kₙ := by
      intro i j hij z hz
      refine ⟨hz.1, ?_⟩
      change 1 / ((j : ℝ)+1) ≤ |z.1-z.2|
      apply le_trans _ (show 1 / ((i : ℝ)+1) ≤ |z.1-z.2| from hz.2)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    have hUnion : (⋃ n, Kₙ n) = K ∩ {z : ℝ × ℝ | z.1 ≠ z.2} := by
      ext z
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := mem_iUnion.mp hz
        exact ⟨hn.1, hKnD n hn⟩
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hz.2))
        exact mem_iUnion.mpr ⟨n, hz.1, hn.le⟩
    have hLimit := tendsto_measure_iUnion_atTop (μ := μ) hMono
    rw [hUnion, measure_inter_conull hOff] at hLimit
    apply le_of_tendsto hLimit
    exact Eventually.of_forall fun n =>
      (pair_compact_offDiagonal_le_of_test μ ν hTest (hKn n) (hKnD n)).trans
        (measure_mono inter_subset_left)
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => (hCompact K hK).trans_lt hK.measure_lt_top⟩
  have : μ.Regular := inferInstance
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isCompact μ]
  exact iSup_le fun K => iSup_le fun hKA => iSup_le fun hK =>
    (hCompact K hK).trans (measure_mono hKA)


theorem meanSimpleOrderedPairs_offDiagonal (P : PointProcess) :
    meanSimpleOrderedPairs P {z : ℝ × ℝ | z.1 ≠ z.2}ᶜ = 0 := by
  have hD : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [meanSimpleOrderedPairs, Measure.bind_apply hD.compl measurable_orderedPairMeasure.aemeasurable]
  simp only [Measure.restrict_apply hD.compl, compl_inter_self, measure_empty, lintegral_zero]

theorem sineBeta_meanSimpleOrderedPairs_le_volume (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ meanSimpleOrderedPairs (sineBetaLaw β hβ) ≤
      C • (volume : Measure (ℝ × ℝ)) := by
  obtain ⟨C, hC, hTest⟩ := sineBeta_pair_compactTest_bound β hβ
  refine ⟨C, hC, ?_⟩
  have hScalar : C.toNNReal • (volume : Measure (ℝ × ℝ)) = C • volume := by
    rw [ENNReal.smul_def, ENNReal.coe_toNNReal hC.ne]
  rw [← hScalar]
  apply pair_measure_le_of_offDiagonal_test _ _ (meanSimpleOrderedPairs_offDiagonal _)
  intro f hf hDiag
  have hh := hTest f hf hDiag
  rwa [MeasureTheory.lintegral_smul_measure, ENNReal.smul_def,
    ENNReal.coe_toNNReal hC.ne]

/-- Equation (3) of Assiotis–Suzuki v1 for the checked intensity-one Sineβ law. -/
theorem sineBeta_boundedTwoPointDensity (β : ℝ) (hβ : 0 < β) :
    BoundedTwoPointDensity (sineBetaLaw β hβ) := by
  obtain ⟨C, hC, hBound⟩ := sineBeta_meanSimpleOrderedPairs_le_volume β hβ
  exact boundedTwoPointDensity_of_le_volume _
    (((isSineBeta_nativeHuaPickrell β hβ).canonicalDLR hβ).ae_simple) C hC hBound


end SineBetaTailTriviality

end
