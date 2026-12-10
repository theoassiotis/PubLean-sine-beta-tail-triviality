module

public import SineBetaDLR.CircularPeriodicErrorMoment
public import SineBetaDLR.AveragedEntropy

@[expose] public section

open InformationTheory Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Sublinear sector costs have arbitrarily small affine majorants. -/
theorem exists_affine_majorant_of_sublinear {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hsub : Tendsto (fun n : ℕ => f n/(n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, f n ≤ ε*(n : ℝ)+B := by
  obtain ⟨M,hM⟩ := (eventually_atTop.mp (hsub.eventually (eventually_lt_nhds hε)))
  let B := ∑ j ∈ Finset.range (M+1), f j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => hf j)
  refine ⟨B,hB,fun n => ?_⟩
  by_cases hn : n < M+1
  · have hfn : f n ≤ B := Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.mpr hn)
    exact hfn.trans (le_add_of_nonneg_left (by positivity))
  · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := (div_lt_iff₀ hn0).mp (hM n (by omega))
    linarith

/-- A random integer sector with linearly bounded first moment preserves
sublinear deterministic costs after averaging. -/
theorem random_sector_cost_sublinear {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℝ → Ω → ℕ) (hN : ∀ L, Measurable (N L))
    {C : ℝ} (hC : 0 ≤ C)
    (hmean : ∀ L : ℝ, 0 < L → (∫⁻ ω, (N L ω : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (C*L))
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hsub : Tendsto (fun n : ℕ => f n/(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => (∫⁻ ω, ENNReal.ofReal (f (N L ω)) ∂μ).toReal/L)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(C+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨B,hB,hbound⟩ := exists_affine_majorant_of_sublinear hf hsub hδ
  have hboundE (L : ℝ) (hL : 0 < L) :
      (∫⁻ ω, ENNReal.ofReal (f (N L ω)) ∂μ) ≤ ENNReal.ofReal (δ*C*L+B) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (δ*(N L ω : ℝ)+B) ∂μ :=
        lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hbound _))
      _ = ENNReal.ofReal δ*(∫⁻ ω, (N L ω : ℝ≥0∞) ∂μ)+ENNReal.ofReal B := by
        have hm : Measurable (fun ω => (N L ω : ℝ≥0∞)) := (measurable_of_countable _).comp (hN L)
        have he (ω : Ω) : ENNReal.ofReal (δ*(N L ω : ℝ)+B) =
            ENNReal.ofReal δ*(N L ω : ℝ≥0∞)+ENNReal.ofReal B := by
          rw [ENNReal.ofReal_add (by positivity) hB,ENNReal.ofReal_mul hδ.le]
          simp
        simp_rw [he]
        have hmul : Measurable (fun ω => ENNReal.ofReal δ*(N L ω : ℝ≥0∞)) := hm.const_mul _
        rw [lintegral_add_left hmul,lintegral_const_mul _ hm]
        simp
      _ ≤ ENNReal.ofReal δ*ENNReal.ofReal (C*L)+ENNReal.ofReal B := by gcongr; exact hmean L hL
      _ = _ := by
        rw [← ENNReal.ofReal_mul hδ.le,← ENNReal.ofReal_add (by positivity) hB]
        congr 1
        ring
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (2*B/ε)] with L hL hLB
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hL.le)]
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ δ*C*L+B) (hboundE L hL)
  apply (div_le_div_of_nonneg_right hreal hL.le).trans_lt
  apply (div_lt_iff₀ hL).mpr
  have hsmall : 2*B < L*ε := (div_lt_iff₀ hε).mp hLB
  have hδC : δ*C ≤ ε/2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(C+1))).mpr
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hδC hL.le
  nlinarith

/-- The actual sectorwise absolute periodic error, averaged over a random
count. -/
def randomCircularPeriodicMoment {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) (μ : Measure Ω) (N : Ω → ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, circularPeriodicErrorFirstMoment β (N ω) ∂μ

theorem circularPeriodicErrorFirstMoment_toReal (β : ℝ) (N : ℕ) :
    (circularPeriodicErrorFirstMoment β N).toReal =
      ∫ γ, |periodicConfigurationError (N : ℝ) γ| ∂periodicGibbsConfigurationLaw β N := by
  symm
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _))
    (measurable_periodicConfigurationError (N : ℝ)).norm.aestronglyMeasurable

/-- Eq. (34) averaged in random sectors with expected count at most `C*L`. -/
theorem randomCircularPeriodicMoment_sublinear {Ω : Type*} [MeasurableSpace Ω]
    {β : ℝ} (hβ : 0 < β) (hV : LogarithmicCircularCumulativeBound β)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℝ → Ω → ℕ) (hN : ∀ L, Measurable (N L))
    {C : ℝ} (hC : 0 ≤ C)
    (hmean : ∀ L : ℝ, 0 < L → (∫⁻ ω, (N L ω : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (C*L)) :
    Tendsto (fun L : ℝ => (randomCircularPeriodicMoment β μ (N L)).toReal/L) atTop (𝓝 0) := by
  let f := fun n : ℕ => (circularPeriodicErrorFirstMoment β n).toReal
  have hf : ∀ n, 0 ≤ f n := fun _ => ENNReal.toReal_nonneg
  have hsub : Tendsto (fun n : ℕ => f n/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [f,circularPeriodicErrorFirstMoment_toReal] using circularPeriodicErrorFirstMoment_sublinear hβ hV
  have hfinite (n : ℕ) : circularPeriodicErrorFirstMoment β n ≠ ⊤ := by
    obtain ⟨C,hC,hVC⟩ := hV
    exact (lt_of_le_of_lt (circularPeriodicErrorFirstMoment_le_log_sq hβ hC hVC n) ENNReal.ofReal_lt_top).ne
  have he (L : ℝ) : randomCircularPeriodicMoment β μ (N L) = ∫⁻ ω, ENNReal.ofReal (f (N L ω)) ∂μ := by
    apply lintegral_congr
    intro ω
    exact (ENNReal.ofReal_toReal (hfinite _)).symm
  simp_rw [he]
  exact random_sector_cost_sublinear μ N hN hC hmean f hf hsub

/-- Unit intensity supplies exactly the mean count required by the adapter. -/
theorem UnitIntensity.lintegral_count_box {P : PointProcess} (hP : UnitIntensity P)
    {L : ℝ} (hL : 0 < L) :
    (∫⁻ γ, (γ.count (box L) : ℝ≥0∞) ∂(P : Measure Configuration)) = ENNReal.ofReal L := by
  have he (γ : Configuration) : (γ.count (box L) : ℝ≥0∞) = γ.measure (box L) :=
    (γ.measure_eq_count (measurableSet_box _) (isBounded_box _)).symm
  simp_rw [he]
  rw [hP _ (measurableSet_box _) (isBounded_box _),box_of_pos hL,Real.volume_Icc,sub_zero]

theorem randomCircularPeriodicMoment_count_box_sublinear {β : ℝ} (hβ : 0 < β)
    (hV : LogarithmicCircularCumulativeBound β) {P : PointProcess} (hI : UnitIntensity P) :
    Tendsto (fun L : ℝ => (randomCircularPeriodicMoment β (P : Measure Configuration)
      (fun γ => γ.count (box L))).toReal/L) atTop (𝓝 0) := by
  apply randomCircularPeriodicMoment_sublinear hβ hV (P : Measure Configuration)
    (fun L γ => γ.count (box L)) (fun L => Configuration.measurable_count (measurableSet_box L))
    (C := 1) (by norm_num)
  intro L hL
  rw [hI.lintegral_count_box hL,one_mul]


private theorem measurable_sectorPeriodicError {L : ℝ} (hL : 0 < L) (N : ℕ) :
    Measurable (neutralFibrePeriodicError L hL N) := by
  by_cases hN : 0 < N
  · have he : neutralFibrePeriodicError L hL N = periodicConfigurationError (N : ℝ) ∘
        Configuration.dilate ((N : ℝ)/L) (div_pos (Nat.cast_pos.mpr hN) hL) := by
      funext η
      simp only [neutralFibrePeriodicError,dite_eq_left hN,Function.comp_apply]
    rw [he]
    exact (measurable_periodicConfigurationError _).comp (Configuration.measurable_dilate _)
  · have he : neutralFibrePeriodicError L hL N = fun _ : Configuration => (0 : ℝ) := by
      funext η
      simp only [neutralFibrePeriodicError,dite_eq_right hN]
    rw [he]
    exact measurable_const

/-- The neutral dilation sends the actual replacement error exactly to the
fixed-sector circular periodic moment. The empty sector contributes zero. -/
theorem circularReplacement_periodicError_moment {β L : ℝ} (hL : 0 < L) (N : ℕ) :
    (∫⁻ η, ENNReal.ofReal |neutralFibrePeriodicError L hL N η| ∂circularReplacement β L hL N) =
      circularPeriodicErrorFirstMoment β N := by
  by_cases hN : 0 < N
  · have hm : Measurable (fun γ : Configuration => ENNReal.ofReal |periodicConfigurationError (N : ℝ) γ|) := by
      simpa only [Real.norm_eq_abs] using (measurable_periodicConfigurationError (N : ℝ)).norm.ennreal_ofReal
    change (∫⁻ η, ENNReal.ofReal |neutralFibrePeriodicError L hL N η| ∂circularReplacement β L hL N) =
      ∫⁻ γ, ENNReal.ofReal |periodicConfigurationError (N : ℝ) γ| ∂periodicGibbsConfigurationLaw β N
    rw [← circularReplacement_map_dilate hL N hN,
      lintegral_map hm (Configuration.measurable_dilate (div_pos (Nat.cast_pos.mpr hN) hL))]
    apply lintegral_congr
    intro η
    simp only [neutralFibrePeriodicError,dite_eq_left hN]
  · have hn0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    simp only [neutralFibrePeriodicError,not_lt_zero,dite_false,abs_zero,ENNReal.ofReal_zero,
      lintegral_zero,circularPeriodicErrorFirstMoment_zero]

private theorem measurable_tripleCircularPeriodicError {L : ℝ} (hL : 0 < L)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (fun p : Configuration × Configuration × Configuration =>
      ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2|) := by
  have hj : Measurable (fun p : ℕ × Configuration => neutralFibrePeriodicError L hL p.1 p.2) :=
    measurable_from_prod_countable_right (fun N => measurable_sectorPeriodicError hL N)
  have hr : Measurable (fun p : Configuration × Configuration × Configuration =>
      neutralFibrePeriodicError L hL (n p.1) p.2.2) :=
    hj.comp ((hn.comp measurable_fst).prodMk measurable_snd.snd)
  simpa only [Real.norm_eq_abs] using hr.norm.ennreal_ofReal

/-- The circular second term of (56) under the actual conditionally
independent triple law is precisely the exterior random-sector average. -/
theorem circularReplacementTriple_periodicError_moment {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2|
      ∂circularReplacementTriple P β hL r hn) =
        randomCircularPeriodicMoment β (exteriorMarginal P (intervalWindow L hL)) n := by
  let K := exteriorGibbsKernel β (intervalWindow L hL) r hn
  let R := circularReplacementKernel β hL n hn
  let _ : IsMarkovKernel K := exteriorGibbsKernel_markov β (intervalWindow L hL) r hn
  let _ : IsMarkovKernel R := circularReplacementKernel_markov hβ hL n hn
  unfold circularReplacementTriple randomCircularPeriodicMoment
  rw [Measure.lintegral_compProd (measurable_tripleCircularPeriodicError hL hn)]
  apply lintegral_congr
  intro ξ
  rw [Kernel.prod_apply]
  have hm : Measurable (fun p : Configuration × Configuration =>
      ENNReal.ofReal |neutralFibrePeriodicError L hL (n ξ) p.2|) := by
    simpa only [Real.norm_eq_abs,Function.comp_def] using
      ((measurable_sectorPeriodicError hL (n ξ)).comp measurable_snd).norm.ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  change (∫⁻ X, ∫⁻ Y, ENNReal.ofReal |neutralFibrePeriodicError L hL (n ξ) Y|
    ∂circularReplacement β L hL (n ξ) ∂K ξ) = _
  simp_rw [circularReplacement_periodicError_moment hL (n ξ)]
  simp

/-- The conditional count matching identifies the exterior-sector average
with the actual count in the original process. -/
theorem randomCircularPeriodicMoment_exterior_eq_count {β L : ℝ} {P : PointProcess}
    (hL : 0 < L) {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    randomCircularPeriodicMoment β (exteriorMarginal P (intervalWindow L hL)) n =
      randomCircularPeriodicMoment β (P : Measure Configuration) (fun γ => γ.count (box L)) := by
  have hm : Measurable (fun ξ => circularPeriodicErrorFirstMoment β (n ξ)) := by
    simpa only [Function.comp_def] using (measurable_of_countable (circularPeriodicErrorFirstMoment β)).comp hn
  unfold randomCircularPeriodicMoment exteriorMarginal
  rw [lintegral_map hm (Configuration.measurable_restrict (intervalWindow L hL).measurable.compl)]
  apply lintegral_congr_ae
  filter_upwards [hCount] with γ hγ
  exact congrArg (circularPeriodicErrorFirstMoment β) hγ

theorem circularReplacementTriple_periodicError_moment_eq_count {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2|
      ∂circularReplacementTriple P β hL r hn) =
        randomCircularPeriodicMoment β (P : Measure Configuration) (fun γ => γ.count (box L)) :=
  (circularReplacementTriple_periodicError_moment hβ hL r hn).trans
    (randomCircularPeriodicMoment_exterior_eq_count hL hn hCount)


/-- Finite first count moment also gives finite averaged sector cost. -/
theorem random_sector_cost_lintegral_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : Ω → ℕ} (hN : Measurable N)
    (hmean : (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) < ⊤)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hsub : Tendsto (fun n : ℕ => f n/(n : ℝ)) atTop (𝓝 0)) :
    (∫⁻ ω, ENNReal.ofReal (f (N ω)) ∂μ) < ⊤ := by
  obtain ⟨B,hB,hbound⟩ := exists_affine_majorant_of_sublinear hf hsub (by norm_num : (0 : ℝ) < 1)
  have hm : Measurable (fun ω => (N ω : ℝ≥0∞)) := (measurable_of_countable _).comp hN
  have he (ω : Ω) : ENNReal.ofReal ((N ω : ℝ)+B) = (N ω : ℝ≥0∞)+ENNReal.ofReal B := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) hB]
    simp
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((N ω : ℝ)+B) ∂μ := by
      apply lintegral_mono
      intro ω
      exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hbound (N ω))
    _ = (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ)+ENNReal.ofReal B := by
      simp_rw [he]
      rw [lintegral_add_left hm]
      simp
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hmean,ENNReal.ofReal_lt_top⟩

theorem randomCircularPeriodicMoment_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {β : ℝ} (hβ : 0 < β) (hV : LogarithmicCircularCumulativeBound β)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : Ω → ℕ} (hN : Measurable N)
    (hmean : (∫⁻ ω, (N ω : ℝ≥0∞) ∂μ) < ⊤) :
    randomCircularPeriodicMoment β μ N < ⊤ := by
  let f := fun n : ℕ => (circularPeriodicErrorFirstMoment β n).toReal
  have hsub : Tendsto (fun n : ℕ => f n/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [f,circularPeriodicErrorFirstMoment_toReal] using circularPeriodicErrorFirstMoment_sublinear hβ hV
  have hfinite (n : ℕ) : circularPeriodicErrorFirstMoment β n ≠ ⊤ := by
    obtain ⟨C,hC,hVC⟩ := hV
    exact (lt_of_le_of_lt (circularPeriodicErrorFirstMoment_le_log_sq hβ hC hVC n) ENNReal.ofReal_lt_top).ne
  have he : randomCircularPeriodicMoment β μ N = ∫⁻ ω, ENNReal.ofReal (f (N ω)) ∂μ := by
    apply lintegral_congr
    intro ω
    exact (ENNReal.ofReal_toReal (hfinite _)).symm
  rw [he]
  exact random_sector_cost_lintegral_lt_top μ hN hmean f (fun _ => ENNReal.toReal_nonneg) hsub

/-- The actual circular second term of (56) is finite in every positive
window under unit intensity and matched conditional counts. -/
theorem circularReplacementTriple_periodicError_moment_lt_top {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hV : LogarithmicCircularCumulativeBound β) (hI : UnitIntensity P)
    (hL : 0 < L) (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2|
      ∂circularReplacementTriple P β hL r hn) < ⊤ := by
  rw [circularReplacementTriple_periodicError_moment_eq_count hβ hL r hn hCount]
  apply randomCircularPeriodicMoment_lt_top hβ hV (P : Measure Configuration)
    (Configuration.measurable_count (measurableSet_box _))
  rw [hI.lintegral_count_box hL]
  exact ENNReal.ofReal_lt_top

/-- The complete random-cell adapter for the circular second term of (56).
The reference count hypothesis (37), unit intensity, measurability, and
conditional count matching are all explicit. -/
theorem circularReplacementTriple_periodicError_moment_sublinear
    {β : ℝ} {P : PointProcess} (hβ : 0 < β) (hV : LogarithmicCircularCumulativeBound β)
    (hI : UnitIntensity P)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n L hL p.1) p.2.2|
        ∂circularReplacementTriple P β hL (r L hL) (hn L hL)).toReal/L else 0)
      atTop (𝓝 0) := by
  apply (randomCircularPeriodicMoment_count_box_sublinear hβ hV hI).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [dite_eq_left hL,circularReplacementTriple_periodicError_moment_eq_count hβ hL
    (r L hL) (hn L hL) (hCount L hL)]

end
end SineBetaDLR
end
