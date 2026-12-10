module

public import SineBetaDLR.AveragedEntropy

@[expose] public section

open InformationTheory Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

private theorem measurable_sectorWeightedStatistic {L : ℝ} (hL : 0 < L) (N : ℕ) :
    Measurable (neutralFibreWeightedStatistic L hL N) := by
  by_cases hN : 0 < N
  · have he : neutralFibreWeightedStatistic L hL N = fun η : Configuration =>
        (((N : ℝ)-L)/(N : ℝ))*dilationStatistic (N : ℝ)
          (η.dilate ((N : ℝ)/L) (div_pos (Nat.cast_pos.mpr hN) hL)) := by
      funext η
      simp only [neutralFibreWeightedStatistic,dite_eq_left hN]
    rw [he]
    exact ((measurable_dilationStatistic (Nat.cast_pos.mpr hN)).comp
      (Configuration.measurable_dilate _)).const_mul _
  · have he : neutralFibreWeightedStatistic L hL N = fun _ : Configuration => (0 : ℝ) := by
      funext η
      simp only [neutralFibreWeightedStatistic,dite_eq_right hN]
    rw [he]
    exact measurable_const

/-- Restricting to the actual count sector identifies the third term of (56)
with the zero-convention statistic in (24), including the empty sector. -/
theorem neutralFibreWeightedStatistic_count_restrict {L : ℝ} (hL : 0 < L)
    (γ : Configuration) :
    neutralFibreWeightedStatistic L hL (γ.count (box L))
      (γ.restrict (box L) (measurableSet_box L)) = weightedDilationStatistic L hL γ := by
  by_cases hn : 0 < γ.count (box L)
  · simp only [neutralFibreWeightedStatistic,weightedDilationStatistic,
      dilatedBoxStatistic,dite_eq_left hn,boxCountDiscrepancy,max_eq_left hL.le]
  · simp only [neutralFibreWeightedStatistic,weightedDilationStatistic,
      dilatedBoxStatistic,dite_eq_right hn,mul_zero]

private theorem measurable_pairWeightedMoment {L : ℝ} (hL : 0 < L)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (fun p : Configuration × Configuration =>
      ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2|) := by
  have hj : Measurable (fun p : ℕ × Configuration =>
      neutralFibreWeightedStatistic L hL p.1 p.2) :=
    measurable_from_prod_countable_right (fun N => measurable_sectorWeightedStatistic hL N)
  have hr : Measurable (fun p : Configuration × Configuration =>
      neutralFibreWeightedStatistic L hL (n p.1) p.2) :=
    hj.comp ((hn.comp measurable_fst).prodMk measurable_snd)
  simpa only [Real.norm_eq_abs] using hr.norm.ennreal_ofReal

/-- Any measurable nonnegative left-hand observable under the triple law
reduces exactly to its original-process count and interior restriction. This
includes both the candidate periodic error and the weighted affine term. -/
theorem CanonicalDLR.circularReplacementTriple_left_lintegral
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (f : ℕ → Configuration → ℝ≥0∞) (hf : ∀ N, Measurable (f N))
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∫⁻ p, f (n p.1) p.2.1
      ∂circularReplacementTriple P β hL r hn) = ∫⁻ γ, f (γ.count (box L))
        (γ.restrict (box L) (measurableSet_box L)) ∂(P : Measure Configuration) := by
  let K := exteriorGibbsKernel β (intervalWindow L hL) r hn
  let R := circularReplacementKernel β hL n hn
  let _ : IsMarkovKernel K := exteriorGibbsKernel_markov β (intervalWindow L hL) r hn
  let _ : IsMarkovKernel R := circularReplacementKernel_markov hP.1 hL n hn
  have hj : Measurable (fun p : ℕ × Configuration => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hm : Measurable (fun p : Configuration × Configuration => f (n p.1) p.2) :=
    hj.comp ((hn.comp measurable_fst).prodMk measurable_snd)
  have ht : Measurable (fun p : Configuration × Configuration × Configuration =>
      f (n p.1) p.2.1) :=
    hm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hcancel :
      (∫⁻ p, f (n p.1) p.2.1
        ∂circularReplacementTriple P β hL r hn) =
      ∫⁻ p, f (n p.1) p.2
        ∂((exteriorMarginal P (intervalWindow L hL)) ⊗ₘ K) := by
    unfold circularReplacementTriple
    rw [Measure.lintegral_compProd ht,Measure.lintegral_compProd hm]
    apply lintegral_congr
    intro ξ
    rw [Kernel.prod_apply]
    have hx : Measurable (fun p : Configuration × Configuration =>
        f (n ξ) p.1) := by
      exact (hf (n ξ)).comp measurable_fst
    rw [lintegral_prod _ hx.aemeasurable]
    change (∫⁻ X, ∫⁻ Y, f (n ξ) X
      ∂R ξ ∂K ξ) = _
    simp
  rw [hcancel,← hP.exteriorInteriorLaw_eq_compProd (intervalWindow L hL) hr hn hCount]
  unfold exteriorInteriorLaw
  rw [lintegral_map hm ((Configuration.measurable_restrict (intervalWindow L hL).measurable.compl).prodMk
      (Configuration.measurable_restrict (intervalWindow L hL).measurable))]
  apply lintegral_congr_ae
  filter_upwards [hCount] with γ hγ
  change f (n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl))
    (γ.restrict (box L) (measurableSet_box L)) = _
  rw [hγ]


/-- The actual third entropy moment under the conditionally independent triple
law equals the process moment of (24). The right marginal cancels by its
probability normalization, while DLR identifies the left conditional marginal. -/
theorem CanonicalDLR.circularReplacementTriple_weighted_moment
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) = weightedDilationFirstMoment P L := by
  let K := exteriorGibbsKernel β (intervalWindow L hL) r hn
  let R := circularReplacementKernel β hL n hn
  let _ : IsMarkovKernel K := exteriorGibbsKernel_markov β (intervalWindow L hL) r hn
  let _ : IsMarkovKernel R := circularReplacementKernel_markov hP.1 hL n hn
  have hm := measurable_pairWeightedMoment hL hn
  have ht : Measurable (fun p : Configuration × Configuration × Configuration =>
      ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|) :=
    hm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hcancel :
      (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
        ∂circularReplacementTriple P β hL r hn) =
      ∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2|
        ∂((exteriorMarginal P (intervalWindow L hL)) ⊗ₘ K) := by
    unfold circularReplacementTriple
    rw [Measure.lintegral_compProd ht,Measure.lintegral_compProd hm]
    apply lintegral_congr
    intro ξ
    rw [Kernel.prod_apply]
    have hx : Measurable (fun p : Configuration × Configuration =>
        ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n ξ) p.1|) := by
      simpa only [Real.norm_eq_abs,Function.comp_def] using
        ((measurable_sectorWeightedStatistic hL (n ξ)).comp measurable_fst).norm.ennreal_ofReal
    rw [lintegral_prod _ hx.aemeasurable]
    change (∫⁻ X, ∫⁻ Y, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n ξ) X|
      ∂R ξ ∂K ξ) = _
    simp
  rw [hcancel,← hP.exteriorInteriorLaw_eq_compProd (intervalWindow L hL) hr hn hCount]
  unfold exteriorInteriorLaw
  rw [lintegral_map hm ((Configuration.measurable_restrict (intervalWindow L hL).measurable.compl).prodMk
      (Configuration.measurable_restrict (intervalWindow L hL).measurable)),
    weightedDilationFirstMoment,dite_eq_left hL]
  apply lintegral_congr_ae
  filter_upwards [hCount] with γ hγ
  change ENNReal.ofReal |neutralFibreWeightedStatistic L hL
    (n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl))
    (γ.restrict (box L) (measurableSet_box L))| = _
  rw [hγ]
  exact congrArg (fun z : ℝ => ENNReal.ofReal |z|)
    (neutralFibreWeightedStatistic_count_restrict hL γ)


/-- The bound of (24) for the weighted third term of (56). -/
theorem CanonicalDLR.circularReplacementTriple_weighted_moment_le
    {β L : ℝ} {P : PointProcess} (hDLR : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C*t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) ≤
      2*(boxCountDiscrepancySecondMoment P L)^(1/2 : ℝ)*
        (ENNReal.ofReal (2*C*L))^(1/2 : ℝ) := by
  rw [hDLR.circularReplacementTriple_weighted_moment hL hr hn hCount]
  exact weightedDilationFirstMoment_le hP hI hC hV hs hL

/-- In particular, no infinite weighted entropy moment is introduced by the
conditional triple law under the explicit linear variance hypothesis. -/
theorem CanonicalDLR.circularReplacementTriple_weighted_moment_lt_top
    {β L : ℝ} {P : PointProcess} (hDLR : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) < ⊤ := by
  obtain ⟨C,hC,hVC⟩ := hV
  have hV0 : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C*t) := by
    intro t ht
    simpa only [sub_zero] using hVC 0 t ht
  have hv : boxCountDiscrepancySecondMoment P L ≠ ⊤ := by
    rw [boxCountDiscrepancySecondMoment_of_pos P hL]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hV0 L hL.le)
  exact lt_of_le_of_lt
    (hDLR.circularReplacementTriple_weighted_moment_le hL hr hn hCount hP hI hC hV0 hs)
    (by finiteness)

/-- Ordinary-real quantitative bound for the third entropy moment. -/
theorem CanonicalDLR.circularReplacementTriple_weighted_moment_toReal_le
    {β L : ℝ} {P : PointProcess} (hDLR : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hP : IsStationary P) (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t →
      countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C*t))
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn).toReal ≤
      2*Real.sqrt (2*C)*Real.sqrt (L*(boxCountDiscrepancySecondMoment P L).toReal) := by
  rw [hDLR.circularReplacementTriple_weighted_moment hL hr hn hCount]
  exact weightedDilationFirstMoment_toReal_le hP hI hC hV hs hL

/-- The actual third triple-law entropy moment in (56) is `o(L)` under the
explicit stationarity, intensity, variance and simplicity inputs of (24). -/
theorem CanonicalDLR.circularReplacementTriple_weighted_moment_sublinear
    {β : ℝ} {P : PointProcess} (hDLR : CanonicalDLR β P)
    (hP : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (hsub : SublinearCountDiscrepancy P)
    (hs : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n L hL p.1) p.2.1|
        ∂circularReplacementTriple P β hL (r L hL) (hn L hL)).toReal/L else 0)
      atTop (𝓝 0) := by
  apply (weightedDilationFirstMoment_toReal_sublinear hP hI hV hsub hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [dite_eq_left hL,hDLR.circularReplacementTriple_weighted_moment hL
    (hr L hL) (hn L hL) (hCount L hL)]

end
end SineBetaDLR
end
