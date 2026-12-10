module

public import CollisionNoncollision.DiagonalCoordinates
public import CollisionNoncollision.DiagonalSliceBound
public import CollisionNoncollision.SliceConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Weighted two-dimensional graph limits and the diagonal trace lower bound,
arXiv:2607.22333v1, Lemma 3.2. Sector and global-form identification are
separate from the explicit analytic approximation hypotheses below. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- Ordinary weighted squared error on a midpoint strip. -/
def diagonalGraphError (β : ℝ) (U F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (U p - F p) ^ 2 * traceWeight β p.2

/-- The weighted `L²` norm is the square root of its nonnegative squared integral. -/
theorem trace_eLpNorm_two_eq {β R : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    eLpNorm f 2 (traceMeasure β (Ioc 0 R)) =
      (∫⁻ t in Ioc 0 R, ENNReal.ofReal (f t ^ 2 * traceWeight β t)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  simp_rw [ENNReal.rpow_two, ← enorm_pow, Real.enorm_eq_ofReal_abs, abs_sq]
  unfold traceMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold traceWeight; fun_prop)
    (by fun_prop)]
  apply lintegral_congr
  intro t
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rfl

/-- Slice continuity and the derivative identity give the FTC premise used
by the one-dimensional estimate. Smooth approximants supply these data. -/
theorem traceFTC_of_hasDerivAt {R : ℝ} (_hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R))
    (hderiv : ∀ t ∈ Icc 0 R, HasDerivAt f (g t) t) : HasTraceFTC R f g := by
  intro a ha
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le ha.1] at ht
    exact hderiv t ⟨ht.1, ht.2.trans ha.2⟩
  · apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le ha.1] using hg.mono (Icc_subset_Icc_right ha.2)

/-- Joint weighted graph convergence yields the actual a.e. graph-limit
slice premises. A single subsequence works for both function and derivative
errors. Finiteness and measurability here are joint two-dimensional data,
not supplied slice conclusions. -/
theorem ae_weightedTraceGraphLimit_of_productLimit {β R a b : ℝ}
    {F G : ℝ × ℝ → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hU : ∀ n, Measurable (U n)) (hV : ∀ n, Measurable (V n))
    (hFTC : ∀ n m, m ∈ Icc a b →
      HasTraceFTC R (fun t => U n (m, t)) (fun t => V n (m, t)))
    (hGint : Integrable (fun p => G p ^ 2 * traceWeight β p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R))))
    (hDiffint : ∀ n, Integrable (diagonalGraphError β (V n) G)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R))))
    (hconv : Tendsto (fun n => ∫⁻ p,
      ENNReal.ofReal (diagonalGraphError β (U n) F p) +
      ENNReal.ofReal (diagonalGraphError β (V n) G p)
      ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))) atTop (𝓝 0)) :
    ∀ᵐ m ∂(volume.restrict (Icc a b)),
      HasWeightedTraceGraphLimit β R (fun t => F (m, t)) (fun t => G (m, t)) := by
  have hmeasU (n : ℕ) : Measurable (fun p => ENNReal.ofReal (diagonalGraphError β (U n) F p)) := by
    unfold diagonalGraphError traceWeight
    fun_prop
  have hmeasV (n : ℕ) : Measurable (fun p => ENNReal.ofReal (diagonalGraphError β (V n) G p)) := by
    unfold diagonalGraphError traceWeight
    fun_prop
  obtain ⟨ns, hns, herr⟩ := exists_subseq_ae_two_inner_lintegrals_tendsto_zero
    (fun n => (hmeasU n).aemeasurable) (fun n => (hmeasV n).aemeasurable) hconv
  have hdiff : ∀ᵐ m ∂(volume.restrict (Icc a b)), ∀ n,
      Integrable (fun t => diagonalGraphError β (V n) G (m, t)) (volume.restrict (Ioc 0 R)) :=
    ae_all_iff.2 (fun n => (hDiffint n).prod_right_ae)
  filter_upwards [hGint.prod_right_ae, hdiff, herr, ae_restrict_mem measurableSet_Icc]
    with m hmG hmDiff hmErr hm
  have hGm : Measurable (fun t => G (m, t)) := hG.comp measurable_prodMk_left
  have hVm (n : ℕ) : Measurable (fun t => V n (m, t)) := (hV n).comp measurable_prodMk_left
  have hGpos : IntegrableOn (fun t => G (m, t) ^ 2 * t ^ β) (Ioc 0 R) := by
    apply hmG.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [traceWeight, abs_of_pos ht.1]
  have hDiffpos (n : ℕ) : IntegrableOn
      (fun t => (V n (m, t) - G (m, t)) ^ 2 * t ^ β) (Ioc 0 R) := by
    apply (hmDiff n).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [diagonalGraphError, traceWeight, abs_of_pos ht.1]
  refine ⟨hGm.aestronglyMeasurable, hGpos,
    (fun n t => U (ns n) (m, t)), (fun n t => V (ns n) (m, t)),
    (fun n => hFTC (ns n) m hm), (fun n => (hVm (ns n)).aestronglyMeasurable),
    (fun n => hDiffpos (ns n)), ?_, ?_⟩
  · have hh := hmErr.1.ennrpow_const (1 / 2 : ℝ)
    have hnorm (n : ℕ) := trace_eLpNorm_two_eq (β := β) (R := R)
      (f := fun t => U (ns n) (m, t) - F (m, t)) (by fun_prop)
    simp only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
    convert hh using 1
    funext n
    simpa only [Pi.sub_def, diagonalGraphError] using hnorm n
  · have hh := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hmErr.2
    simp only [ENNReal.toReal_zero] at hh
    convert hh using 1
    funext n
    rw [integral_eq_lintegral_of_nonneg_ae]
    · congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [diagonalGraphError, traceWeight, abs_of_pos ht.1 ]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.1.le _)
    · exact (hDiffpos (ns n)).aestronglyMeasurable

/-- Explicit two-dimensional weighted approximation data. The regularity
assumptions are the along-slice C¹ facts supplied by the paper's smooth
approximants. All convergence and integrability fields are product-space
statements; no a.e. graph-slice conclusion is a field. -/
structure IsWeightedDiagonalApproximation (β R a b : ℝ)
    (F G : ℝ × ℝ → ℝ) (U V : ℕ → ℝ × ℝ → ℝ) : Prop where
  measurable_function : Measurable F
  measurable_derivative : Measurable G
  measurable_approximant : ∀ n, Measurable (U n)
  measurable_approximant_derivative : ∀ n, Measurable (V n)
  continuous_slice_derivative : ∀ n m, m ∈ Icc a b →
    ContinuousOn (fun t => V n (m, t)) (Icc 0 R)
  hasDerivAt_slice : ∀ n m, m ∈ Icc a b → ∀ t ∈ Icc 0 R,
    HasDerivAt (fun s => U n (m, s)) (V n (m, t)) t
  integrable_derivative_sq : Integrable (fun p => G p ^ 2 * traceWeight β p.2)
    ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))
  integrable_derivative_errors : ∀ n, Integrable (diagonalGraphError β (V n) G)
    ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))
  tendsto_errors : Tendsto (fun n => ∫⁻ p,
    ENNReal.ofReal (diagonalGraphError β (U n) F p) +
    ENNReal.ofReal (diagonalGraphError β (V n) G p)
    ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))) atTop (𝓝 0)

theorem IsWeightedDiagonalApproximation.ae_graphSlices {β R a b : ℝ}
    {F G : ℝ × ℝ → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (h : IsWeightedDiagonalApproximation β R a b F G U V) (hR : 0 ≤ R) :
    ∀ᵐ m ∂(volume.restrict (Icc a b)),
      HasWeightedTraceGraphLimit β R (fun t => F (m, t)) (fun t => G (m, t)) := by
  apply ae_weightedTraceGraphLimit_of_productLimit h.measurable_function h.measurable_derivative
    h.measurable_approximant h.measurable_approximant_derivative
    (fun n m hm => traceFTC_of_hasDerivAt hR (h.continuous_slice_derivative n m hm)
      (h.hasDerivAt_slice n m hm)) h.integrable_derivative_sq h.integrable_derivative_errors
    h.tendsto_errors

/-- Joint a.e. near-diagonal admissibility gives admissibility of a.e.
weighted slice. The lower hypothesis belongs to the original function. -/
theorem ae_traceAdmissible_of_product_ae {β R a b ε : ℝ} {F : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R)
    (hlower : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 ε))), 1 ≤ F p) :
    ∀ᵐ m ∂(volume.restrict (Icc a b)), IsTraceAdmissible β R (fun t => F (m, t)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hlower] with m hm
  exact ⟨ε, hε, hεR, traceMeasure_ae_iff.2 hm⟩

/-- The two-dimensional diagonal lower bound from explicit graph
approximation, with the graph-to-slices passage proved above rather than
postulated. The result is uniform in the admissible neighborhood width. -/
theorem weightedDiagonal_lowerBound {β R a b ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    {F G : ℝ × ℝ → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (happrox : IsWeightedDiagonalApproximation β R a b F G U V)
    (hlower : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 ε))), 1 ≤ F p) :
    ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R) ≤
      weightedStripEnergy β R a b F G := by
  have hF := happrox.measurable_function
  have hG := happrox.measurable_derivative
  apply weightedStripEnergy_lowerBound hβ0 hβ1 hR
  · have hm : Measurable (fun p => ENNReal.ofReal (sliceWeightedEnergy β F G p)) := by
      unfold sliceWeightedEnergy traceWeight
      fun_prop
    exact hm.aemeasurable
  · exact happrox.ae_graphSlices hR.le
  · exact ae_traceAdmissible_of_product_ae hε hεR hlower

/-- Positive-length compact midpoint intervals yield positive weighted
energy for every admissible two-dimensional graph limit. -/
theorem weightedDiagonal_energy_pos {β R a b ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hab : a < b) (hε : 0 < ε) (hεR : ε ≤ R)
    {F G : ℝ × ℝ → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (happrox : IsWeightedDiagonalApproximation β R a b F G U V)
    (hlower : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 ε))), 1 ≤ F p) :
    0 < weightedStripEnergy β R a b F G := by
  have hc : 0 < 1 / weightedTraceConstant β R :=
    one_div_pos.2 (weightedTraceConstant_pos hβ1 hR)
  have hp : 0 < ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R) :=
    pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab))
      (ENNReal.ofReal_ne_zero_iff.2 hc))
  exact hp.trans_le (weightedDiagonal_lowerBound hβ0 hβ1 hR hε hεR happrox hlower)

/-- Midpoint coordinates with the product carrier used by Fubini. -/
def diagonalPairCenter (q : Tuple 2) : ℝ × ℝ :=
  MeasurableEquiv.finTwoArrow (diagonalCenter q)

def diagonalPairUncenter (p : ℝ × ℝ) : Tuple 2 :=
  diagonalUncenter (MeasurableEquiv.finTwoArrow.symm p)

@[simp] theorem diagonalPairUncenter_center (q : Tuple 2) :
    diagonalPairUncenter (diagonalPairCenter q) = q := by
  simp only [diagonalPairCenter, diagonalPairUncenter, MeasurableEquiv.symm_apply_apply,
    diagonalUncenter_center]

@[simp] theorem diagonalPairCenter_uncenter (p : ℝ × ℝ) :
    diagonalPairCenter (diagonalPairUncenter p) = p := by
  simp only [diagonalPairCenter, diagonalPairUncenter, diagonalCenter_uncenter,
    MeasurableEquiv.apply_symm_apply]

theorem measurable_diagonalPairCenter : Measurable diagonalPairCenter :=
  MeasurableEquiv.finTwoArrow.measurable.comp continuous_diagonalCenter.measurable

theorem measurable_diagonalPairUncenter : Measurable diagonalPairUncenter :=
  continuous_diagonalUncenter.measurable.comp MeasurableEquiv.finTwoArrow.symm.measurable

/-- The Jacobian is still two after replacing `Fin 2 → ℝ` by `ℝ × ℝ`. -/
theorem map_diagonalPairCenter_volume :
    Measure.map diagonalPairCenter (volume : Measure (Tuple 2)) =
      (2 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)) := by
  change Measure.map (MeasurableEquiv.finTwoArrow ∘ diagonalCenter) volume = _
  rw [← Measure.map_map MeasurableEquiv.finTwoArrow.measurable continuous_diagonalCenter.measurable,
    map_diagonalCenter_volume, Measure.map_smul,
    (volume_preserving_finTwoArrow ℝ).map_eq]
  exact MeasurableEquiv.finTwoArrow.measurable.aemeasurable

/-- The paper's change of variables on the product carrier. -/
theorem lintegral_diagonalPairCoordinates {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {f : Tuple 2 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in diagonalPairCenter ⁻¹' A, f q) =
      2 * ∫⁻ p in A, f (diagonalPairUncenter p) := by
  let h : ℝ × ℝ → ℝ≥0∞ := A.indicator (f ∘ diagonalPairUncenter)
  have hh : Measurable h := (hf.comp measurable_diagonalPairUncenter).indicator hA
  have hm := lintegral_map hh measurable_diagonalPairCenter (μ := (volume : Measure (Tuple 2)))
  rw [map_diagonalPairCenter_volume, lintegral_smul_measure] at hm
  have he : (fun q => h (diagonalPairCenter q)) = (diagonalPairCenter ⁻¹' A).indicator f := by
    funext q
    by_cases hq : diagonalPairCenter q ∈ A <;> simp [h, hq]
  rw [he, lintegral_indicator (measurable_diagonalPairCenter hA)] at hm
  simpa [h, lintegral_indicator hA] using hm.symm

theorem diagonalPairUncenter_weight (β : ℝ) (p : ℝ × ℝ) :
    |diagonalPairUncenter p 0 - diagonalPairUncenter p 1| ^ β =
      2 ^ β * traceWeight β p.2 := by
  have hp : (MeasurableEquiv.finTwoArrow.symm p : Tuple 2) 1 = p.2 := rfl
  simpa only [diagonalPairUncenter, hp, traceWeight] using
    diagonalUncenter_weight β (MeasurableEquiv.finTwoArrow.symm p)

/-- Pull a near-diagonal a.e. lower hypothesis from particle coordinates
into the joint product strip before taking its slices. -/
theorem ae_diagonalPair_pullback {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)
    {f : Tuple 2 → ℝ} (hf : Measurable f)
    (hlower : ∀ᵐ q ∂(volume.restrict (diagonalPairCenter ⁻¹' A)), 1 ≤ f q) :
    ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict A), 1 ≤ f (diagonalPairUncenter p) := by
  have hglobal := (ae_restrict_iff' (measurable_diagonalPairCenter hA)).1 hlower
  have hp : MeasurableSet {p : ℝ × ℝ | p ∈ A → 1 ≤ f (diagonalPairUncenter p)} := by
    convert hA.compl.union (measurableSet_le (measurable_const (a := (1 : ℝ)))
      (hf.comp measurable_diagonalPairUncenter)) using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Function.comp_apply]
    tauto
  have hmap : ∀ᵐ p ∂(Measure.map diagonalPairCenter (volume : Measure (Tuple 2))),
      p ∈ A → 1 ≤ f (diagonalPairUncenter p) := by
    apply (ae_map_iff measurable_diagonalPairCenter.aemeasurable hp).2
    simpa only [diagonalPairUncenter_center, mem_preimage] using hglobal
  rw [map_diagonalPairCenter_volume] at hmap
  have hvol := (Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hmap
  exact (ae_restrict_iff' hA).2 hvol

/-- Energy of the value and transverse derivative on a diagonal strip in
particle coordinates. -/
def particleDiagonalStripEnergy (β R a b : ℝ) (f g : Tuple 2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R),
    ENNReal.ofReal ((f q ^ 2 + g q ^ 2) * |q 0 - q 1| ^ β)

/-- Jacobian two and weight factor `2^β`, with no normalization suppressed. -/
theorem particleDiagonalStripEnergy_eq (β R a b : ℝ) {f g : Tuple 2 → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    particleDiagonalStripEnergy β R a b f g =
      2 * ENNReal.ofReal (2 ^ β) * weightedStripEnergy β R a b
        (fun p => f (diagonalPairUncenter p)) (fun p => g (diagonalPairUncenter p)) := by
  unfold particleDiagonalStripEnergy
  rw [lintegral_diagonalPairCoordinates (measurableSet_Icc.prod measurableSet_Icc)
    (by fun_prop)]
  have hfactor (p : ℝ × ℝ) :
      ENNReal.ofReal ((f (diagonalPairUncenter p) ^ 2 + g (diagonalPairUncenter p) ^ 2) *
        |diagonalPairUncenter p 0 - diagonalPairUncenter p 1| ^ β) =
      ENNReal.ofReal (2 ^ β) * ENNReal.ofReal (sliceWeightedEnergy β
        (fun p => f (diagonalPairUncenter p)) (fun p => g (diagonalPairUncenter p)) p) := by
    rw [diagonalPairUncenter_weight, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) β)]
    congr 1
    unfold sliceWeightedEnergy
    ring
  simp_rw [hfactor]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold weightedStripEnergy
  rw [Measure.prod_restrict]
  simp only [Measure.volume_eq_prod, mul_assoc]

/-- The original particle-coordinate form of the diagonal estimate, from
explicit transformed graph convergence. Near-diagonal admissibility is
pulled through the change of variables before slicing. -/
theorem particleDiagonalStripEnergy_lowerBound {β R a b ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    {f g : Tuple 2 → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (happrox : IsWeightedDiagonalApproximation β R a b
      (fun p => f (diagonalPairUncenter p)) (fun p => g (diagonalPairUncenter p)) U V)
    (hlower : ∀ᵐ q ∂(volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))), 1 ≤ f q) :
    (2 * ENNReal.ofReal (2 ^ β)) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)) ≤
      particleDiagonalStripEnergy β R a b f g := by
  have hpull := ae_diagonalPair_pullback (measurableSet_Icc.prod measurableSet_Ioc) hf hlower
  have hprod : ∀ᵐ p ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 ε))),
      1 ≤ f (diagonalPairUncenter p) := by
    rwa [Measure.prod_restrict]
  have hbound := weightedDiagonal_lowerBound hβ0 hβ1 hR hε hεR happrox hprod
  rw [particleDiagonalStripEnergy_eq β R a b hf hg]
  exact mul_le_mul_right hbound _

/-- Original two-coordinate gradient energy on the diagonal strip. -/
def particleGradientStripEnergy (β R a b : ℝ) (f dx dy : Tuple 2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R),
    ENNReal.ofReal ((f q ^ 2 + dx q ^ 2 + dy q ^ 2) * |q 0 - q 1| ^ β)

/-- The transverse derivative is controlled by the two-coordinate gradient. -/
theorem particleTransverseEnergy_le_two_gradient (β R a b : ℝ) (f dx dy : Tuple 2 → ℝ) :
    particleDiagonalStripEnergy β R a b f (fun q => dx q - dy q) ≤
      2 * particleGradientStripEnergy β R a b f dx dy := by
  unfold particleDiagonalStripEnergy particleGradientStripEnergy
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro q
  have hsq : f q ^ 2 + (dx q - dy q) ^ 2 ≤ 2 * (f q ^ 2 + dx q ^ 2 + dy q ^ 2) := by
    nlinarith [sq_nonneg (f q), sq_nonneg (dx q + dy q)]
  have hw : 0 ≤ |q 0 - q 1| ^ β := Real.rpow_nonneg (abs_nonneg _) _
  have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq hw)
  simpa only [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using hh

/-- The full two-coordinate gradient form of the local diagonal estimate.
The factor two from the Jacobian cancels the transverse-gradient bound. -/
theorem particleGradientStripEnergy_lowerBound {β R a b ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    {f dx dy : Tuple 2 → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (hf : Measurable f) (hdx : Measurable dx) (hdy : Measurable dy)
    (happrox : IsWeightedDiagonalApproximation β R a b
      (fun p => f (diagonalPairUncenter p))
      (fun p => dx (diagonalPairUncenter p) - dy (diagonalPairUncenter p)) U V)
    (hlower : ∀ᵐ q ∂(volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))), 1 ≤ f q) :
    ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)) ≤
      particleGradientStripEnergy β R a b f dx dy := by
  have hh := (particleDiagonalStripEnergy_lowerBound hβ0 hβ1 hR hε hεR hf (hdx.sub hdy)
    happrox hlower).trans (particleTransverseEnergy_le_two_gradient β R a b f dx dy)
  apply (ENNReal.mul_le_mul_iff_left (c := 2) (by norm_num) (by norm_num)).1
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hh

/-- The compact midpoint strip is a subset of the paper's open square. -/
theorem diagonalPairStrip_subset_square {a b l u R : ℝ}
    (hl : l < a - R) (hu : b + R < u) :
    diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R) ⊆ univ.pi (fun _ : Fin 2 => Ioo l u) := by
  intro q hq
  have hh := diagonalUncenter_mem_square hl hu hq.1 hq.2
  have he : diagonalUncenter ![(diagonalPairCenter q).1, (diagonalPairCenter q).2] = q := by
    exact diagonalPairUncenter_center q
  rwa [he] at hh

/-- The gradient energy on a containing open square dominates the local
strip energy. This is the geometric localization used in Lemma 3.2. -/
theorem particleGradientStripEnergy_le_square {β R a b l u : ℝ}
    (hl : l < a - R) (hu : b + R < u) (f dx dy : Tuple 2 → ℝ) :
    particleGradientStripEnergy β R a b f dx dy ≤
      ∫⁻ q in univ.pi (fun _ : Fin 2 => Ioo l u),
        ENNReal.ofReal ((f q ^ 2 + dx q ^ 2 + dy q ^ 2) * |q 0 - q 1| ^ β) := by
  exact lintegral_mono_set (diagonalPairStrip_subset_square hl hu)

/-- The transverse derivative of a smooth particle-coordinate approximant. -/
def particleTransverseDerivative (v : Tuple 2 → ℝ) (q : Tuple 2) : ℝ :=
  fderiv ℝ v q (Pi.single 0 1) - fderiv ℝ v q (Pi.single 1 1)

theorem continuous_particleTransverseDerivative {v : Tuple 2 → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (particleTransverseDerivative v) := by
  exact ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).sub
    ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem continuous_diagonalPairUncenter : Continuous diagonalPairUncenter := by
  apply continuous_diagonalUncenter.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The derivative field of each smooth approximant is identified with the
paper's difference of particle partial derivatives, not an arbitrary field. -/
theorem hasDerivAt_particleDiagonalSlice {v : Tuple 2 → ℝ} (hv : ContDiff ℝ 1 v) (m t : ℝ) :
    HasDerivAt (fun s => v (diagonalPairUncenter (m, s)))
      (particleTransverseDerivative v (diagonalPairUncenter (m, t))) t := by
  exact hasDerivAt_diagonalSlice (hv.differentiable_one _)

/-- A convenience adapter from genuine `C¹` particle-coordinate
approximants. The primary graph-limit theorem only requires the local
along-slice derivative and continuity facts, so it also applies to smooth
functions defined on a neighborhood of the compact strip. -/
theorem isWeightedDiagonalApproximation_of_contDiff {β R a b : ℝ}
    {F G : ℝ × ℝ → ℝ} {u : ℕ → Tuple 2 → ℝ}
    (hF : Measurable F) (hG : Measurable G) (hu : ∀ n, ContDiff ℝ 1 (u n))
    (hGint : Integrable (fun p => G p ^ 2 * traceWeight β p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R))))
    (hDiffint : ∀ n, Integrable (diagonalGraphError β
      (fun p => particleTransverseDerivative (u n) (diagonalPairUncenter p)) G)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R))))
    (hconv : Tendsto (fun n => ∫⁻ p,
      ENNReal.ofReal (diagonalGraphError β (fun p => u n (diagonalPairUncenter p)) F p) +
      ENNReal.ofReal (diagonalGraphError β
        (fun p => particleTransverseDerivative (u n) (diagonalPairUncenter p)) G p)
      ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))) atTop (𝓝 0)) :
    IsWeightedDiagonalApproximation β R a b F G
      (fun n p => u n (diagonalPairUncenter p))
      (fun n p => particleTransverseDerivative (u n) (diagonalPairUncenter p)) where
  measurable_function := hF
  measurable_derivative := hG
  measurable_approximant n := ((hu n).continuous.comp continuous_diagonalPairUncenter).measurable
  measurable_approximant_derivative n :=
    ((continuous_particleTransverseDerivative (hu n)).comp continuous_diagonalPairUncenter).measurable
  continuous_slice_derivative n _m _ :=
    (((continuous_particleTransverseDerivative (hu n)).comp continuous_diagonalPairUncenter).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  hasDerivAt_slice n m _ t _ := hasDerivAt_particleDiagonalSlice (hu n) m t
  integrable_derivative_sq := hGint
  integrable_derivative_errors := hDiffint
  tendsto_errors := hconv

/-- Lemma 3.2's local square conclusion with explicit graph approximation
and a.e. admissibility premises. The analytic graph-to-slices passage,
coordinate normalization, and localization are proved in this file. -/
theorem weightedDiagonal_square_lowerBound {β R a b l u ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hl : l < a - R) (hu : b + R < u)
    {f dx dy : Tuple 2 → ℝ} {U V : ℕ → ℝ × ℝ → ℝ}
    (hf : Measurable f) (hdx : Measurable dx) (hdy : Measurable dy)
    (happrox : IsWeightedDiagonalApproximation β R a b
      (fun p => f (diagonalPairUncenter p))
      (fun p => dx (diagonalPairUncenter p) - dy (diagonalPairUncenter p)) U V)
    (hlower : ∀ᵐ q ∂(volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))), 1 ≤ f q) :
    ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)) ≤
      ∫⁻ q in univ.pi (fun _ : Fin 2 => Ioo l u),
        ENNReal.ofReal ((f q ^ 2 + dx q ^ 2 + dy q ^ 2) * |q 0 - q 1| ^ β) := by
  exact (particleGradientStripEnergy_lowerBound hβ0 hβ1 hR hε hεR hf hdx hdy happrox hlower).trans
    (particleGradientStripEnergy_le_square hl hu f dx dy)

/-- Inverse normalization of the exact weighted coordinate identity. -/
theorem weightedStripEnergy_eq_normalized_particle (β R a b : ℝ)
    {f g : Tuple 2 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    weightedStripEnergy β R a b (fun p => f (diagonalPairUncenter p))
      (fun p => g (diagonalPairUncenter p)) =
    (2 * ENNReal.ofReal (2 ^ β))⁻¹ * particleDiagonalStripEnergy β R a b f g := by
  have hp : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have hc0 : (2 * ENNReal.ofReal ((2 : ℝ) ^ β)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.ofReal_ne_zero_iff.2 hp)
  have hcTop : (2 * ENNReal.ofReal ((2 : ℝ) ^ β)) ≠ ∞ := by finiteness
  rw [particleDiagonalStripEnergy_eq β R a b hf hg, ← mul_assoc,
    ENNReal.inv_mul_cancel hc0 hcTop, one_mul]

/-- Original-coordinate weighted graph errors transport to the product
strip. This proves the product convergence field of the approximation
bundle from the original value/transverse-derivative graph norm. -/
theorem tendsto_productGraphErrors_of_particleGraphErrors {β R a b : ℝ} (hR : 0 ≤ R)
    {f g : Tuple 2 → ℝ} {u v : ℕ → Tuple 2 → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hconv : Tendsto (fun n => particleDiagonalStripEnergy β R a b
      (fun q => u n q - f q) (fun q => v n q - g q)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p,
      ENNReal.ofReal (diagonalGraphError β (fun p => u n (diagonalPairUncenter p))
        (fun p => f (diagonalPairUncenter p)) p) +
      ENNReal.ofReal (diagonalGraphError β (fun p => v n (diagonalPairUncenter p))
        (fun p => g (diagonalPairUncenter p)) p)
      ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))) atTop (𝓝 0) := by
  have hp : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have hc0 : (2 * ENNReal.ofReal ((2 : ℝ) ^ β)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.ofReal_ne_zero_iff.2 hp)
  have hfull : Tendsto (fun n => weightedStripEnergy β R a b
      (fun p => u n (diagonalPairUncenter p) - f (diagonalPairUncenter p))
      (fun p => v n (diagonalPairUncenter p) - g (diagonalPairUncenter p))) atTop (𝓝 0) := by
    have hh := (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.2 hc0)).tendsto (0 : ℝ≥0∞)
    have hh' := hh.comp hconv
    simp only [mul_zero] at hh'
    convert hh' using 1
    funext n
    exact weightedStripEnergy_eq_normalized_particle β R a b ((hu n).sub hf) ((hv n).sub hg)
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hfull ε hε] with n hn
  apply le_trans ?_ hn
  have hsub : Ioc 0 R ⊆ Icc (-R) R := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hsum (p : ℝ × ℝ) :
      ENNReal.ofReal (diagonalGraphError β (fun p => u n (diagonalPairUncenter p))
        (fun p => f (diagonalPairUncenter p)) p) +
      ENNReal.ofReal (diagonalGraphError β (fun p => v n (diagonalPairUncenter p))
        (fun p => g (diagonalPairUncenter p)) p) =
      ENNReal.ofReal (sliceWeightedEnergy β
        (fun p => u n (diagonalPairUncenter p) - f (diagonalPairUncenter p))
        (fun p => v n (diagonalPairUncenter p) - g (diagonalPairUncenter p)) p) := by
    dsimp [diagonalGraphError, sliceWeightedEnergy, traceWeight]
    rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
    congr 1
    ring
  simp_rw [hsum]
  exact lintegral_mono' (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)) le_rfl

/-- Weighted square-integrability transports from the particle strip to
the positive product strip, with both coordinate factors accounted for. -/
theorem integrable_productPullback_sq_of_particle {β R a b : ℝ} (hR : 0 ≤ R)
    {f : Tuple 2 → ℝ} (hf : Measurable f)
    (hint : IntegrableOn (fun q => f q ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R))) :
    Integrable (fun p : ℝ × ℝ => f (diagonalPairUncenter p) ^ 2 * traceWeight β p.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R))) := by
  have hp : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) _
  have hc0 : (2 * ENNReal.ofReal ((2 : ℝ) ^ β)) ≠ 0 :=
    mul_ne_zero (by norm_num) (ENNReal.ofReal_ne_zero_iff.2 hp)
  have hOrig : particleDiagonalStripEnergy β R a b f (fun _ => 0) < ∞ := by
    have hh := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun q => mul_nonneg (sq_nonneg (f q))
        (Real.rpow_nonneg (abs_nonneg _) β))).1 hint.hasFiniteIntegral
    simpa only [particleDiagonalStripEnergy, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using hh
  have hFull : weightedStripEnergy β R a b (fun p => f (diagonalPairUncenter p)) (fun _ => 0) < ∞ := by
    rw [weightedStripEnergy_eq_normalized_particle β R a b hf measurable_const]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 (ENNReal.inv_ne_top.2 hc0)) hOrig
  have hsub : Ioc 0 R ⊆ Icc (-R) R := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hMono : (∫⁻ p, ENNReal.ofReal (f (diagonalPairUncenter p) ^ 2 * traceWeight β p.2)
      ∂((volume.restrict (Icc a b)).prod (volume.restrict (Ioc 0 R)))) ≤
      weightedStripEnergy β R a b (fun p => f (diagonalPairUncenter p)) (fun _ => 0) := by
    unfold weightedStripEnergy
    simp only [sliceWeightedEnergy, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero]
    exact lintegral_mono' (Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)) le_rfl
  have hfP : Measurable (fun p : ℝ × ℝ => f (diagonalPairUncenter p)) :=
    hf.comp measurable_diagonalPairUncenter
  have hm : Measurable (fun p : ℝ × ℝ => f (diagonalPairUncenter p) ^ 2 * traceWeight β p.2) :=
    (hfP.pow_const 2).mul (by unfold traceWeight; fun_prop)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))).2
  exact hMono.trans_lt hFull

/-- An original-coordinate smooth graph limit supplies every product
approximation premise. The two integrability assumptions and the graph
norm convergence are stated on the original particle strip, not on
preselected slices or after an assumed coordinate transport. -/
theorem isWeightedDiagonalApproximation_of_particleGraphLimit {β R a b : ℝ} (hR : 0 ≤ R)
    {f g : Tuple 2 → ℝ} {u : ℕ → Tuple 2 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hu : ∀ n, ContDiff ℝ 1 (u n))
    (hGint : IntegrableOn (fun q => g q ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hDiffint : ∀ n, IntegrableOn
      (fun q => (particleTransverseDerivative (u n) q - g q) ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hconv : Tendsto (fun n => particleDiagonalStripEnergy β R a b
      (fun q => u n q - f q) (fun q => particleTransverseDerivative (u n) q - g q))
      atTop (𝓝 0)) :
    IsWeightedDiagonalApproximation β R a b
      (fun p => f (diagonalPairUncenter p)) (fun p => g (diagonalPairUncenter p))
      (fun n p => u n (diagonalPairUncenter p))
      (fun n p => particleTransverseDerivative (u n) (diagonalPairUncenter p)) := by
  have hDm (n : ℕ) : Measurable (particleTransverseDerivative (u n)) :=
    (continuous_particleTransverseDerivative (hu n)).measurable
  apply isWeightedDiagonalApproximation_of_contDiff
    (hf.comp measurable_diagonalPairUncenter) (hg.comp measurable_diagonalPairUncenter) hu
  · exact integrable_productPullback_sq_of_particle hR hg hGint
  · intro n
    exact integrable_productPullback_sq_of_particle hR ((hDm n).sub hg) (hDiffint n)
  · exact tendsto_productGraphErrors_of_particleGraphErrors hR hf hg
      (fun n => (hu n).continuous.measurable) hDm hconv

/-- A direct original-coordinate graph-limit version of the square
estimate. No graph-slice convergence, representative, transformed norm
convergence, or slice admissibility appears among the premises. These are
all derived. The remaining explicit input is the smooth graph approximation
on the original strip and the original a.e. near-diagonal lower hypothesis. -/
theorem weightedDiagonal_square_lowerBound_of_particleGraphLimit {β R a b l r ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hl : l < a - R) (hr : b + R < r)
    {f dx dy : Tuple 2 → ℝ} {u : ℕ → Tuple 2 → ℝ}
    (hf : Measurable f) (hdx : Measurable dx) (hdy : Measurable dy)
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (hGint : IntegrableOn (fun q => (dx q - dy q) ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hDiffint : ∀ n, IntegrableOn
      (fun q => (particleTransverseDerivative (u n) q - (dx q - dy q)) ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hconv : Tendsto (fun n => particleDiagonalStripEnergy β R a b
      (fun q => u n q - f q) (fun q => particleTransverseDerivative (u n) q - (dx q - dy q)))
      atTop (𝓝 0))
    (hlower : ∀ᵐ q ∂(volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))), 1 ≤ f q) :
    ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)) ≤
      ∫⁻ q in univ.pi (fun _ : Fin 2 => Ioo l r),
        ENNReal.ofReal ((f q ^ 2 + dx q ^ 2 + dy q ^ 2) * |q 0 - q 1| ^ β) := by
  apply weightedDiagonal_square_lowerBound hβ0 hβ1 hR hε hεR hl hr hf hdx hdy
    (isWeightedDiagonalApproximation_of_particleGraphLimit hR.le hf (hdx.sub hdy) hu
      hGint hDiffint hconv) hlower

/-- Convergence in the full two-coordinate weighted graph norm implies
convergence of the value/transverse-derivative graph errors used above. -/
theorem tendsto_particleTransverseGraphErrors_of_gradientErrors {β R a b : ℝ}
    {f dx dy : Tuple 2 → ℝ} {u : ℕ → Tuple 2 → ℝ}
    (hconv : Tendsto (fun n => particleGradientStripEnergy β R a b
      (fun q => u n q - f q)
      (fun q => fderiv ℝ (u n) q (Pi.single 0 1) - dx q)
      (fun q => fderiv ℝ (u n) q (Pi.single 1 1) - dy q)) atTop (𝓝 0)) :
    Tendsto (fun n => particleDiagonalStripEnergy β R a b
      (fun q => u n q - f q) (fun q => particleTransverseDerivative (u n) q - (dx q - dy q)))
      atTop (𝓝 0) := by
  have htwo := ENNReal.Tendsto.const_mul hconv (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  simp only [mul_zero] at htwo
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.1 htwo ε hε] with n hn
  apply le_trans ?_ hn
  have heq : (fun q => particleTransverseDerivative (u n) q - (dx q - dy q)) =
      (fun q => (fderiv ℝ (u n) q (Pi.single 0 1) - dx q) -
        (fderiv ℝ (u n) q (Pi.single 1 1) - dy q)) := by
    funext q
    unfold particleTransverseDerivative
    ring
  rw [heq]
  exact particleTransverseEnergy_le_two_gradient β R a b _ _ _

/-- The displayed constant is strictly positive on every positive-length
compact midpoint interval. Its value is independent of admissibility width. -/
theorem weightedDiagonal_lowerConstant_pos {β R a b : ℝ}
    (hβ1 : β < 1) (hR : 0 < R) (hab : a < b) :
    0 < ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)) := by
  apply pos_iff_ne_zero.2
  exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos (by norm_num) β))
    (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 hab))
      (ENNReal.ofReal_ne_zero_iff.2 (one_div_pos.2 (weightedTraceConstant_pos hβ1 hR))))

/-- Finite weighted coordinate derivatives give a finite weighted
transverse derivative, on any measurable or nonmeasurable region. -/
theorem integrable_particleDifference_sq {β : ℝ} {s : Set (Tuple 2)}
    {dx dy : Tuple 2 → ℝ} (hdx : Measurable dx) (hdy : Measurable dy)
    (hix : IntegrableOn (fun q => dx q ^ 2 * |q 0 - q 1| ^ β) s)
    (hiy : IntegrableOn (fun q => dy q ^ 2 * |q 0 - q 1| ^ β) s) :
    IntegrableOn (fun q => (dx q - dy q) ^ 2 * |q 0 - q 1| ^ β) s := by
  have hbound := (hix.add hiy).const_mul 2
  have hm : Measurable (fun q => (dx q - dy q) ^ 2 * |q 0 - q 1| ^ β) := by fun_prop
  apply hbound.mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro q
  have hw : 0 ≤ |q 0 - q 1| ^ β := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
  have hs : (dx q - dy q) ^ 2 ≤ 2 * (dx q ^ 2 + dy q ^ 2) := by
    nlinarith [sq_nonneg (dx q + dy q)]
  calc
    (dx q - dy q) ^ 2 * |q 0 - q 1| ^ β ≤
      (2 * (dx q ^ 2 + dy q ^ 2)) * |q 0 - q 1| ^ β := mul_le_mul_of_nonneg_right hs hw
    _ = _ := by simp only [Pi.add_apply]; ring

/-- On the positive separation strip the pair weight never vanishes.
Thus a weighted-a.e. original admissibility hypothesis supplies the
Lebesgue-a.e. input to the coordinate pullback. -/
theorem ae_particlePositiveStrip_of_weighted_ae {β a b ε : ℝ} {P : Tuple 2 → Prop}
    (hweighted : ∀ᵐ q ∂((volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))).withDensity
      (fun q => ENNReal.ofReal (|q 0 - q 1| ^ β))), P q) :
    ∀ᵐ q ∂(volume.restrict (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))), P q := by
  have hm : Measurable (fun q : Tuple 2 => ENNReal.ofReal (|q 0 - q 1| ^ β)) := by fun_prop
  rw [ae_withDensity_iff hm] at hweighted
  filter_upwards [hweighted, ae_restrict_mem
    (measurable_diagonalPairCenter (measurableSet_Icc.prod measurableSet_Ioc))] with q hq hmem
  apply hq
  apply ENNReal.ofReal_ne_zero_iff.2
  have ht := hmem.2.1
  have he := diagonalPairUncenter_weight β (diagonalPairCenter q)
  simp only [diagonalPairUncenter_center] at he
  rw [he]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) β)
    (Real.rpow_pos_of_pos (abs_pos.2 ht.ne') β)

/-- Full original weighted graph convergence of smooth approximants gives
Lemma 3.2's local square lower bound. The limit fields `dx,dy` and their
weighted integrability/graph convergence are explicit; sector and global
closed-form identifications are not postulated by this theorem. -/
theorem weightedDiagonal_square_lowerBound_of_fullGraphLimit {β R a b l r ε : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hl : l < a - R) (hr : b + R < r)
    {f dx dy : Tuple 2 → ℝ} {u : ℕ → Tuple 2 → ℝ}
    (hf : Measurable f) (hdx : Measurable dx) (hdy : Measurable dy)
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (hix : IntegrableOn (fun q => dx q ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hiy : IntegrableOn (fun q => dy q ^ 2 * |q 0 - q 1| ^ β)
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hiDiff : ∀ n,
      IntegrableOn (fun q => (fderiv ℝ (u n) q (Pi.single 0 1) - dx q) ^ 2 * |q 0 - q 1| ^ β)
        (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)) ∧
      IntegrableOn (fun q => (fderiv ℝ (u n) q (Pi.single 1 1) - dy q) ^ 2 * |q 0 - q 1| ^ β)
        (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Icc (-R) R)))
    (hconv : Tendsto (fun n => particleGradientStripEnergy β R a b
      (fun q => u n q - f q)
      (fun q => fderiv ℝ (u n) q (Pi.single 0 1) - dx q)
      (fun q => fderiv ℝ (u n) q (Pi.single 1 1) - dy q)) atTop (𝓝 0))
    (hlower : ∀ᵐ q ∂((volume.restrict
      (diagonalPairCenter ⁻¹' (Icc a b ×ˢ Ioc 0 ε))).withDensity
      (fun q => ENNReal.ofReal (|q 0 - q 1| ^ β))), 1 ≤ f q) :
    ENNReal.ofReal (2 ^ β) *
      (ENNReal.ofReal (b - a) * ENNReal.ofReal (1 / weightedTraceConstant β R)) ≤
      ∫⁻ q in univ.pi (fun _ : Fin 2 => Ioo l r),
        ENNReal.ofReal ((f q ^ 2 + dx q ^ 2 + dy q ^ 2) * |q 0 - q 1| ^ β) := by
  apply weightedDiagonal_square_lowerBound_of_particleGraphLimit hβ0 hβ1 hR hε hεR hl hr hf hdx hdy hu
  · exact integrable_particleDifference_sq hdx hdy hix hiy
  · intro n
    have hmx : Measurable (fun q => fderiv ℝ (u n) q (Pi.single 0 1) - dx q) :=
      (((hu n).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable.sub hdx
    have hmy : Measurable (fun q => fderiv ℝ (u n) q (Pi.single 1 1) - dy q) :=
      (((hu n).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable.sub hdy
    have hh := integrable_particleDifference_sq hmx hmy (hiDiff n).1 (hiDiff n).2
    convert hh using 1
    funext q
    unfold particleTransverseDerivative
    ring
  · exact tendsto_particleTransverseGraphErrors_of_gradientErrors hconv
  · exact ae_particlePositiveStrip_of_weighted_ae hlower

end
end CollisionNoncollision
