module

public import SineBetaDLR.ReducedPalm
public import SineBetaDLR.CountConcentration
public import SineBetaDLR.DilationLaws
public import SineBetaDLR.SortedConfiguration
public import SineBetaDLR.CyclicGapWrapping
public import SineBetaDLR.CandidatePeriodicErrorMoment
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Counted uniform choice in the observed box, with a dummy zero root in
the empty sector. Every counted occurrence has equal probability. -/
def ordinaryBoxRootKernel (L : ℝ) : Kernel Configuration ℝ where
  toFun γ := if γ.count (box L) = 0 then Measure.dirac 0 else
    (γ.count (box L) : ℝ≥0∞)⁻¹ • γ.measure.restrict (box L)
  measurable' := by
    have hn := Configuration.measurable_count (measurableSet_box L)
    apply Measurable.ite (measurableSet_eq_fun hn measurable_const) measurable_const
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hi : Measurable (fun γ : Configuration => (γ.count (box L) : ℝ≥0∞)⁻¹) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)⁻¹)).comp hn
    have hm := (Measure.measurable_coe hA).comp (restrictedCountKernel (box L) (measurableSet_box L)).measurable
    exact hi.mul hm

instance boxRestrictedCountKernel_sFinite (L : ℝ) :
    IsSFiniteKernel (restrictedCountKernel (box L) (measurableSet_box L)) :=
  restrictedCountKernel_sFinite (measurableSet_box L) (isBounded_box L)

instance ordinaryBoxRootKernel_isMarkov (L : ℝ) : IsMarkovKernel (ordinaryBoxRootKernel L) := by
  constructor
  intro γ
  constructor
  change (if γ.count (box L) = 0 then Measure.dirac (0 : ℝ) else
    (γ.count (box L) : ℝ≥0∞)⁻¹ • γ.measure.restrict (box L)) univ = 1
  by_cases hn : γ.count (box L) = 0
  · simp [hn]
  · rw [ite_eq_right hn, Measure.smul_apply, Measure.restrict_apply_univ,
      γ.measure_eq_count (measurableSet_box L) (isBounded_box L), smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn) (by simp)

private theorem measurable_nat_select_root {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : α → ℕ} (hn : Measurable n) {f : ℕ → α → β} (hf : ∀ N, Measurable (f N)) :
    Measurable (fun a => f (n a) a) := by
  intro U hU
  have hPre : (fun a => f (n a) a) ⁻¹' U =
      ⋃ N : ℕ, n ⁻¹' {N} ∩ f N ⁻¹' U := by
    ext a
    constructor
    · intro ha
      exact mem_iUnion.mpr ⟨n a, rfl, ha⟩
    · intro ha
      obtain ⟨N, hN, hF⟩ := mem_iUnion.mp ha
      change n a = N at hN
      simpa only [mem_preimage, hN] using hF
  rw [hPre]
  exact MeasurableSet.iUnion (fun N => (hn (measurableSet_singleton N)).inter (hf N hU))

/-- The actual ordinary rooted configuration: restrict, remove the selected
occurrence, recenter, and rescale by observed count divided by length. -/
def ordinaryRootedConfiguration (L : ℝ) (hL : 0 < L) (p : Configuration × ℝ) : Configuration :=
  if hN : 0 < p.1.count (box L) then
    (Configuration.reducedRoot (p.1.restrict (box L) (measurableSet_box L), p.2)).dilate
      ((p.1.count (box L) : ℝ)/L) (div_pos (Nat.cast_pos.mpr hN) hL)
  else Configuration.empty

theorem measurable_ordinaryRootedConfiguration {L : ℝ} (hL : 0 < L) :
    Measurable (ordinaryRootedConfiguration L hL) := by
  let f : ℕ → (Configuration × ℝ) → Configuration := fun N p =>
    if hN : 0 < N then
      (Configuration.reducedRoot (p.1.restrict (box L) (measurableSet_box L),p.2)).dilate
        ((N : ℝ)/L) (div_pos (Nat.cast_pos.mpr hN) hL)
    else Configuration.empty
  have hm (N : ℕ) : Measurable (f N) := by
    by_cases hN : 0 < N
    · simp only [f, dite_eq_left hN]
      exact (Configuration.measurable_dilate _).comp
        (Configuration.measurable_reducedRoot.comp
          (((Configuration.measurable_restrict (measurableSet_box L)).comp measurable_fst).prodMk measurable_snd))
    · simp only [f, dite_eq_right hN]
      exact measurable_const
  exact measurable_nat_select_root
    ((Configuration.measurable_count (measurableSet_box L)).comp measurable_fst) hm

@[simp] theorem ordinaryRootedConfiguration_of_count_zero {L : ℝ} (hL : 0 < L)
    {γ : Configuration} (hγ : γ.count (box L) = 0) (x : ℝ) :
    ordinaryRootedConfiguration L hL (γ,x) = Configuration.empty := by
  simp [ordinaryRootedConfiguration, hγ]

/-- First sample the original configuration, then a counted uniform root. -/
def ordinaryBoxRootJoint (P : PointProcess) (L : ℝ) : Measure (Configuration × ℝ) :=
  (P : Measure Configuration) ⊗ₘ ordinaryBoxRootKernel L

instance ordinaryBoxRootJoint_isProbability (P : PointProcess) (L : ℝ) :
    IsProbabilityMeasure (ordinaryBoxRootJoint P L) := by
  unfold ordinaryBoxRootJoint
  infer_instance

/-- The ordinary rooted probability law, with the empty configuration in
the zero-count sector. No size bias is imposed on the sampled configuration. -/
def ordinaryRootedLaw (P : PointProcess) (L : ℝ) (hL : 0 < L) : Measure Configuration :=
  (ordinaryBoxRootJoint P L).map (ordinaryRootedConfiguration L hL)

instance ordinaryRootedLaw_isProbability (P : PointProcess) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (ordinaryRootedLaw P L hL) := by
  unfold ordinaryRootedLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_ordinaryRootedConfiguration hL).aemeasurable).mpr inferInstance

/-- The Campbell comparison measure uses inverse length rather than inverse
observed count. -/
def lengthNormalizedBoxCampbellMeasure (P : PointProcess) (L : ℝ) :
    Measure (Configuration × ℝ) :=
  (ENNReal.ofReal L)⁻¹ • ((P : Measure Configuration) ⊗ₘ
    restrictedCountKernel (box L) (measurableSet_box L))

/-- The same finite rooted map applied to the length-normalized Campbell law. -/
def lengthNormalizedRootedLaw (P : PointProcess) (L : ℝ) (hL : 0 < L) : Measure Configuration :=
  (lengthNormalizedBoxCampbellMeasure P L).map (ordinaryRootedConfiguration L hL)

theorem lengthNormalizedBoxCampbellMeasure_isProbability {P : PointProcess}
    (hI : UnitIntensity P) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (lengthNormalizedBoxCampbellMeasure P L) := by
  constructor
  rw [lengthNormalizedBoxCampbellMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.compProd_apply MeasurableSet.univ]
  change (ENNReal.ofReal L)⁻¹ * (∫⁻ γ, (γ.measure.restrict (box L)) univ ∂(P : Measure Configuration)) = 1
  simp_rw [Measure.restrict_apply_univ]
  rw [hI (box L) (measurableSet_box L) (isBounded_box L), box_of_pos hL, Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hL) ENNReal.ofReal_ne_top

theorem lengthNormalizedRootedLaw_isProbability {P : PointProcess}
    (hI : UnitIntensity P) {L : ℝ} (hL : 0 < L) :
    IsProbabilityMeasure (lengthNormalizedRootedLaw P L hL) := by
  let := lengthNormalizedBoxCampbellMeasure_isProbability hI hL
  unfold lengthNormalizedRootedLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_ordinaryRootedConfiguration hL).aemeasurable).mpr inferInstance

/-- Exact ordinary sampling formula for every nonnegative Borel statistic. -/
theorem lintegral_ordinaryRootedLaw (P : PointProcess) {L : ℝ} (hL : 0 < L)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ η, F η ∂ordinaryRootedLaw P L hL) =
      ∫⁻ γ, if γ.count (box L) = 0 then F Configuration.empty else
        (γ.count (box L) : ℝ≥0∞)⁻¹ *
          ∫⁻ x in box L, F (ordinaryRootedConfiguration L hL (γ,x)) ∂γ.measure
        ∂(P : Measure Configuration) := by
  rw [ordinaryRootedLaw, lintegral_map hF (measurable_ordinaryRootedConfiguration hL),
    ordinaryBoxRootJoint]
  rw [Measure.lintegral_compProd (f := fun p => F (ordinaryRootedConfiguration L hL p))
    (hF.comp (measurable_ordinaryRootedConfiguration hL))]
  apply lintegral_congr
  intro γ
  change (∫⁻ x, F (ordinaryRootedConfiguration L hL (γ,x))
    ∂(if γ.count (box L) = 0 then Measure.dirac 0 else
      (γ.count (box L) : ℝ≥0∞)⁻¹ • γ.measure.restrict (box L))) = _
  by_cases hn : γ.count (box L) = 0
  · simp only [ite_eq_left hn, ordinaryRootedConfiguration_of_count_zero hL hn]
    simp
  · rw [ite_eq_right hn, ite_eq_right hn, lintegral_smul_measure, smul_eq_mul]

/-- Multiplication by the observed count/length ratio removes the ordinary
root normalization, including the empty sector. -/
theorem ordinaryBoxRootKernel_weight {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    ENNReal.ofReal (boxCountRatio L γ) • ordinaryBoxRootKernel L γ =
      (ENNReal.ofReal L)⁻¹ • γ.measure.restrict (box L) := by
  have hn := γ.measure_eq_count (measurableSet_box L) (isBounded_box L)
  by_cases hN : γ.count (box L) = 0
  · have hz : γ.measure.restrict (box L) = 0 := by
      apply Measure.restrict_eq_zero.mpr
      simpa only [hN, Nat.cast_zero] using hn
    simp [boxCountRatio, hN, hz]
  · change ENNReal.ofReal (boxCountRatio L γ) •
      (if γ.count (box L) = 0 then Measure.dirac (0 : ℝ) else
        (γ.count (box L) : ℝ≥0∞)⁻¹ • γ.measure.restrict (box L)) = _
    rw [ite_eq_right hN, smul_smul, boxCountRatio,
      ENNReal.ofReal_div_of_pos hL, ENNReal.ofReal_natCast, div_eq_mul_inv]
    congr 1
    rw [mul_comm (γ.count (box L) : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast hN) (by simp), mul_one]

/-- The Campbell comparison is exactly the size bias of ordinary rooting
by observed count divided by length. -/
theorem lengthNormalizedBoxCampbellMeasure_eq_withDensity (P : PointProcess)
    {L : ℝ} (hL : 0 < L) :
    lengthNormalizedBoxCampbellMeasure P L =
      (ordinaryBoxRootJoint P L).withDensity (fun p => ENNReal.ofReal (boxCountRatio L p.1)) := by
  have hD : Measurable (fun p : Configuration × ℝ => ENNReal.ofReal (boxCountRatio L p.1)) :=
    (measurable_boxCountRatio L).ennreal_ofReal.comp measurable_fst
  apply Measure.ext_of_lintegral
  intro G hG
  rw [lengthNormalizedBoxCampbellMeasure, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_compProd hG,
    lintegral_withDensity_eq_lintegral_mul (ordinaryBoxRootJoint P L)
      (f := fun p => ENNReal.ofReal (boxCountRatio L p.1))
      hD hG,
    ordinaryBoxRootJoint,
    Measure.lintegral_compProd
      (hD.mul hG)]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (hG.lintegral_kernel_prod_right' (κ := restrictedCountKernel (box L) (measurableSet_box L)))]
  apply lintegral_congr
  intro γ
  have hGγ : Measurable (fun x : ℝ => G (γ,x)) := hG.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hGγ]
  change (ENNReal.ofReal L)⁻¹ * (∫⁻ x, G (γ,x) ∂γ.measure.restrict (box L)) = _
  calc
    _ = ∫⁻ x, G (γ,x) ∂((ENNReal.ofReal L)⁻¹ • γ.measure.restrict (box L)) := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ x, G (γ,x) ∂(ENNReal.ofReal (boxCountRatio L γ) • ordinaryBoxRootKernel L γ) := by
      rw [ordinaryBoxRootKernel_weight hL]
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- Ordinary rooting keeps the original configuration marginal unchanged. -/
@[simp] theorem ordinaryBoxRootJoint_fst (P : PointProcess) (L : ℝ) :
    (ordinaryBoxRootJoint P L).fst = (P : Measure Configuration) :=
  Measure.fst_compProd _ _

/-- Exact scalar expectation under the ordinary joint law. -/
theorem lintegral_ordinaryBoxRootJoint_fst (P : PointProcess) (L : ℝ)
    {f : Configuration → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p.1 ∂ordinaryBoxRootJoint P L) = ∫⁻ γ, f γ ∂(P : Measure Configuration) := by
  rw [← ordinaryBoxRootJoint_fst P L]
  exact (lintegral_map hf measurable_fst).symm

/-- Unit intensity gives mean count/length ratio exactly one. -/
theorem lintegral_boxCountRatio_eq_one {P : PointProcess} (hI : UnitIntensity P)
    {L : ℝ} (hL : 0 < L) :
    (∫⁻ γ, ENNReal.ofReal (boxCountRatio L γ) ∂(P : Measure Configuration)) = 1 := by
  have he (γ : Configuration) : ENNReal.ofReal (boxCountRatio L γ) =
      (ENNReal.ofReal L)⁻¹ * γ.measure (box L) := by
    rw [boxCountRatio, ENNReal.ofReal_div_of_pos hL, ENNReal.ofReal_natCast,
      γ.measure_eq_count (measurableSet_box L) (isBounded_box L), div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [lintegral_const_mul _ (Configuration.measurable_apply (measurableSet_box L)),
    hI (box L) (measurableSet_box L) (isBounded_box L), box_of_pos hL, Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hL) ENNReal.ofReal_ne_top

theorem integrable_boxCountRatio {P : PointProcess} (hI : UnitIntensity P)
    {L : ℝ} (hL : 0 < L) : Integrable (boxCountRatio L) (P : Measure Configuration) := by
  apply (lintegral_ofReal_ne_top_iff_integrable (measurable_boxCountRatio L).aestronglyMeasurable
    (ae_of_all _ (boxCountRatio_nonneg hL))).mp
  rw [lintegral_boxCountRatio_eq_one hI hL]
  exact ENNReal.one_ne_top

theorem integrable_ordinaryBoxRootJoint_fst (P : PointProcess) (L : ℝ)
    {f : Configuration → ℝ} (hf : Measurable f) (hi : Integrable f (P : Measure Configuration)) :
    Integrable (fun p => f p.1) (ordinaryBoxRootJoint P L) := by
  have hi' : Integrable f ((ordinaryBoxRootJoint P L).map Prod.fst) := by
    change Integrable f (ordinaryBoxRootJoint P L).fst
    rw [ordinaryBoxRootJoint_fst]
    exact hi
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp hi'

theorem integral_ordinaryBoxRootJoint_fst (P : PointProcess) (L : ℝ)
    {f : Configuration → ℝ} (hf : Measurable f) :
    (∫ p, f p.1 ∂ordinaryBoxRootJoint P L) = ∫ γ, f γ ∂(P : Measure Configuration) := by
  rw [← ordinaryBoxRootJoint_fst P L]
  exact (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm

/-- Dilation preserves the multiplicity of the selected occurrence. -/
theorem Configuration.dilate_singleton_mass (γ : Configuration) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (γ.dilate a ha).measure {a*x} = γ.measure {x} := by
  change (γ.measure.map (fun y : ℝ => a*y)) {a*x} = _
  have hf : Measurable (fun y : ℝ => a*y) := measurable_id.const_mul a
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  congr 1
  ext y
  simp only [mem_preimage, mem_singleton_iff]
  exact mul_left_cancel_iff_of_pos ha

/-- Removing a counted occurrence commutes with positive dilation. -/
theorem Configuration.eraseAtom_dilate_of_atom (γ : Configuration) {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 1 ≤ γ.measure {x}) :
    (γ.dilate a ha).eraseAtom (a*x) = (γ.eraseAtom x).dilate a ha := by
  have hx' : 1 ≤ (γ.dilate a ha).measure {a*x} := by rw [Configuration.dilate_singleton_mass]; exact hx
  have hl := (γ.dilate a ha).eraseAtom_measure_add_dirac hx'
  have hr : ((γ.eraseAtom x).dilate a ha).measure + Measure.dirac (a*x) = (γ.dilate a ha).measure := by
    change (γ.eraseAtom x).measure.map (fun y : ℝ => a*y) + Measure.dirac (a*x) =
      γ.measure.map (fun y : ℝ => a*y)
    have hf : Measurable (fun y : ℝ => a*y) := measurable_id.const_mul a
    rw [← Measure.map_dirac' hf x,
      ← Measure.map_add _ _ hf, γ.eraseAtom_measure_add_dirac hx]
  apply Configuration.ext_measure
  apply Measure.ext
  intro B hB
  have he := congrArg (fun μ : Measure ℝ => μ B) (hl.trans hr.symm)
  simp only [Measure.add_apply] at he
  apply (ENNReal.add_right_inj (measure_ne_top (Measure.dirac (a*x)) B)).mp
  simpa only [add_comm] using he

/-- Recenter at the dilated root or dilate the recentered configuration. -/
theorem Configuration.translate_dilate (γ : Configuration) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (γ.dilate a ha).translate (a*x) = (γ.translate x).dilate a ha := by
  apply Configuration.ext_measure
  change (γ.measure.map (fun y : ℝ => a*y)).map (fun y : ℝ => y-a*x) =
    (γ.measure.map (fun y : ℝ => y-x)).map (fun y : ℝ => a*y)
  have hf : Measurable (fun y : ℝ => a*y) := measurable_id.const_mul a
  have hg : Measurable (fun y : ℝ => y-a*x) := measurable_id.sub_const _
  have hh : Measurable (fun y : ℝ => y-x) := measurable_id.sub_const _
  rw [Measure.map_map hg hf, Measure.map_map hf hh]
  congr 1
  funext y
  dsimp
  ring

/-- Reduced rooting commutes with positive dilation at every counted root. -/
theorem Configuration.reducedRoot_dilate_of_atom (γ : Configuration) {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 1 ≤ γ.measure {x}) :
    Configuration.reducedRoot (γ.dilate a ha,a*x) =
      (Configuration.reducedRoot (γ,x)).dilate a ha := by
  rw [Configuration.reducedRoot, Configuration.eraseAtom_dilate_of_atom γ ha hx,
    Configuration.translate_dilate]
  rfl

/-- Counted uniform rooting is exactly uniform rooting by sorted rank for
a finite simple configuration. -/
theorem uniformSortedRootLaw_eq_counted {n : ℕ} (γ : Configuration) {s : Set ℝ}
    (hs : MeasurableSet s) (hi : γ ∈ Configuration.Inside s)
    (hn : γ.measure s = n) (hγ : γ.Simple) :
    (uniformRootRankMeasure n).map (fun J => Configuration.reducedRoot (γ,sortedCoordinates n γ J)) =
      ((n : ℝ≥0∞)⁻¹ • γ.measure).map (fun x => Configuration.reducedRoot (γ,x)) := by
  have hm : Measurable (fun x : ℝ => Configuration.reducedRoot (γ,x)) :=
    Configuration.measurable_reducedRoot.comp measurable_prodMk_left
  have htuple := congrArg Configuration.measure (ofTuple_sortedCoordinates γ hs hi hn hγ)
  change (Configuration.ofTuple (sortedCoordinates n γ)).measure = γ.measure at htuple
  rw [uniformRootRankMeasure, Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.count, Measure.sum_fintype,
    Measure.map_finset_sum (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ hm.aemeasurable, ← htuple]
  change _ = (n : ℝ≥0∞)⁻¹ • (∑ J : Fin n, Measure.dirac (sortedCoordinates n γ J)).map _
  rw [Measure.map_finset_sum hm.aemeasurable]
  simp only [Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' hm]

/-- The conditional ordinary root law is counted rooting of the actual
neutralized restriction. This identifies the scaling convention at the seam. -/
theorem ordinaryBoxRootKernel_map_eq_neutral_countedRoot {L : ℝ} (hL : 0 < L)
    (γ : Configuration) (hN : 0 < γ.count (box L)) :
    (ordinaryBoxRootKernel L γ).map (fun x => ordinaryRootedConfiguration L hL (γ,x)) =
      ((γ.count (box L) : ℝ≥0∞)⁻¹ • (candidateNeutralConfiguration L hL γ).measure).map
        (fun x => Configuration.reducedRoot (candidateNeutralConfiguration L hL γ,x)) := by
  let η := γ.restrict (box L) (measurableSet_box L)
  let a := (γ.count (box L) : ℝ)/L
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hN) hL
  have hR : Measurable (fun x : ℝ => ordinaryRootedConfiguration L hL (γ,x)) :=
    (measurable_ordinaryRootedConfiguration hL).comp measurable_prodMk_left
  have hQ : Measurable (fun x : ℝ => Configuration.reducedRoot (η.dilate a ha,x)) :=
    Configuration.measurable_reducedRoot.comp measurable_prodMk_left
  have hmul : Measurable (fun x : ℝ => a*x) := measurable_id.const_mul a
  have hneutral : candidateNeutralConfiguration L hL γ = η.dilate a ha := by
    simp only [candidateNeutralConfiguration, dite_eq_left hN]
    rfl
  rw [hneutral]
  change (if γ.count (box L) = 0 then Measure.dirac (0 : ℝ) else
    (γ.count (box L) : ℝ≥0∞)⁻¹ • η.measure).map _ = _
  rw [ite_eq_right (Nat.ne_of_gt hN), Measure.map_smul _ hR.aemeasurable,
    Measure.map_smul _ hQ.aemeasurable]
  congr 1
  change η.measure.map (fun x => ordinaryRootedConfiguration L hL (γ,x)) =
    (η.measure.map (fun x : ℝ => a*x)).map (fun x => Configuration.reducedRoot (η.dilate a ha,x))
  rw [Measure.map_map hQ hmul]
  apply Measure.map_congr
  filter_upwards [Measure.support_mem_ae (μ := η.measure)] with x hx
  have hx' : 1 ≤ η.measure {x} := η.one_le_measure_singleton_of_mem_support hx
  simp only [Function.comp_apply, ordinaryRootedConfiguration, dite_eq_left hN]
  exact (Configuration.reducedRoot_dilate_of_atom η ha hx').symm

/-- Except in the explicit zero-count sector, the ordinary root is an
actual counted occurrence in the observed box. -/
theorem ordinaryBoxRootJoint_ae_atom_or_count_zero (P : PointProcess) (L : ℝ) :
    ∀ᵐ p ∂ordinaryBoxRootJoint P L, p.1.count (box L) = 0 ∨
      (1 ≤ p.1.measure {p.2} ∧ p.2 ∈ box L) := by
  apply Measure.ae_compProd_of_ae_ae
    ((measurableSet_eq_fun ((Configuration.measurable_count (measurableSet_box L)).comp measurable_fst) measurable_const).union
      ((measurableSet_le measurable_const Configuration.measurable_singleton_mass).inter
        ((measurableSet_box L).preimage measurable_snd)))
  apply ae_of_all
  intro γ
  by_cases hn : γ.count (box L) = 0
  · exact ae_of_all _ (fun _ => Or.inl hn)
  · change ∀ᵐ x ∂(if γ.count (box L) = 0 then Measure.dirac (0 : ℝ) else
      (γ.count (box L) : ℝ≥0∞)⁻¹ • γ.measure.restrict (box L)), _
    rw [ite_eq_right hn]
    apply Measure.ae_smul_measure _ ((γ.count (box L) : ℝ≥0∞)⁻¹)
    filter_upwards [ae_restrict_mem (measurableSet_box L),
      ae_restrict_of_ae (Measure.support_mem_ae (μ := γ.measure))] with x hx hs
    exact Or.inr ⟨γ.one_le_measure_singleton_of_mem_support hs,hx⟩

end
end SineBetaDLR
end
