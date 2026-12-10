module

public import SineBetaDLR.OrdinaryRootedLaw
public import SineBetaDLR.VagueDilationContinuity
public import SineBetaDLR.VagueLocalConvergence
public import SineBetaDLR.VagueCountTightness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology BoundedContinuousFunction

namespace SineBetaDLR
noncomputable section

local instance ordinaryRootVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Ordinary and Campbell rooting differ only by their count/length weight,
for every bounded Borel statistic of both the configuration and its root. -/
theorem integral_ordinaryBoxRootJoint_sub_Campbell_le {P : PointProcess}
    (hI : UnitIntensity P) {L M : ℝ} (hL : 0 < L)
    {G : Configuration × ℝ → ℝ} (hG : Measurable G) (hGb : ∀ p, ‖G p‖ ≤ M) :
    |(∫ p, G p ∂ordinaryBoxRootJoint P L) -
      ∫ p, G p ∂lengthNormalizedBoxCampbellMeasure P L| ≤
      M * ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration) := by
  let μ := ordinaryBoxRootJoint P L
  let r : Configuration × ℝ → ℝ := fun p => boxCountRatio L p.1
  have hGi : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable M (ae_of_all _ hGb)
  have hri : Integrable r μ := integrable_ordinaryBoxRootJoint_fst P L
    (measurable_boxCountRatio L) (integrable_boxCountRatio hI hL)
  have hrGi : Integrable (fun p => r p*G p) μ :=
    hri.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hGb)
  have hEi : Integrable (fun p => |r p-1|) μ := (hri.sub (integrable_const 1)).abs
  have hD : Measurable (fun p : Configuration × ℝ => ENNReal.ofReal (boxCountRatio L p.1)) :=
    (measurable_boxCountRatio L).ennreal_ofReal.comp measurable_fst
  have h₂ : (∫ p, G p ∂lengthNormalizedBoxCampbellMeasure P L) = ∫ p, r p*G p ∂μ := by
    rw [lengthNormalizedBoxCampbellMeasure_eq_withDensity P hL,
      integral_withDensity_eq_integral_toReal_smul hD
        (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    exact ae_of_all _ (fun p => by
      change (ENNReal.ofReal (boxCountRatio L p.1)).toReal • G p = r p*G p
      rw [ENNReal.toReal_ofReal (boxCountRatio_nonneg hL p.1), smul_eq_mul])
  rw [h₂, ← integral_sub hGi hrGi]
  have hEnorm : ∀ p, ‖G p-r p*G p‖ ≤ M*|r p-1| := by
    intro p
    rw [show G p-r p*G p = (1-r p)*G p by ring, norm_mul, Real.norm_eq_abs,
      abs_sub_comm, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hGb p) (abs_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∫ p, ‖G p-r p*G p‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => G p-r p*G p)
    _ ≤ ∫ p, M*|r p-1| ∂μ := integral_mono (hGi.sub hrGi).norm (hEi.const_mul M) hEnorm
    _ = M * ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration) := by
      rw [integral_const_mul]
      congr 1
      exact integral_ordinaryBoxRootJoint_fst P L
        (continuous_abs.measurable.comp ((measurable_boxCountRatio L).sub_const 1))

/-- For bounded Borel tests, the ordinary-versus-Campbell error is controlled
by the first absolute count/length error, with the exact test bound. -/
theorem integral_ordinaryRootedLaw_sub_lengthNormalized_le {P : PointProcess}
    (hI : UnitIntensity P) {L M : ℝ} (hL : 0 < L) (_hM : 0 ≤ M)
    {F : Configuration → ℝ} (hF : Measurable F) (hFb : ∀ η, ‖F η‖ ≤ M) :
    |(∫ η, F η ∂ordinaryRootedLaw P L hL) -
      ∫ η, F η ∂lengthNormalizedRootedLaw P L hL| ≤
      M * ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration) := by
  rw [ordinaryRootedLaw, lengthNormalizedRootedLaw,
    integral_map (measurable_ordinaryRootedConfiguration hL).aemeasurable hF.aestronglyMeasurable,
    integral_map (measurable_ordinaryRootedConfiguration hL).aemeasurable hF.aestronglyMeasurable]
  exact integral_ordinaryBoxRootJoint_sub_Campbell_le hI hL
    (hF.comp (measurable_ordinaryRootedConfiguration hL)) (fun p => hFb _)

/-- A setwise form of the normalization comparison, applicable to bad root events. -/
theorem ordinaryBoxRootJoint_apply_le_Campbell_add_error {P : PointProcess}
    (hI : UnitIntensity P) {L : ℝ} (hL : 0 < L) {B : Set (Configuration × ℝ)}
    (hB : MeasurableSet B) :
    ordinaryBoxRootJoint P L B ≤ lengthNormalizedBoxCampbellMeasure P L B +
      ENNReal.ofReal (∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration)) := by
  let := lengthNormalizedBoxCampbellMeasure_isProbability hI hL
  have hb : ∀ p, ‖B.indicator (fun _ => (1 : ℝ)) p‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ B <;> simp [hp]
  have h := integral_ordinaryBoxRootJoint_sub_Campbell_le hI hL
    (measurable_const.indicator hB) hb
  have hone : (fun _ : Configuration × ℝ => (1 : ℝ)) = (1 : Configuration × ℝ → ℝ) := by
    funext p
    rfl
  rw [hone, integral_indicator_one hB, integral_indicator_one hB] at h
  simp only [one_mul, Measure.real] at h
  have hE : 0 ≤ ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration) :=
    integral_nonneg (fun _ => abs_nonneg _)
  calc
    _ = ENNReal.ofReal ((ordinaryBoxRootJoint P L B).toReal) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((lengthNormalizedBoxCampbellMeasure P L B).toReal +
        ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration)) :=
      ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp h).2])
    _ = _ := by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hE,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The Campbell mass outside the exact good count sector is the already
controlled size-biased count error. -/
theorem lengthNormalizedBoxCampbellMeasure_not_good_eq (P : PointProcess)
    {L : ℝ} (hL : 0 < L) :
    lengthNormalizedBoxCampbellMeasure P L {p | ¬ goodCountSector L p.1} =
      countWeightedGoodSectorError P L := by
  have hB : MeasurableSet {p : Configuration × ℝ | ¬ goodCountSector L p.1} :=
    ((measurableSet_goodCountSector L).preimage measurable_fst).compl
  have hf : Measurable (fun γ : Configuration =>
      if goodCountSector L γ then (0 : ℝ≥0∞) else ENNReal.ofReal (boxCountRatio L γ)) :=
    Measurable.ite (measurableSet_goodCountSector L) measurable_const
      (measurable_boxCountRatio L).ennreal_ofReal
  rw [lengthNormalizedBoxCampbellMeasure_eq_withDensity P hL,
    withDensity_apply _ hB, ← lintegral_indicator hB]
  calc
    _ = ∫⁻ p, (if goodCountSector L p.1 then 0 else ENNReal.ofReal (boxCountRatio L p.1))
        ∂ordinaryBoxRootJoint P L := by
      apply lintegral_congr
      intro p
      by_cases hp : goodCountSector L p.1 <;> simp [hp]
    _ = _ := lintegral_ordinaryBoxRootJoint_fst P L hf

/-- Good scales have asymptotically full Campbell mass. -/
theorem lengthNormalizedBoxCampbellMeasure_not_good_tendsto_zero {P : PointProcess}
    (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => lengthNormalizedBoxCampbellMeasure P L
      {p | ¬ goodCountSector L p.1}) atTop (𝓝 0) := by
  apply (countWeightedGoodSectorError_tendsto_zero hV).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (lengthNormalizedBoxCampbellMeasure_not_good_eq P hL).symm

/-- Under ordinary rooting the input count-sector law remains exactly `P`. -/
theorem ordinaryBoxRootJoint_not_good_eq (P : PointProcess) (L : ℝ) :
    ordinaryBoxRootJoint P L {p | ¬ goodCountSector L p.1} =
      (P : Measure Configuration) {γ | ¬ goodCountSector L γ} := by
  have h := congrArg (fun μ : Measure Configuration => μ {γ | ¬ goodCountSector L γ})
    (ordinaryBoxRootJoint_fst P L)
  have hbad : MeasurableSet {γ : Configuration | ¬ goodCountSector L γ} :=
    (measurableSet_goodCountSector L).compl
  rw [Measure.fst, Measure.map_apply measurable_fst hbad] at h
  exact h

/-- The length-normalized Campbell root coordinate is uniform Lebesgue
measure on the observed interval. -/
theorem lengthNormalizedBoxCampbellMeasure_root_mem {P : PointProcess}
    (hI : UnitIntensity P) {L : ℝ} (_hL : 0 < L) {A : Set ℝ} (hA : MeasurableSet A) :
    lengthNormalizedBoxCampbellMeasure P L {p | p.2 ∈ A} =
      (ENNReal.ofReal L)⁻¹ * volume (A ∩ box L) := by
  have hroot : MeasurableSet {p : Configuration × ℝ | p.2 ∈ A} := hA.preimage measurable_snd
  rw [lengthNormalizedBoxCampbellMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.compProd_apply hroot]
  change (ENNReal.ofReal L)⁻¹ * (∫⁻ γ, γ.measure.restrict (box L) A ∂(P : Measure Configuration)) = _
  simp_rw [Measure.restrict_apply hA]
  rw [hI (A ∩ box L) (hA.inter (measurableSet_box L))
    ((isBounded_box L).subset inter_subset_right)]

/-- A root within distance `2R` of either endpoint may see the cut after
rescaling on the good-count sector. -/
def rootBoundaryStrip (L R : ℝ) : Set ℝ := Icc 0 (2*R) ∪ Icc (L-2*R) L

theorem measurableSet_rootBoundaryStrip (L R : ℝ) : MeasurableSet (rootBoundaryStrip L R) :=
  measurableSet_Icc.union measurableSet_Icc

/-- Equation (97)'s endpoint strip contribution has the exact `4R/L` bound. -/
theorem lengthNormalizedBoxCampbellMeasure_rootBoundaryStrip_le {P : PointProcess}
    (hI : UnitIntensity P) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) :
    lengthNormalizedBoxCampbellMeasure P L {p | p.2 ∈ rootBoundaryStrip L R} ≤
      ENNReal.ofReal (4*R/L) := by
  rw [lengthNormalizedBoxCampbellMeasure_root_mem hI hL (measurableSet_rootBoundaryStrip L R)]
  calc
    _ ≤ (ENNReal.ofReal L)⁻¹ * (volume (Icc 0 (2*R)) + volume (Icc (L-2*R) L)) := by
      exact mul_le_mul' le_rfl ((measure_mono inter_subset_left).trans (measure_union_le _ _))
    _ = _ := by
      rw [Real.volume_Icc, Real.volume_Icc, sub_zero, show L-(L-2*R) = 2*R by ring,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        show 2*R+2*R = 4*R by ring, ENNReal.ofReal_div_of_pos hL, div_eq_mul_inv, mul_comm]

private theorem ordinaryRoot_sq_integral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hsq : Integrable (fun x => f x^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
  let t := ∫ x, f x ∂μ
  have h := integral_mono ((hf.const_mul (2*t)).sub (integrable_const (t^2))) hsq
    (fun x => show 2*t*f x-t^2 ≤ f x^2 by nlinarith [sq_nonneg (f x-t)])
  change (∫ x, 2*t*f x-t^2 ∂μ) ≤ ∫ x, f x^2 ∂μ at h
  rw [integral_sub (hf.const_mul (2*t)) (integrable_const (t^2)), integral_const_mul, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  dsimp [t] at h
  nlinarith

/-- The quantitative first-absolute count error from the checked linear
second-moment bound. -/
theorem integral_abs_boxCountRatio_sub_one_le_sqrt {P : PointProcess}
    (hI : UnitIntensity P) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ t : ℝ, 0 ≤ t → countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C*t))
    {L : ℝ} (hL : 0 < L) :
    (∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration)) ≤ Real.sqrt (C/L) := by
  have hb := countRatioSecondMoment_le hC hV hL
  have hm : Measurable (fun γ => (boxCountRatio L γ-1)^2) :=
    ((measurable_boxCountRatio L).sub_const 1).pow_const 2
  have hsq : Integrable (fun γ => (boxCountRatio L γ-1)^2) (P : Measure Configuration) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ (fun _ => sq_nonneg _))).mp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hsqabs : Integrable (fun γ => |boxCountRatio L γ-1|^2) (P : Measure Configuration) := by
    simpa only [sq_abs] using hsq
  have hmean := ordinaryRoot_sq_integral_le
    ((integrable_boxCountRatio hI hL).sub (integrable_const 1)).abs hsqabs
  simp only [sq_abs, Pi.sub_apply] at hmean
  have he : (∫ γ, (boxCountRatio L γ-1)^2 ∂(P : Measure Configuration)) ≤ C/L := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => sq_nonneg _)) hm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hC hL.le))
  exact Real.le_sqrt_of_sq_le (hmean.trans he)

/-- The ordinary and size-biased rooted laws become indistinguishable in
bounded test expectations under the explicit discrepancy premise. -/
theorem ordinaryRootedLaw_expectation_comparison_tendsto_zero {P : PointProcess}
    (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    {F : Configuration → ℝ} (hF : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hFb : ∀ η, ‖F η‖ ≤ M) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      |(∫ η, F η ∂ordinaryRootedLaw P L hL) -
        ∫ η, F η ∂lengthNormalizedRootedLaw P L hL| else 0) atTop (𝓝 0) := by
  obtain ⟨C,hC,hV⟩ := hV
  have hu : Tendsto (fun L : ℝ => M * Real.sqrt (C/L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.continuous_sqrt.tendsto 0 |>.comp (tendsto_id.const_div_atTop C))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun L => by split_ifs <;> positivity))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [dite_eq_left hL]
  exact (integral_ordinaryRootedLaw_sub_lengthNormalized_le hI hL hM hF hFb).trans
    (mul_le_mul_of_nonneg_left (integral_abs_boxCountRatio_sub_one_le_sqrt hI hC
      (fun t ht => by simpa only [sub_zero] using hV 0 t ht) hL) hM)

/-- Rooting the full configuration with normalized Lebesgue root-location
weight gives the Palm law exactly, before imposing the finite cut and dilation. -/
theorem lengthNormalizedBoxCampbellMeasure_map_reducedRoot {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) {L : ℝ} (hL : 0 < L) :
    (lengthNormalizedBoxCampbellMeasure P L).map Configuration.reducedRoot =
      reducedPalmMeasure P := by
  apply Measure.ext_of_lintegral
  intro F hF
  let w : ℝ → ℝ≥0∞ := (box L).indicator (fun _ => (ENNReal.ofReal L)⁻¹)
  have hw : Measurable w := measurable_const.indicator (measurableSet_box L)
  have hwnorm : ∫⁻ x, w x ∂(volume : Measure ℝ) = 1 := by
    rw [lintegral_indicator (measurableSet_box L), lintegral_const, Measure.restrict_apply_univ,
      box_of_pos hL, Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hL) ENNReal.ofReal_ne_top
  rw [lintegral_map hF Configuration.measurable_reducedRoot,
    lengthNormalizedBoxCampbellMeasure, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_compProd (f := fun p => F (Configuration.reducedRoot p))
      (hF.comp Configuration.measurable_reducedRoot)]
  have h₁ : (∫⁻ γ, ∫⁻ x, w x * F (Configuration.reducedRoot (γ,x)) ∂γ.measure
      ∂(P : Measure Configuration)) =
      (ENNReal.ofReal L)⁻¹ *
        ∫⁻ γ, ∫⁻ x in box L, F (Configuration.reducedRoot (γ,x)) ∂γ.measure
          ∂(P : Measure Configuration) := by
    calc
      _ = ∫⁻ γ, (ENNReal.ofReal L)⁻¹ *
          ∫⁻ x in box L, F (Configuration.reducedRoot (γ,x)) ∂γ.measure
            ∂(P : Measure Configuration) := by
        apply lintegral_congr
        intro γ
        have hm : Measurable (fun x : ℝ => F (Configuration.reducedRoot (γ,x))) :=
          hF.comp (Configuration.measurable_reducedRoot.comp measurable_prodMk_left)
        rw [← lintegral_const_mul _ hm]
        rw [← lintegral_indicator (measurableSet_box L)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ box L <;> simp [w, hx]
      _ = _ := lintegral_const_mul _
        ((hF.comp Configuration.measurable_reducedRoot).lintegral_kernel_prod_right'
          (κ := restrictedCountKernel (box L) (measurableSet_box L)))
  change (ENNReal.ofReal L)⁻¹ *
    (∫⁻ γ, ∫⁻ x in box L, F (Configuration.reducedRoot (γ,x)) ∂γ.measure
      ∂(P : Measure Configuration)) = _
  rw [← h₁]
  exact lintegral_campbell_rootDensity hS hI hw hwnorm hF

/-- Away from the deterministic endpoint strip, the finite restriction and
the full configuration give exactly the same reduced local root. -/
theorem Configuration.reducedRoot_restrict_box_local_eq (γ : Configuration)
    {L R x : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hx : x ∈ Icc R (L-R))
    (hAtom : 1 ≤ γ.measure {x}) :
    (Configuration.reducedRoot (γ.restrict (box L) (measurableSet_box L),x)).measure.restrict (Icc (-R) R) =
      (Configuration.reducedRoot (γ,x)).measure.restrict (Icc (-R) R) := by
  let η := γ.restrict (box L) (measurableSet_box L)
  have hxbox : x ∈ box L := by
    rw [box_of_pos hL]
    constructor <;> linarith [hx.1,hx.2]
  have hAtom' : 1 ≤ η.measure {x} := by
    change 1 ≤ γ.measure.restrict (box L) {x}
    rw [Measure.restrict_apply (measurableSet_singleton x),
      inter_eq_left.mpr (singleton_subset_iff.mpr hxbox)]
    exact hAtom
  have hf : Measurable (fun y : ℝ => y-x) := measurable_id.sub_const x
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  change ((η.eraseAtom x).measure.map (fun y : ℝ => y-x)) (A ∩ Icc (-R) R) =
    ((γ.eraseAtom x).measure.map (fun y : ℝ => y-x)) (A ∩ Icc (-R) R)
  rw [Measure.map_apply hf (hA.inter measurableSet_Icc),
    Measure.map_apply hf (hA.inter measurableSet_Icc)]
  have hpre : MeasurableSet ((fun y : ℝ => y-x) ⁻¹' (A ∩ Icc (-R) R)) :=
    (hA.inter measurableSet_Icc).preimage hf
  have hsub : (fun y : ℝ => y-x) ⁻¹' (A ∩ Icc (-R) R) ⊆ box L := by
    intro y hy
    rw [box_of_pos hL]
    have hy' : y-x ∈ Icc (-R) R := hy.2
    constructor <;> linarith [hy'.1,hy'.2,hx.1,hx.2]
  simp only [Configuration.eraseAtom, ite_eq_left hAtom', ite_eq_left hAtom]
  rw [Measure.sub_apply hpre (η.dirac_le_of_one_le_singleton hAtom'),
    Measure.sub_apply hpre (γ.dirac_le_of_one_le_singleton hAtom)]
  change (γ.measure.restrict (box L)) _ - _ = _
  rw [Measure.restrict_apply hpre, inter_eq_left.mpr hsub]

/-- The first absolute count/length error vanishes. -/
theorem integral_abs_boxCountRatio_sub_one_tendsto_zero {P : PointProcess}
    (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P) :
    Tendsto (fun L : ℝ => ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hV⟩ := hV
  have hu : Tendsto (fun L : ℝ => Real.sqrt (C/L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, id_eq] using
      Real.continuous_sqrt.tendsto 0 |>.comp (tendsto_id.const_div_atTop C)
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) _ hu
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact integral_abs_boxCountRatio_sub_one_le_sqrt hI hC
    (fun t ht => by simpa only [sub_zero] using hV 0 t ht) hL

/-- The full configuration rooted by an ordinary uniform box root. -/
def ordinaryFullRootedProcess (P : PointProcess) (L : ℝ) : PointProcess :=
  ⟨(ordinaryBoxRootJoint P L).map Configuration.reducedRoot, inferInstance⟩

/-- Before the finite cut and neutral rescaling, ordinary rooting converges
weakly to the reduced Palm law. -/
theorem tendsto_ordinaryFullRootedProcess {P : PointProcess} (hS : IsStationary P)
    (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P) :
    Tendsto (ordinaryFullRootedProcess P) atTop (𝓝 (reducedPalm P hI)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
  intro F
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have hu : Tendsto (fun L : ℝ => ‖F‖ *
      ∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (integral_abs_boxCountRatio_sub_one_tendsto_zero hI hV)
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hu
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hm : Measurable (fun p : Configuration × ℝ => F (Configuration.reducedRoot p)) :=
    F.continuous.measurable.comp Configuration.measurable_reducedRoot
  have h := integral_ordinaryBoxRootJoint_sub_Campbell_le hI hL hm
    (fun p => F.norm_coe_le_norm (Configuration.reducedRoot p))
  have hPalm : (∫ p, F (Configuration.reducedRoot p) ∂lengthNormalizedBoxCampbellMeasure P L) =
      ∫ η, F η ∂reducedPalmMeasure P := by
    rw [← lengthNormalizedBoxCampbellMeasure_map_reducedRoot hS hI hL,
      integral_map Configuration.measurable_reducedRoot.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  rw [hPalm] at h
  change dist (∫ η, F η ∂((ordinaryBoxRootJoint P L).map Configuration.reducedRoot))
    (∫ η, F η ∂reducedPalmMeasure P) ≤ _
  rw [integral_map Configuration.measurable_reducedRoot.aemeasurable F.continuous.measurable.aestronglyMeasurable,
    Real.dist_eq]
  exact h

/-- Endpoint roots have vanishing ordinary probability as well as vanishing
length-normalized Campbell mass. -/
theorem ordinaryBoxRootJoint_rootBoundaryStrip_tendsto_zero {P : PointProcess}
    (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun L : ℝ => ordinaryBoxRootJoint P L {p | p.2 ∈ rootBoundaryStrip L R})
      atTop (𝓝 0) := by
  have hu : Tendsto (fun L : ℝ => ENNReal.ofReal (4*R/L) +
      ENNReal.ofReal (∫ γ, |boxCountRatio L γ-1| ∂(P : Measure Configuration))) atTop (𝓝 0) := by
    simpa using ((ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_id.const_div_atTop (4*R))).add
      ((ENNReal.continuous_ofReal.tendsto 0).comp (integral_abs_boxCountRatio_sub_one_tendsto_zero hI hV))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (ordinaryBoxRootJoint_apply_le_Campbell_add_error hI hL
    ((measurableSet_rootBoundaryStrip L R).preimage measurable_snd)).trans
      (add_le_add (lengthNormalizedBoxCampbellMeasure_rootBoundaryStrip_le hI hL hR) le_rfl)

private theorem root_central_of_not_strip {L R x : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hx : x ∈ box L) (hn : x ∉ rootBoundaryStrip L R) : x ∈ Icc R (L-R) := by
  rw [box_of_pos hL] at hx
  change ¬(x ∈ Icc 0 (2*R) ∨ x ∈ Icc (L-2*R) L) at hn
  constructor
  · by_contra h
    exact hn (Or.inl ⟨hx.1,by linarith⟩)
  · by_contra h
    exact hn (Or.inr ⟨by linarith,hx.2⟩)

/-- A good interior root sees the same compact test whether the finite cut
is imposed before neutral dilation or the full rooted configuration is dilated. -/
theorem ordinaryRootedConfiguration_test_eq_full_dilate (f : Configuration.VagueTest)
    {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (γ : Configuration) (x : ℝ)
    (hN : 0 < γ.count (box L)) (ha : (1/2 : ℝ) ≤ boxCountRatio L γ)
    (hx : x ∈ Icc R (L-R)) (hAtom : 1 ≤ γ.measure {x})
    (hz : ∀ y ∉ Icc (-R) R, f.val (boxCountRatio L γ*y) = 0) :
    (∫ y, f.val y ∂(ordinaryRootedConfiguration L hL (γ,x)).measure) =
      ∫ y, f.val y ∂((Configuration.reducedRoot (γ,x)).dilate
        (boxCountRatio L γ) (by linarith : 0 < boxCountRatio L γ)).measure := by
  let η := Configuration.reducedRoot (γ.restrict (box L) (measurableSet_box L),x)
  let ζ := Configuration.reducedRoot (γ,x)
  let a := boxCountRatio L γ
  have ha' : 0 < a := by dsimp [a]; linarith
  have hm : Measurable (fun y : ℝ => a*y) := measurable_id.const_mul a
  have hEq := Configuration.reducedRoot_restrict_box_local_eq γ hL hR hx hAtom
  have hInt : (∫ y, f.val (a*y) ∂η.measure) = ∫ y, f.val (a*y) ∂ζ.measure := by
    calc
      _ = ∫ y in Icc (-R) R, f.val (a*y) ∂η.measure :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ = ∫ y in Icc (-R) R, f.val (a*y) ∂ζ.measure := by rw [hEq]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hz
  simp only [ordinaryRootedConfiguration, dite_eq_left hN]
  change (∫ y, f.val y ∂(η.dilate a ha').measure) = ∫ y, f.val y ∂(ζ.dilate a ha').measure
  rw [show (∫ y, f.val y ∂(η.dilate a ha').measure) = ∫ y, f.val (a*y) ∂η.measure from
      integral_map hm.aemeasurable f.property.1.aestronglyMeasurable,
    show (∫ y, f.val y ∂(ζ.dilate a ha').measure) = ∫ y, f.val (a*y) ∂ζ.measure from
      integral_map hm.aemeasurable f.property.1.aestronglyMeasurable]
  exact hInt

/-- The ordinary rooted map extended by the empty configuration outside the
positive-length regime. -/
def ordinaryRootedMap (L : ℝ) (p : Configuration × ℝ) : Configuration :=
  if hL : 0 < L then ordinaryRootedConfiguration L hL p else Configuration.empty

theorem measurable_ordinaryRootedMap (L : ℝ) : Measurable (ordinaryRootedMap L) := by
  change Measurable (fun p => if hL : 0 < L then ordinaryRootedConfiguration L hL p else Configuration.empty)
  by_cases hL : 0 < L
  · simp only [dite_eq_left hL]
    exact measurable_ordinaryRootedConfiguration hL
  · simp only [dite_eq_right hL]
    exact measurable_const

/-- Coupling the full reduced root and the actual finite neutral ordinary root. -/
def ordinaryRootedComparisonCoupling (P : PointProcess) (L : ℝ) :
    ProbabilityMeasure (Configuration × Configuration) :=
  ⟨(ordinaryBoxRootJoint P L).map (fun p =>
    (Configuration.reducedRoot p,ordinaryRootedMap L p)),inferInstance⟩

/-- Ordinary finite-cut neutral rooted probability, extended by the empty
law for nonpositive lengths. -/
def ordinaryRootedExtendedProcess (P : PointProcess) (L : ℝ) : PointProcess :=
  ⟨(ordinaryBoxRootJoint P L).map (ordinaryRootedMap L),inferInstance⟩

theorem ordinaryRootedExtendedProcess_of_pos (P : PointProcess) {L : ℝ} (hL : 0 < L) :
    (ordinaryRootedExtendedProcess P L : Measure Configuration) = ordinaryRootedLaw P L hL := by
  change (ordinaryBoxRootJoint P L).map (ordinaryRootedMap L) =
    (ordinaryBoxRootJoint P L).map (ordinaryRootedConfiguration L hL)
  congr 1
  funext p
  exact dite_eq_left hL

@[simp] theorem ordinaryRootedComparisonCoupling_fst (P : PointProcess) (L : ℝ) :
    (ordinaryRootedComparisonCoupling P L).map Prod.fst = ordinaryFullRootedProcess P L := by
  apply Subtype.ext
  change ((ordinaryBoxRootJoint P L).map (fun p =>
    (Configuration.reducedRoot p,ordinaryRootedMap L p))).map Prod.fst = _
  rw [Measure.map_map measurable_fst
    (Configuration.measurable_reducedRoot.prodMk (measurable_ordinaryRootedMap L))]
  rfl

@[simp] theorem ordinaryRootedComparisonCoupling_snd (P : PointProcess) (L : ℝ) :
    (ordinaryRootedComparisonCoupling P L).map Prod.snd = ordinaryRootedExtendedProcess P L := by
  apply Subtype.ext
  change ((ordinaryBoxRootJoint P L).map (fun p =>
    (Configuration.reducedRoot p,ordinaryRootedMap L p))).map Prod.snd = _
  rw [Measure.map_map measurable_snd
    (Configuration.measurable_reducedRoot.prodMk (measurable_ordinaryRootedMap L))]
  rfl

private theorem ordinaryBoxRootJoint_fst_apply (P : PointProcess) (L : ℝ)
    {A : Set Configuration} (hA : MeasurableSet A) :
    ordinaryBoxRootJoint P L {p | p.1 ∈ A} = (P : Measure Configuration) A := by
  have h := congrArg (fun μ : Measure Configuration => μ A) (ordinaryBoxRootJoint_fst P L)
  rw [Measure.fst,Measure.map_apply measurable_fst hA] at h
  exact h

private theorem ordinaryBoxRootJoint_fullRoot_count_tail_eq (P : PointProcess) (L R : ℝ) (k : ℕ) :
    ordinaryBoxRootJoint P L {p | k < (Configuration.reducedRoot p).count (Icc (-R) R)} =
      (ordinaryFullRootedProcess P L : Measure Configuration) {γ | k < γ.count (Icc (-R) R)} := by
  have hA : MeasurableSet {γ : Configuration | k < γ.count (Icc (-R) R)} :=
    measurableSet_lt measurable_const (Configuration.measurable_count measurableSet_Icc)
  change _ = ((ordinaryBoxRootJoint P L).map Configuration.reducedRoot) _
  rw [Measure.map_apply Configuration.measurable_reducedRoot hA]
  rfl

/-- Every compact-test coordinate of the actual finite neutral root becomes
close in probability to the full reduced root. -/
theorem ordinaryRootedMap_test_deviation_tendsto_zero {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    (f : Configuration.VagueTest) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℝ => ordinaryBoxRootJoint P L {p |
      ε < |Configuration.vagueCoordinates (ordinaryRootedMap L p) f -
        Configuration.vagueCoordinates (Configuration.reducedRoot p) f|}) atTop (𝓝 0) := by
  obtain ⟨R,hR,hzero,hmod⟩ := Configuration.exists_uniform_dilation_test_modulus f
  have hweak := tendsto_ordinaryFullRootedProcess hS hI hV
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases hηtop : η = ⊤
  · exact Eventually.of_forall (fun _ => by simp [hηtop])
  have hηreal : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
  obtain ⟨k,hk⟩ := eventually_count_Icc_lt_of_vagueWeakConvergence_real hweak R
    (by positivity : 0 < η.toReal/3)
  obtain ⟨δ,hδ,hmod⟩ := hmod (ε/((k : ℝ)+1)) (by positivity)
  let d := min (1/4 : ℝ) (δ/2)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1/4 := min_le_left _ _
  have hdδ : d < δ := (min_le_right _ _).trans_lt (by linarith)
  have hratio : Tendsto (fun L : ℝ => ordinaryBoxRootJoint P L
      {p | d < |boxCountRatio L p.1-1|}) atTop (𝓝 0) := by
    have he (L : ℝ) : ordinaryBoxRootJoint P L {p | d < |boxCountRatio L p.1-1|} =
        (P : Measure Configuration) {γ | d < |boxCountRatio L γ-1|} :=
      ordinaryBoxRootJoint_fst_apply P L
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_boxCountRatio L).sub_const 1)))
    simp_rw [he]
    exact boxCountRatio_tendsto_one_in_probability hV hd
  have hsmall : Tendsto (fun L : ℝ => ordinaryBoxRootJoint P L
      {p | p.2 ∈ rootBoundaryStrip L R} +
        ordinaryBoxRootJoint P L {p | d < |boxCountRatio L p.1-1|}) atTop (𝓝 0) := by
    simpa using (ordinaryBoxRootJoint_rootBoundaryStrip_tendsto_zero hI hV hR.le).add hratio
  filter_upwards [eventually_gt_atTop (0 : ℝ),hk,
    hsmall.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η.toReal/3)))] with L hL hkt hst
  let A : Set (Configuration × ℝ) := {p | p.2 ∈ rootBoundaryStrip L R}
  let B : Set (Configuration × ℝ) := {p | d < |boxCountRatio L p.1-1|}
  let C : Set (Configuration × ℝ) := {p | k < (Configuration.reducedRoot p).count (Icc (-R) R)}
  have hsub : {p | ε < |Configuration.vagueCoordinates (ordinaryRootedMap L p) f -
      Configuration.vagueCoordinates (Configuration.reducedRoot p) f|} ≤ᵐ[ordinaryBoxRootJoint P L]
      (A ∪ B) ∪ C := by
    filter_upwards [ordinaryBoxRootJoint_ae_atom_or_count_zero P L] with p hp
    intro hbad
    by_contra hn
    have hA : p ∉ A := fun h => hn (Or.inl (Or.inl h))
    have hB : p ∉ B := fun h => hn (Or.inl (Or.inr h))
    have hC : p ∉ C := fun h => hn (Or.inr h)
    have hrclose : |boxCountRatio L p.1-1| ≤ d := le_of_not_gt hB
    have hhalf : (1/2 : ℝ) ≤ boxCountRatio L p.1 := by linarith [(abs_le.mp hrclose).1]
    have hN : 0 < p.1.count (box L) := by
      by_contra h
      have hz : p.1.count (box L) = 0 := by omega
      simp only [boxCountRatio,hz,Nat.cast_zero,zero_div] at hhalf
      linarith
    obtain ⟨hAtom,hbox⟩ := hp.resolve_left (Nat.ne_of_gt hN)
    have hx := root_central_of_not_strip hL hR.le hbox hA
    have hEq := ordinaryRootedConfiguration_test_eq_full_dilate f hL hR.le p.1 p.2 hN hhalf hx hAtom
      (hzero (boxCountRatio L p.1) hhalf)
    have hb := hmod (Configuration.reducedRoot p) (boxCountRatio L p.1) hhalf (hrclose.trans_lt hdδ)
    rw [(Configuration.reducedRoot p).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _),
      ENNReal.toReal_natCast] at hb
    have hc : (Configuration.reducedRoot p).count (Icc (-R) R) ≤ k := le_of_not_gt hC
    have hcalc : (ε/((k : ℝ)+1))*(k : ℝ) ≤ ε := by
      calc
        _ = ε*((k : ℝ)/((k : ℝ)+1)) := by ring
        _ ≤ ε*1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity : 0 < (k : ℝ)+1)).mpr (by linarith)) hε.le
        _ = ε := mul_one _
    have hbound : |Configuration.vagueCoordinates (ordinaryRootedMap L p) f -
        Configuration.vagueCoordinates (Configuration.reducedRoot p) f| ≤ ε := by
      change |(∫ y, f.val y ∂(ordinaryRootedMap L p).measure) -
        ∫ y, f.val y ∂(Configuration.reducedRoot p).measure| ≤ ε
      rw [ordinaryRootedMap,dite_eq_left hL,hEq]
      exact hb.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)).trans hcalc)
    exact hbad.not_ge hbound
  calc
    _ ≤ ordinaryBoxRootJoint P L ((A ∪ B) ∪ C) := measure_mono_ae hsub
    _ ≤ (ordinaryBoxRootJoint P L A + ordinaryBoxRootJoint P L B) + ordinaryBoxRootJoint P L C :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (η.toReal/3) + ENNReal.ofReal (η.toReal/3) := by
      apply add_le_add hst.le
      rw [ordinaryBoxRootJoint_fullRoot_count_tail_eq]
      exact hkt.le
    _ ≤ ENNReal.ofReal η.toReal := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = η := ENNReal.ofReal_toReal hηtop

/-- Proposition 8.6: the actual ordinary finite-cut, count-neutralized rooted
law converges weakly to the reduced Palm probability. -/
theorem tendsto_ordinaryRootedExtendedProcess {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P) :
    Tendsto (ordinaryRootedExtendedProcess P) atTop (𝓝 (reducedPalm P hI)) := by
  have hfst : Tendsto (fun L : ℝ => (ordinaryRootedComparisonCoupling P L).map Prod.fst)
      atTop (𝓝 (reducedPalm P hI)) := by
    simpa only [ordinaryRootedComparisonCoupling_fst] using tendsto_ordinaryFullRootedProcess hS hI hV
  have hclose : ∀ (f : Configuration.VagueTest) (ε : ℝ), 0 < ε →
      Tendsto (fun L : ℝ => (ordinaryRootedComparisonCoupling P L : Measure (Configuration × Configuration))
        {p | ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|}) atTop (𝓝 0) := by
    intro f ε hε
    have hf : Measurable (fun γ : Configuration => Configuration.vagueCoordinates γ f) :=
      Configuration.measurable_integral_test f.val f.property.1 f.property.2
    have hE : MeasurableSet {p : Configuration × Configuration |
        ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hf.comp measurable_snd).sub (hf.comp measurable_fst)))
    have he (L : ℝ) : (ordinaryRootedComparisonCoupling P L : Measure (Configuration × Configuration))
        {p | ε < |Configuration.vagueCoordinates p.2 f - Configuration.vagueCoordinates p.1 f|} =
        ordinaryBoxRootJoint P L {p | ε < |Configuration.vagueCoordinates (ordinaryRootedMap L p) f -
          Configuration.vagueCoordinates (Configuration.reducedRoot p) f|} := by
      change ((ordinaryBoxRootJoint P L).map (fun p =>
        (Configuration.reducedRoot p,ordinaryRootedMap L p))) _ = _
      rw [Measure.map_apply (Configuration.measurable_reducedRoot.prodMk (measurable_ordinaryRootedMap L)) hE]
      rfl
    simp_rw [he]
    exact ordinaryRootedMap_test_deviation_tendsto_zero hS hI hV f hε
  simpa only [ordinaryRootedComparisonCoupling_snd] using
    tendsto_vague_snd_of_fst_of_test_closeness (ordinaryRootedComparisonCoupling P) (reducedPalm P hI) hfst hclose

/-- Positive-length indexed form of Proposition 8.6, exposing exactly the
constructed ordinary rooted law without its nonpositive-length extension. -/
theorem tendsto_ordinaryRootedLaw_of_length_tendsto {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    {ι : Type*} {l : Filter ι} (L : ι → ℝ) (hL : ∀ i, 0 < L i)
    (hLt : Tendsto L l atTop) :
    Tendsto (β := PointProcess) (fun i => (⟨ordinaryRootedLaw P (L i) (hL i),inferInstance⟩ : PointProcess))
      l (𝓝 (reducedPalm P hI)) := by
  apply ((tendsto_ordinaryRootedExtendedProcess hS hI hV).comp hLt).congr'
  exact Eventually.of_forall (fun i => Subtype.ext (ordinaryRootedExtendedProcess_of_pos P (hL i)))

/-- Bounded continuous local tests, and in fact every bounded continuous
vague test, converge under the actual ordinary rooted laws. -/
theorem tendsto_integral_ordinaryRootedLaw {P : PointProcess}
    (hS : IsStationary P) (hI : UnitIntensity P) (hV : LinearCountDiscrepancy P)
    {ι : Type*} {l : Filter ι} (L : ι → ℝ) (hL : ∀ i, 0 < L i)
    (hLt : Tendsto L l atTop) (F : Configuration →ᵇ ℝ) :
    Tendsto (fun i => ∫ η, F η ∂ordinaryRootedLaw P (L i) (hL i)) l
      (𝓝 (∫ η, F η ∂reducedPalmMeasure P)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp
    (tendsto_ordinaryRootedLaw_of_length_tendsto hS hI hV L hL hLt) F

end
end SineBetaDLR
end
