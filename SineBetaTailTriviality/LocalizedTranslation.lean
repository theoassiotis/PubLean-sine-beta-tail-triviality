module

public import SineBetaTailTriviality.Tail
public import SineBetaDLR.ConfigurationMeasurable
import SineBetaDLR.ConfigurationVague
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

@[expose] public section

open MeasureTheory MeasurableSpace Set
open scoped ENNReal NNReal

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Push a counting measure through a homeomorphism of the line. -/
noncomputable def configurationPush (e : ℝ ≃ₜ ℝ) (γ : Configuration) : Configuration where
  measure := γ.measure.map e
  naturalMass B hB hBound := by
    rw [Measure.map_apply e.continuous.measurable hB]
    apply γ.naturalMass _ (e.continuous.measurable hB)
    have hComp := hBound.isCompact_closure.image e.symm.continuous
    apply hComp.isBounded.subset
    intro x hx
    exact ⟨e x, subset_closure hx, e.symm_apply_apply x⟩

theorem measurable_configurationPush (e : ℝ ≃ₜ ℝ) : Measurable (configurationPush e) :=
  Configuration.measurable_of_measure
    ((Measure.measurable_map _ e.continuous.measurable).comp Configuration.measurable_measure)

/-- The pushforward by a fixed line homeomorphism is continuous in the vague topology. -/
theorem continuous_configurationPush (e : ℝ ≃ₜ ℝ) :
    @Continuous Configuration Configuration Configuration.vagueTopology
      Configuration.vagueTopology (configurationPush e) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  have hmap (γ : Configuration) :
      (∫ x, f.val x ∂(configurationPush e γ).measure) = ∫ x, f.val (e x) ∂γ.measure :=
    integral_map e.continuous.measurable.aemeasurable f.property.1.aestronglyMeasurable
  simp_rw [Function.comp_def, hmap]
  exact Configuration.continuous_integral_test _ (f.property.1.comp e.continuous)
    (f.property.2.comp_homeomorph e)

theorem configurationPush_add (e : ℝ ≃ₜ ℝ) (γ η : Configuration) :
    configurationPush e (γ.add η) = (configurationPush e γ).add (configurationPush e η) := by
  apply Configuration.ext_measure
  exact Measure.map_add _ _ e.continuous.measurable

theorem configurationPush_ofTuple (e : ℝ ≃ₜ ℝ) {n : ℕ} (x : Fin n → ℝ) :
    configurationPush e (Configuration.ofTuple x) = Configuration.ofTuple (fun i => e (x i)) := by
  apply Configuration.ext_measure
  change (∑ i, Measure.dirac (x i)).map e = ∑ i, Measure.dirac (e (x i))
  rw [Measure.map_finset_sum e.continuous.measurable.aemeasurable]
  exact Finset.sum_congr rfl fun i _ => Measure.map_dirac' e.continuous.measurable (x i)

theorem configurationPush_eq_self_of_inside (e : ℝ ≃ₜ ℝ) {B : Set ℝ}
    (_hB : MeasurableSet B) (he : Set.EqOn e id B) {γ : Configuration}
    (hγ : γ ∈ Configuration.Inside B) : configurationPush e γ = γ := by
  apply Configuration.ext_measure
  change γ.measure.map e = γ.measure
  have hb : ∀ᵐ x ∂γ.measure, x ∈ B := (ae_iff.2 hγ)
  rw [Measure.map_congr (hb.mono fun x hx => he hx), Measure.map_id]

theorem image_eq_self_of_fixed_compl (e : ℝ ≃ₜ ℝ) {B : Set ℝ}
    (he : Set.EqOn e id Bᶜ) : e '' B = B := by
  have hBc : e '' Bᶜ = Bᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [he hy]
    · intro hx
      exact ⟨x, hx, he hx⟩
  rw [image_compl_eq e.bijective, compl_inj_iff] at hBc
  exact hBc

theorem restrict_configurationPush_eq_of_eqOn (e : ℝ ≃ₜ ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (he : EqOn e id B) (γ : Configuration) :
    (configurationPush e γ).restrict B hB = γ.restrict B hB := by
  apply Configuration.ext_measure
  ext D hD
  simp only [configurationPush, Configuration.restrict, Measure.restrict_apply hD]
  rw [Measure.map_apply e.continuous.measurable (hD.inter hB)]
  congr 1
  ext x
  constructor
  · intro hx
    change e x ∈ D ∩ B at hx
    have hfix : e (e x) = e x := he hx.2
    rwa [e.injective hfix] at hx
  · intro hx
    change e x ∈ D ∩ B
    rwa [he hx.2]

theorem regionSigma_eq_comap {B : Set ℝ} (hB : MeasurableSet B) :
    regionSigma B = Configuration.instMeasurableSpace.comap
      (fun γ : Configuration => γ.restrict B hB) := by
  simpa only [regionSigma, compl_compl] using exteriorSigma_eq_comap_restrict hB.compl

theorem tailSigma_le_exterior {B : Set ℝ} (hB : Bornology.IsBounded B) :
    tailSigma ≤ exteriorSigma B := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  let R := max 1 C
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  apply (iInf_le _ ⟨R, hR⟩).trans
  apply iSup_le
  intro U
  have hsub : U.val ⊆ Bᶜ := by
    apply U.property.2.2.trans
    intro x hx hxB
    have hxnorm : ‖x‖ ≤ R := (hC x hxB).trans (le_max_right 1 C)
    rw [Real.norm_eq_abs] at hxnorm
    exact hx (abs_le.mp hxnorm)
  let D : {D : Set ℝ // MeasurableSet D ∧ Bornology.IsBounded D ∧ D ⊆ Bᶜ} :=
    ⟨U.val, U.property.1, U.property.2.1, hsub⟩
  exact le_iSup (fun D : {D : Set ℝ // MeasurableSet D ∧ Bornology.IsBounded D ∧ D ⊆ Bᶜ} =>
    (inferInstance : MeasurableSpace ℝ≥0∞).comap (fun γ : Configuration => γ.measure D.val)) D

/-- Lemma 3.1 of arXiv:2610.10849v1, including every configuration on the ambient carrier. -/
theorem lemma_3_1 {A : Set Configuration} (hA : @MeasurableSet Configuration tailSigma A)
    (e : ℝ ≃ₜ ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hfix : ∀ x ∉ K, e x = x) :
    configurationPush e ⁻¹' A = A := by
  classical
  have hext : @MeasurableSet Configuration (exteriorSigma K) A :=
    tailSigma_le_exterior hK.isBounded _ hA
  rw [exteriorSigma_eq_comap_restrict hK.measurableSet, measurableSet_comap] at hext
  obtain ⟨B, _, rfl⟩ := hext
  ext γ
  change (configurationPush e γ).restrict Kᶜ hK.measurableSet.compl ∈ B ↔
    γ.restrict Kᶜ hK.measurableSet.compl ∈ B
  rw [restrict_configurationPush_eq_of_eqOn e hK.measurableSet.compl (fun _ hx => hfix _ hx)]

/-- The unit trapezoidal cutoff in equation (14). -/
noncomputable def unitCutoff (x : ℝ) : ℝ := max 0 (min 1 (2 - |x|))

theorem unitCutoff_nonneg (x : ℝ) : 0 ≤ unitCutoff x := le_max_left _ _

theorem unitCutoff_le_one (x : ℝ) : unitCutoff x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem unitCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : unitCutoff x = 1 := by
  unfold unitCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem unitCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : unitCutoff x = 0 := by
  unfold unitCutoff
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))

/-- The rescaled cutoff in equation (14). -/
noncomputable def cutoff (R x : ℝ) : ℝ := unitCutoff (x / R)

theorem cutoff_nonneg (R x : ℝ) : 0 ≤ cutoff R x := unitCutoff_nonneg _

theorem cutoff_le_one (R x : ℝ) : cutoff R x ≤ 1 := unitCutoff_le_one _

theorem cutoff_eq_one {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) : cutoff R x = 1 := by
  apply unitCutoff_eq_one
  rwa [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]

theorem cutoff_eq_zero {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    cutoff R x = 0 := by
  apply unitCutoff_eq_zero
  rwa [abs_div, abs_of_pos hR, le_div_iff₀ hR]

theorem lipschitz_unitCutoff : LipschitzWith 1 unitCutoff := by
  have h : LipschitzWith 1 (fun x : ℝ => 2 - |x|) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show 2 - |x| - (2 - |y|) = |y| - |x| by ring]
    exact (abs_abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)
  exact (h.const_min 1).const_max 0

theorem abs_cutoff_sub_le {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    |cutoff R x - cutoff R y| ≤ |x - y| / R := by
  have h := lipschitz_unitCutoff.dist_le_mul (x / R) (y / R)
  simpa only [cutoff, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div,
    abs_of_pos hR] using h

/-- The signed map of the line in equation (18), using (a) or (-a). -/
noncomputable def shiftMap (R a x : ℝ) : ℝ := x + a * cutoff R x

theorem shiftMap_eq_self {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : 2 * R ≤ |x|) (a : ℝ) :
    shiftMap R a x = x := by
  simp [shiftMap, cutoff_eq_zero hR hx]

theorem abs_shiftMap_sub_self_le (R a x : ℝ) : |shiftMap R a x - x| ≤ |a| := by
  rw [shiftMap, add_sub_cancel_left, abs_mul, abs_of_nonneg (cutoff_nonneg _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (cutoff_le_one _ _)

theorem continuous_shiftMap (R a : ℝ) : Continuous (shiftMap R a) :=
  continuous_id.add (continuous_const.mul (lipschitz_unitCutoff.continuous.comp
    (continuous_id.div_const R)))

theorem lipschitz_shiftMap {R : ℝ} (hR : 0 < R) (a : ℝ) :
    LipschitzWith ((1 + |a| / R).toNNReal) (shiftMap R a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hcut := abs_cutoff_sub_le hR x y
  calc
    |shiftMap R a x - shiftMap R a y| = |(x - y) + a * (cutoff R x - cutoff R y)| := by
      congr 1
      unfold shiftMap
      ring
    _ ≤ |x - y| + |a * (cutoff R x - cutoff R y)| := abs_add_le _ _
    _ ≤ |x - y| + |a| * (|x - y| / R) := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hcut (abs_nonneg a)) _
    _ = _ := by ring

theorem shiftMap_difference_bounds {R a x y : ℝ} (hR : 0 < R) (hxy : x ≤ y) :
    (1 - |a| / R) * (y - x) ≤ shiftMap R a y - shiftMap R a x ∧
      shiftMap R a y - shiftMap R a x ≤ (1 + |a| / R) * (y - x) := by
  have hcut := abs_cutoff_sub_le hR y x
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hcut
  have hbound : |a * (cutoff R y - cutoff R x)| ≤ |a| / R * (y - x) := by
    rw [abs_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcut (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  unfold shiftMap
  constructor <;> linarith only [hlo, hhi]

theorem strictMono_shiftMap {R a : ℝ} (ha : |a| < R) : StrictMono (shiftMap R a) := by
  have hR := (abs_nonneg a).trans_lt ha
  intro x y hxy
  have hscale : 0 < 1 - |a| / R := sub_pos.mpr ((div_lt_one hR).2 ha)
  exact sub_pos.mp ((mul_pos hscale (sub_pos.mpr hxy)).trans_le
    (shiftMap_difference_bounds hR hxy.le).1)

theorem surjective_shiftMap {R : ℝ} (hR : 0 < R) (a : ℝ) :
    Function.Surjective (shiftMap R a) := by
  intro z
  let M := max |z| (2 * R)
  have hM : 0 ≤ M := (abs_nonneg z).trans (le_max_left _ _)
  have hMshift : shiftMap R a M = M :=
    shiftMap_eq_self hR (by rw [abs_of_nonneg hM]; exact le_max_right _ _) a
  have hNegShift : shiftMap R a (-M) = -M :=
    shiftMap_eq_self hR (by rw [abs_neg, abs_of_nonneg hM]; exact le_max_right _ _) a
  have hz : z ∈ Icc (shiftMap R a (-M)) (shiftMap R a M) := by
    rw [hMshift, hNegShift]
    exact abs_le.mp (le_max_left _ _)
  obtain ⟨x, _, hxe⟩ := intermediate_value_Icc (by linarith only [hM])
    (continuous_shiftMap R a).continuousOn hz
  exact ⟨x, hxe⟩

/-- The increasing homeomorphism inducing the localized shift of configurations. -/
noncomputable def shiftHomeomorph (R a : ℝ) (ha : |a| < R) : ℝ ≃ₜ ℝ :=
  ((strictMono_shiftMap ha).orderIsoOfSurjective (shiftMap R a)
    (surjective_shiftMap ((abs_nonneg a).trans_lt ha) a)).toHomeomorph

@[simp] theorem shiftHomeomorph_apply (R a : ℝ) (ha : |a| < R) (x : ℝ) :
    shiftHomeomorph R a ha x = shiftMap R a x := rfl

/-- The induced configuration map in equation (18). -/
noncomputable def localizedShift (R a : ℝ) (ha : |a| < R) : Configuration → Configuration :=
  configurationPush (shiftHomeomorph R a ha)

theorem measurable_localizedShift (R a : ℝ) (ha : |a| < R) :
    Measurable (localizedShift R a ha) := measurable_configurationPush _

theorem localizedShift_preimage_tail {A : Set Configuration}
    (hA : @MeasurableSet Configuration tailSigma A) {R a : ℝ} (ha : |a| < R) :
    localizedShift R a ha ⁻¹' A = A := by
  apply lemma_3_1 hA _ (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
  intro x hx
  rw [shiftHomeomorph_apply]
  exact shiftMap_eq_self ((abs_nonneg a).trans_lt ha) (le_of_lt (lt_of_not_ge
    (fun hab => hx (abs_le.mp hab)))) a

/-- The localized and global maps induce the same restriction on every smaller box,
as used in v1 equation (23). -/
theorem restrict_localizedShift_eq_translate {n R a : ℝ} (ha : |a| < R)
    (hSize : n + |a| ≤ R) (γ : Configuration) :
    (localizedShift R a ha γ).restrict (Icc (-n) n) measurableSet_Icc =
      (translate a γ).restrict (Icc (-n) n) measurableSet_Icc := by
  have hR := (abs_nonneg a).trans_lt ha
  apply Configuration.ext_measure
  ext B hB
  simp only [localizedShift, configurationPush, translate, Configuration.translate,
    Configuration.restrict, Measure.restrict_apply hB]
  have hm : Measurable (fun x : ℝ => x - -a) := measurable_id.sub_const (-a)
  rw [Measure.map_apply (shiftHomeomorph R a ha).continuous.measurable (hB.inter measurableSet_Icc),
    Measure.map_apply hm (hB.inter measurableSet_Icc)]
  congr 1
  ext x
  change shiftMap R a x ∈ B ∩ Icc (-n) n ↔ x - -a ∈ B ∩ Icc (-n) n
  rw [sub_neg_eq_add]
  have hAt (hx : |x| ≤ R) : shiftMap R a x = x + a := by
    simp [shiftMap, cutoff_eq_one hR hx]
  constructor
  · intro hx
    have hbound := abs_le.mpr hx.2
    have hxR : |x| ≤ R := calc
      |x| ≤ |shiftMap R a x| + |x - shiftMap R a x| := by
        simpa only [add_sub_cancel] using abs_add_le (shiftMap R a x) (x - shiftMap R a x)
      _ ≤ n + |a| := add_le_add hbound (by
        rw [abs_sub_comm]
        exact abs_shiftMap_sub_self_le _ _ _)
      _ ≤ R := hSize
    rwa [← hAt hxR]
  · intro hx
    have hxR : |x| ≤ R := calc
      |x| ≤ |x + a| + |a| := by
        simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (x + a) (-a)
      _ ≤ n + |a| := add_le_add (abs_le.mpr hx.2) le_rfl
      _ ≤ R := hSize
    rwa [hAt hxR]

end SineBetaTailTriviality

end
