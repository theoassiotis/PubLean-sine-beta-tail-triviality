module

public import SineBetaTailTriviality.ChamberEnergy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

theorem integrableOn_Icc_zero_rpow {r ε : ℝ} (hr : -1 < r) (hε : 0 ≤ ε) :
    IntegrableOn (fun t : ℝ => t ^ r) (Icc 0 ε) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hε enorm_ne_top).1
    (intervalIntegral.intervalIntegrable_rpow' hr)

theorem setIntegral_Icc_zero_rpow {r ε : ℝ} (hr : -1 < r) (hε : 0 ≤ ε) :
    (∫ t in Icc 0 ε, t ^ r) = ε ^ (r + 1) / (r + 1) := by
  have hr' : r + 1 ≠ 0 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε,
    integral_rpow (Or.inl hr), Real.zero_rpow hr', sub_zero]

/-- The reciprocal power weight in the trace argument of §3, Lemma 3.2,
arXiv:2607.22333v1. -/
theorem integrableOn_collisionReciprocalWeight {β ε : ℝ} (hβ : β < 1) (hε : 0 ≤ ε) :
    IntegrableOn (fun t : ℝ => t ^ (-β)) (Icc 0 ε) :=
  integrableOn_Icc_zero_rpow (by linarith) hε

theorem integrableOn_collisionReciprocalWeight_iff {β ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => t ^ (-β)) (Icc 0 ε) ↔ β < 1 := by
  constructor
  · intro h
    have h' : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioo 0 ε) :=
      h.mono_set Ioo_subset_Icc_self
    have hPow := (intervalIntegral.integrableOn_Ioo_rpow_iff hε).1 h'
    linarith
  · exact fun h => integrableOn_collisionReciprocalWeight h hε.le

theorem setIntegral_collisionReciprocalWeight {β ε : ℝ} (hβ : β < 1) (hε : 0 ≤ ε) :
    (∫ t in Icc 0 ε, t ^ (-β)) = ε ^ (1 - β) / (1 - β) := by
  rw [setIntegral_Icc_zero_rpow (by linarith : -1 < -β) hε]
  rw [show -β + 1 = 1 - β by ring]

theorem lintegral_collisionReciprocalWeight_lt_top {β ε : ℝ}
    (hβ : β < 1) (hε : 0 ≤ ε) :
    (∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ (-β))) < ⊤ := by
  have hPos : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 ε), 0 ≤ t ^ (-β) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht => Real.rpow_nonneg ht.1 _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_collisionReciprocalWeight hβ hε) hPos]
  exact ENNReal.ofReal_lt_top

/-- Weighted Cauchy–Schwarz via the finite measure with reciprocal density.
Null sets on which the weight vanishes do not contribute. -/
theorem sq_integral_le_integral_reciprocal_mul_weightedSq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {w g : X → ℝ}
    (hw : Measurable w) (hwPos : ∀ᵐ x ∂μ, 0 < w x)
    (hInv : Integrable (fun x => (w x)⁻¹) μ)
    (hInvPos : 0 < ∫ x, (w x)⁻¹ ∂μ) (hg : Integrable g μ)
    (hg₂ : Integrable (fun x => w x * g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ (∫ x, (w x)⁻¹ ∂μ) * ∫ x, w x * g x ^ 2 ∂μ := by
  let d : X → ℝ≥0∞ := fun x => ENNReal.ofReal ((w x)⁻¹)
  let ν := μ.withDensity d
  let G : X → ℝ := fun x => w x * g x
  have hd : Measurable d := hw.inv.ennreal_ofReal
  have hdTop : ∀ᵐ x ∂μ, d x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hMass : ν univ = ENNReal.ofReal (∫ x, (w x)⁻¹ ∂μ) := by
    change (μ.withDensity d) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hInv
      (hwPos.mono fun _ hx => inv_nonneg.mpr hx.le)).symm
  let : IsFiniteMeasure ν := ⟨hMass ▸ ENNReal.ofReal_lt_top⟩
  have hRealMass : ν.real univ = ∫ x, (w x)⁻¹ ∂μ := by
    rw [measureReal_def, hMass, ENNReal.toReal_ofReal hInvPos.le]
  have hG : (fun x => (d x).toReal • G x) =ᵐ[μ] g := by
    filter_upwards [hwPos] with x hx
    simp only [d, G, ENNReal.toReal_ofReal (inv_nonneg.mpr hx.le), smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  have hG₂ : (fun x => (d x).toReal • (G x ^ 2)) =ᵐ[μ] fun x => w x * g x ^ 2 := by
    filter_upwards [hwPos] with x hx
    simp only [d, G, ENNReal.toReal_ofReal (inv_nonneg.mpr hx.le), smul_eq_mul, mul_pow]
    rw [← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  have hiG : Integrable G ν :=
    (integrable_withDensity_iff_integrable_smul' hd hdTop).2 (hg.congr hG.symm)
  have hiG₂ : Integrable (fun x => G x ^ 2) ν :=
    (integrable_withDensity_iff_integrable_smul' hd hdTop).2 (hg₂.congr hG₂.symm)
  have hI : (∫ x, G x ∂ν) = ∫ x, g x ∂μ := by
    change (∫ x, G x ∂μ.withDensity d) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd hdTop]
    exact integral_congr_ae hG
  have hI₂ : (∫ x, G x ^ 2 ∂ν) = ∫ x, w x * g x ^ 2 ∂μ := by
    change (∫ x, G x ^ 2 ∂μ.withDensity d) = _
    rw [integral_withDensity_eq_integral_toReal_smul hd hdTop]
    exact integral_congr_ae hG₂
  have h := sq_integral_le_measureReal_mul_integral_sq ν (hRealMass.symm ▸ hInvPos) hiG hiG₂
  rwa [hRealMass, hI, hI₂] at h

/-- The squared norm of a one-sided gap slice with the collision weight. -/
noncomputable def collisionWeightedSquare (β ε : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in Icc 0 ε, t ^ β * (u t) ^ 2

theorem collisionWeightedSquare_nonneg (β ε : ℝ) (u : ℝ → ℝ) :
    0 ≤ collisionWeightedSquare β ε u := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.1 _) (sq_nonneg _)

private theorem integrableOn_collisionWeightedSquare {β ε : ℝ} (hβ : 0 ≤ β) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 ε)) :
    IntegrableOn (fun t => t ^ β * (u t) ^ 2) (Icc 0 ε) :=
  (((Real.continuous_rpow_const hβ).continuousOn).mul (hu.pow 2)).integrableOn_compact isCompact_Icc

/-- FTC and the reciprocal-weight Cauchy–Schwarz inequality control the
distance from the collision trace. -/
theorem sq_sub_collisionTrace_le {β ε t : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {u u' : ℝ → ℝ} (hu : ∀ x ∈ Icc 0 ε, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Icc 0 ε)) (ht : t ∈ Icc 0 ε) :
    (u t - u 0) ^ 2 ≤ (ε ^ (1 - β) / (1 - β)) * collisionWeightedSquare β ε u' := by
  have hε : 0 ≤ ε := ht.1.trans ht.2
  have hD : 0 < 1 - β := sub_pos.mpr hβ₁
  by_cases ht₀ : t = 0
  · subst t
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hε _) hD.le)
      (collisionWeightedSquare_nonneg _ _ _)
  have htPos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  let μ := (volume : Measure ℝ).restrict (Icc 0 t)
  let w : ℝ → ℝ := fun x => x ^ β
  have hw : Measurable w := (Real.continuous_rpow_const hβ₀).measurable
  have hμ : ∀ᵐ x ∂μ, x ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
  have hμ₀ : ∀ᵐ x ∂μ, x ≠ 0 := ae_restrict_of_ae (volume.ae_ne 0)
  have hwPos : ∀ᵐ x ∂μ, 0 < w x := by
    filter_upwards [hμ, hμ₀] with x hx hne
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne hx.1 (Ne.symm hne)) _
  have hInvEq : (fun x => (w x)⁻¹) =ᵐ[μ] fun x => x ^ (-β) := by
    filter_upwards [hμ] with x hx
    exact (Real.rpow_neg hx.1 β).symm
  have hInv : Integrable (fun x => (w x)⁻¹) μ :=
    (integrableOn_collisionReciprocalWeight hβ₁ ht.1).congr hInvEq.symm
  have hInvValue : (∫ x, (w x)⁻¹ ∂μ) = t ^ (1 - β) / (1 - β) :=
    (integral_congr_ae hInvEq).trans (setIntegral_collisionReciprocalWeight hβ₁ ht.1)
  have hInvPos : 0 < ∫ x, (w x)⁻¹ ∂μ := by
    rw [hInvValue]
    exact div_pos (Real.rpow_pos_of_pos htPos _) hD
  have hSub : Icc 0 t ⊆ Icc 0 ε := Icc_subset_Icc le_rfl ht.2
  have hDInt : Integrable u' μ :=
    (hu'.mono hSub).integrableOn_compact isCompact_Icc
  have hD₂Int : Integrable (fun x => w x * (u' x) ^ 2) μ :=
    integrableOn_collisionWeightedSquare hβ₀ (hu'.mono hSub)
  have hFTC : (∫ x, u' x ∂μ) = u t - u 0 := by
    change (∫ x in Icc 0 t, u' x) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    have hc : ContinuousOn u (Icc 0 t) := fun x hx =>
      (hu x (hSub hx)).continuousAt.continuousWithinAt
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc
      (fun x hx => hu x (hSub (Ioo_subset_Icc_self hx)))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1 enorm_ne_top).2 hDInt
  have hLocal := sq_integral_le_integral_reciprocal_mul_weightedSq μ hw hwPos hInv hInvPos hDInt hD₂Int
  rw [hFTC, hInvValue] at hLocal
  have hRecip : t ^ (1 - β) / (1 - β) ≤ ε ^ (1 - β) / (1 - β) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hD.le) hD.le
  have hEnergy : collisionWeightedSquare β t u' ≤ collisionWeightedSquare β ε u' :=
    setIntegral_mono_set (integrableOn_collisionWeightedSquare hβ₀ hu')
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
        mul_nonneg (Real.rpow_nonneg hx.1 _) (sq_nonneg _))
      (ae_of_all _ hSub)
  exact hLocal.trans (mul_le_mul hRecip hEnergy
    (collisionWeightedSquare_nonneg _ _ _) (div_nonneg (Real.rpow_nonneg hε _) hD.le))

/-- Positive-side weighted trace bound for the smooth core, as used in
equation (3.2) of Assiotis–Suzuki, arXiv:2607.22333v1. The bound is independent
of the size of the neighborhood on which the admissible function exceeds one. -/
theorem weightedCollisionTrace_sq_le {β ε : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hε : 0 < ε) {u u' : ℝ → ℝ} (hu : ∀ x ∈ Icc 0 ε, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Icc 0 ε)) :
    (u 0) ^ 2 ≤ (2 / (ε ^ (β + 1) / (β + 1))) * collisionWeightedSquare β ε u +
      (2 * (ε ^ (1 - β) / (1 - β))) * collisionWeightedSquare β ε u' := by
  let M := ε ^ (β + 1) / (β + 1)
  let A := collisionWeightedSquare β ε u'
  let B := collisionWeightedSquare β ε u
  let W := ε ^ (1 - β) / (1 - β)
  let w : ℝ → ℝ := fun t => t ^ β
  let μ := (volume : Measure ℝ).restrict (Icc 0 ε)
  have hβadd : 0 < β + 1 := by linarith
  have hM : 0 < M := div_pos (Real.rpow_pos_of_pos hε _) hβadd
  have hMass : (∫ t, w t ∂μ) = M := setIntegral_Icc_zero_rpow (by linarith) hε.le
  have hW : Integrable w μ := integrableOn_Icc_zero_rpow (by linarith) hε.le
  have hCont : ContinuousOn u (Icc 0 ε) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hB : Integrable (fun t => w t * (u t) ^ 2) μ :=
    integrableOn_collisionWeightedSquare hβ₀ hCont
  have hPoint : ∀ᵐ t ∂μ, ((u 0) ^ 2) * w t ≤ 2 * (w t * (u t) ^ 2) + (2 * W * A) * w t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := ε))]
      with t ht
    have h := sq_sub_collisionTrace_le hβ₀ hβ₁ hu hu' ht
    have hSq : (u 0) ^ 2 ≤ 2 * (u t) ^ 2 + 2 * W * A := by
      change (u t - u 0) ^ 2 ≤ W * A at h
      nlinarith only [h, sq_nonneg (2 * u t - u 0)]
    calc
      _ ≤ (2 * (u t) ^ 2 + 2 * W * A) * w t :=
        mul_le_mul_of_nonneg_right hSq (Real.rpow_nonneg ht.1 _)
      _ = _ := by ring
  have hRInt : Integrable (fun t => 2 * (w t * (u t) ^ 2) + (2 * W * A) * w t) μ :=
    (hB.const_mul _).add (hW.const_mul _)
  have h := integral_mono_ae (hW.const_mul ((u 0) ^ 2)) hRInt hPoint
  rw [integral_const_mul, integral_add (hB.const_mul 2) (hW.const_mul (2 * W * A))] at h
  simp_rw [integral_const_mul, hMass] at h
  have hGoal : ((2 / M) * B + (2 * W) * A) * M = 2 * B + (2 * W * A) * M := by
    field_simp [hM.ne']
  change (u 0) ^ 2 ≤ (2 / M) * B + (2 * W) * A
  apply (mul_le_mul_iff_of_pos_right hM).1
  rw [hGoal]
  exact h

/-- A uniform squared point-evaluation bound in terms of the sum of the two
weighted squared norms. -/
noncomputable def collisionSliceBound (β ε : ℝ) : ℝ :=
  4 / (ε ^ (β + 1) / (β + 1)) + 6 * (ε ^ (1 - β) / (1 - β))

theorem collisionSliceBound_pos {β ε : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hε : 0 < ε) :
    0 < collisionSliceBound β ε := by
  unfold collisionSliceBound
  have hm : 0 < ε ^ (β + 1) / (β + 1) :=
    div_pos (Real.rpow_pos_of_pos hε _) (by linarith)
  have hw : 0 < ε ^ (1 - β) / (1 - β) :=
    div_pos (Real.rpow_pos_of_pos hε _) (by linarith)
  positivity

theorem sq_collisionSlice_le {β ε t : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hε : 0 < ε)
    {u u' : ℝ → ℝ} (hu : ∀ x ∈ Icc 0 ε, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Icc 0 ε)) (ht : t ∈ Icc 0 ε) :
    (u t) ^ 2 ≤ collisionSliceBound β ε *
      (collisionWeightedSquare β ε u + collisionWeightedSquare β ε u') := by
  let M := ε ^ (β + 1) / (β + 1)
  let W := ε ^ (1 - β) / (1 - β)
  let A := collisionWeightedSquare β ε u'
  let B := collisionWeightedSquare β ε u
  have hm : 0 < M := div_pos (Real.rpow_pos_of_pos hε _) (by linarith)
  have hw : 0 < W := div_pos (Real.rpow_pos_of_pos hε _) (by linarith)
  have hA : 0 ≤ A := collisionWeightedSquare_nonneg _ _ _
  have hB : 0 ≤ B := collisionWeightedSquare_nonneg _ _ _
  change (u t) ^ 2 ≤ (4 / M + 6 * W) * (B + A)
  have hTrace : (u 0) ^ 2 ≤ (2 / M) * B + (2 * W) * A :=
    weightedCollisionTrace_sq_le hβ₀ hβ₁ hε hu hu'
  have hDiff : (u t - u 0) ^ 2 ≤ W * A := sq_sub_collisionTrace_le hβ₀ hβ₁ hu hu' ht
  calc
    _ ≤ 2 * ((u 0) ^ 2 + (u t - u 0) ^ 2) := by nlinarith only [sq_nonneg (2 * u 0 - u t)]
    _ ≤ 2 * ((2 / M) * B + (2 * W) * A + W * A) := by
      gcongr
    _ = (4 / M) * B + (6 * W) * A := by ring
    _ ≤ (4 / M + 6 * W) * B + (4 / M + 6 * W) * A :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) hB)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hA)
    _ = _ := by ring

/-- The collision weight is positive almost everywhere in a nondegenerate
one-sided interval. Thus its null sets coincide with restricted Lebesgue null sets. -/
theorem ae_collisionWeight_iff {β ε : ℝ} (hβ₀ : 0 ≤ β) {p : ℝ → Prop} :
    (∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 ε)).withDensity
      (fun x => ENNReal.ofReal (x ^ β)), p t) ↔
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 ε), p t := by
  rw [ae_withDensity_iff (Real.continuous_rpow_const hβ₀).measurable.ennreal_ofReal]
  constructor
  · intro h
    have h₀ := ae_restrict_of_ae (s := Icc (0 : ℝ) ε) (volume.ae_ne 0)
    filter_upwards [h, ae_restrict_mem measurableSet_Icc, h₀] with x hp hx hne
    exact hp ((ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
      (lt_of_le_of_ne hx.1 (Ne.symm hne)) _)).ne')
  · exact fun h => h.mono fun _ hp _ => hp

theorem lintegral_withDensity_collisionWeight {β ε : ℝ} (hβ₀ : 0 ≤ β)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂((volume : Measure ℝ).restrict (Icc 0 ε)).withDensity
      (fun x => ENNReal.ofReal (x ^ β))) =
        ∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ β * g t ^ 2) := by
  rw [lintegral_withDensity_eq_lintegral_mul _
    (Real.continuous_rpow_const hβ₀).measurable.ennreal_ofReal (hg.pow_const 2).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (ENNReal.ofReal_mul (Real.rpow_nonneg ht.1 _)).symm

/-- An approximating sequence for an admissible gap slice eventually has
uniformly positive energy, as needed to integrate the slice estimate by Fatou. -/
theorem eventually_weightedCollisionEnergy_lower_bound {β ε δ : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε)
    {f : ℝ → ℝ} {u u' : ℕ → ℝ → ℝ}
    (hu : ∀ k x, x ∈ Icc 0 ε → HasDerivAt (u k) (u' k x) x)
    (hu' : ∀ k, ContinuousOn (u' k) (Icc 0 ε))
    (hNear : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 δ)).withDensity
      (fun x => ENNReal.ofReal (x ^ β)), 1 ≤ f t)
    (hL2 : Tendsto (fun k => ∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ β * (f t - u k t) ^ 2))
      atTop (𝓝 0)) :
    ∀ᶠ k in atTop, 1 / (4 * collisionSliceBound β ε) ≤
      collisionWeightedSquare β ε (u k) + collisionWeightedSquare β ε (u' k) := by
  let C := collisionSliceBound β ε
  let S (k : ℕ) := collisionWeightedSquare β ε (u k) + collisionWeightedSquare β ε (u' k)
  let M := δ ^ (β + 1) / (β + 1)
  have hC : 0 < C := collisionSliceBound_pos hβ₀ hβ₁ hε
  have hM : 0 < M := div_pos (Real.rpow_pos_of_pos hδ _) (by linarith)
  have hNear' := (ae_collisionWeight_iff hβ₀).1 hNear
  have hMIntegral : (∫⁻ t in Icc 0 δ, ENNReal.ofReal (t ^ β / 4)) =
      ENNReal.ofReal (M / 4) := by
    have hInt : IntegrableOn (fun t : ℝ => t ^ β / 4) (Icc 0 δ) :=
      (integrableOn_Icc_zero_rpow (by linarith : -1 < β) hδ.le).div_const _
    have hNN : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 δ), 0 ≤ t ^ β / 4 :=
      (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
        div_nonneg (Real.rpow_nonneg ht.1 _) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN, integral_div,
      setIntegral_Icc_zero_rpow (by linarith : -1 < β) hδ.le]
  have hLower (k : ℕ) (hk : S k < 1 / (4 * C)) : ENNReal.ofReal (M / 4) ≤
      ∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ β * (f t - u k t) ^ 2) := by
    have hSmall' : C * S k < 1 / 4 := by
      calc
        _ < C * (1 / (4 * C)) := mul_lt_mul_of_pos_left hk hC
        _ = _ := by field_simp
    have hPt (t : ℝ) (ht : t ∈ Icc 0 ε) : u k t < 1 / 2 := by
      have hSq := sq_collisionSlice_le hβ₀ hβ₁ hε (hu k) (hu' k) ht
      change (u k t) ^ 2 ≤ C * S k at hSq
      by_contra! hBig
      have hBad := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hBig 2
      norm_num at hBad
      exact (not_le_of_gt hSmall') (hBad.trans hSq)
    have hSub : Icc (0 : ℝ) δ ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hδε
    rw [← hMIntegral]
    apply le_trans _ (lintegral_mono_set hSub)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hNear'] with t ht hf
    have hDiff : 1 / 2 ≤ f t - u k t := by linarith [hPt t (hSub ht)]
    have hSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hDiff 2
    norm_num at hSq
    apply ENNReal.ofReal_le_ofReal
    calc
      t ^ β / 4 = t ^ β * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSq (Real.rpow_nonneg ht.1 _)
  have hMpos : 0 < ENNReal.ofReal (M / 4) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [(tendsto_order.1 hL2).2 _ hMpos] with k hk
  exact le_of_not_gt fun h => (not_le_of_gt hk) (hLower k h)

/-- A smooth sequence approximating an admissible gap slice in weighted
square error retains a uniform positive energy lower bound. This is the
one-dimensional closure implication needed in the proof of (3.2). -/
theorem weightedCollisionEnergy_lower_bound_of_tendsto {β ε δ E : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε)
    {f : ℝ → ℝ} {u u' : ℕ → ℝ → ℝ}
    (hu : ∀ k x, x ∈ Icc 0 ε → HasDerivAt (u k) (u' k x) x)
    (hu' : ∀ k, ContinuousOn (u' k) (Icc 0 ε))
    (hNear : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 δ)).withDensity
      (fun x => ENNReal.ofReal (x ^ β)), 1 ≤ f t)
    (hL2 : Tendsto (fun k => ∫⁻ t in Icc 0 ε, ENNReal.ofReal (t ^ β * (f t - u k t) ^ 2))
      atTop (𝓝 0))
    (hEnergy : Tendsto (fun k => collisionWeightedSquare β ε (u k) +
      collisionWeightedSquare β ε (u' k)) atTop (𝓝 E)) :
    1 / (4 * collisionSliceBound β ε) ≤ E :=
  ge_of_tendsto hEnergy
    (eventually_weightedCollisionEnergy_lower_bound hβ₀ hβ₁ hε hδ hδε hu hu' hNear hL2)

end SineBetaTailTriviality

end
