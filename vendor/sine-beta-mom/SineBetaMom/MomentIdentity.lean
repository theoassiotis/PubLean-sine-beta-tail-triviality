module

public import SineBetaMom.CircleRotation
public import SineBetaMom.FiniteTargets
public import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

private theorem continuous_anglePower {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    Continuous (fun p : Angles N × ℝ => ‖characteristic p.1 (unitPoint p.2)‖ ^ (2*s)) :=
  (((continuous_characteristic N).comp
    (continuous_fst.prodMk (continuous_unitPoint.comp continuous_snd))).norm.rpow_const
      (fun _ => Or.inr (by positivity)))

theorem continuous_partition {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    Continuous (partition (N := N) s) := by
  have h : angleVolume = volume.restrict (Icc (-Real.pi) Real.pi) := by
    rw [angleVolume, angleInterval, restrict_Ico_eq_restrict_Icc]
  unfold partition
  rw [h]
  exact continuous_const.mul
    (continuous_parametric_integral_of_continuous (continuous_anglePower hs N) isCompact_Icc)

private theorem characteristic_unitPoint_ne_zero {N : ℕ} {θ : Angles N} {t : ℝ}
    (ht : ∀ j, unitPoint t ≠ unitPoint (θ j)) :
    characteristic θ (unitPoint t) ≠ 0 := by
  unfold characteristic
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [unitPoint_neg, ← div_eq_mul_inv]
  apply sub_ne_zero.mpr
  intro h
  exact ht j ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h.symm)

theorem partition_pos {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (θ : Angles N) :
    0 < partition s θ := by
  have hinj : InjOn unitPoint (Ioo (-Real.pi) Real.pi) := unitPoint_injOn.mono Ioo_subset_Ico_self
  have hInf : (unitPoint '' Ioo (-Real.pi) Real.pi).Infinite :=
    (Ioo_infinite (by linarith [Real.pi_pos] : -Real.pi < Real.pi)).image hinj
  have hdiff := hInf.sdiff (finite_range (fun j => unitPoint (θ j)))
  obtain ⟨z, ⟨t, ht, rfl⟩, hnot⟩ := hdiff.nonempty
  have hroot : characteristic θ (unitPoint t) ≠ 0 :=
    characteristic_unitPoint_ne_zero (fun j hj => hnot ⟨j, hj.symm⟩)
  have hFactor (j : Fin N) : Continuous (fun u : ℝ => 1 - unitPoint u * unitPoint (-θ j)) :=
    continuous_const.sub (continuous_unitPoint.mul continuous_const)
  have hChar : Continuous (fun u : ℝ => characteristic θ (unitPoint u)) := by
    unfold characteristic
    exact continuous_finsetProd _ fun j _ => hFactor j
  have hc : Continuous (fun u : ℝ => ‖characteristic θ (unitPoint u)‖ ^ (2*s)) :=
    hChar.norm.rpow_const (fun _ => Or.inr (mul_nonneg (by norm_num) hs))
  have hi : Integrable (fun u : ℝ => ‖characteristic θ (unitPoint u)‖ ^ (2*s)) angleVolume :=
    (hc.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Ico_subset_Icc_self
  unfold partition
  exact mul_pos (inv_pos.mpr Real.two_pi_pos)
    (integral_pos_angleVolume hc (fun _ => Real.rpow_nonneg (norm_nonneg _) _) hi ht
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hroot) _))

theorem partition_rotate {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (θ : Angles N) :
    partition s (fun j => rotateAngle a (θ j)) = partition s θ := by
  unfold partition
  congr 1
  have hm : Measurable fun t : ℝ => ‖characteristic θ (unitPoint t)‖ ^ (2*s) :=
    ((continuous_anglePower hs N).comp (continuous_const.prodMk continuous_id)).measurable
  calc
    _ = ∫ t, ‖characteristic θ (unitPoint (rotateAngle (-a) t))‖ ^ (2*s) ∂angleVolume := by
      apply integral_congr_ae
      filter_upwards with t
      rw [characteristic_rotate, unitPoint_rotateAngle, sub_eq_add_neg]
    _ = _ := integral_rotateAngle (-a) hm

theorem q_eq_characteristic_div {N : ℕ} {θ : Angles N}
    (hθ : characteristic θ 1 ≠ 0) (z : ℂ) :
    q θ z = characteristic θ z / characteristic θ 1 := by
  unfold q characteristic
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hU : unitPoint (θ i) ≠ 0 := Complex.exp_ne_zero _
  have ha : 1 - unitPoint (θ i) ≠ 0 := by
    intro he
    have hi : unitPoint (θ i) = 1 := (sub_eq_zero.mp he).symm
    exact (Finset.prod_ne_zero_iff.mp hθ i (Finset.mem_univ i))
      (by simp [unitPoint_neg, hi])
  rw [unitPoint_neg]
  have hd : 1 - (1 : ℂ) * (unitPoint (θ i))⁻¹ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by simpa only [characteristic, unitPoint_neg] using hθ)
      i (Finset.mem_univ i)
  apply (div_eq_div_iff ha hd).2
  field_simp [hU]
  ring

theorem jacobiPartition_eq_div {N : ℕ} {s : ℝ} {θ : Angles N}
    (hθ : characteristic θ 1 ≠ 0) :
    jacobiPartition s θ = partition s θ / ‖characteristic θ 1‖ ^ (2*s) := by
  unfold jacobiPartition partition
  simp_rw [q_eq_characteristic_div hθ, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _),
    integral_div, mul_div_assoc]

theorem onePointMoment_eq_normalizerRatio {β r : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    onePointMoment β r N = jacobiZ β r N / circularZ β N := by
  exact integral_circularLaw hβ N _

private theorem integrable_angleProduct {N : ℕ} {f : Angles N × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((anglesVolume N).prod angleVolume) := by
  let box : Set (Angles N) := Set.pi Set.univ fun _ => Icc (-Real.pi) Real.pi
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hs : (Set.pi Set.univ fun _ : Fin N => angleInterval) ⊆ box := by
    intro x hx i hi
    exact Ico_subset_Icc_self (hx i hi)
  rw [anglesVolume_eq_restrict, angleVolume, Measure.prod_restrict]
  change Integrable f (volume.restrict ((Set.pi Set.univ fun _ : Fin N => angleInterval) ×ˢ angleInterval))
  exact (hf.continuousOn.integrableOn_compact (hbox.prod isCompact_Icc)).mono_set
    (Set.prod_mono hs Ico_subset_Icc_self)

private theorem weighted_moment_anchor (N : ℕ) {β s k : ℝ}
    (hβ : 0 ≤ β) (hs : 0 ≤ s) :
    (∫ θ, circularWeight β θ * partition s θ ^ k ∂anglesVolume N) =
      ∫ θ, circularWeight β θ * ‖characteristic θ 1‖ ^ (2*s) *
        partition s θ ^ (k-1) ∂anglesVolume N := by
  let H (θ : Angles N) (t : ℝ) :=
    circularWeight β θ * ‖characteristic θ (unitPoint t)‖ ^ (2*s) * partition s θ ^ (k-1)
  have hP : Continuous (fun θ : Angles N => partition s θ ^ (k-1)) :=
    (continuous_partition hs N).rpow_const (fun θ => Or.inl (partition_pos hs θ).ne')
  have hH : Continuous (Function.uncurry H) :=
    (((continuous_circularWeight hβ N).comp continuous_fst).mul
      (continuous_anglePower hs N)).mul (hP.comp continuous_fst)
  have hI : Integrable (Function.uncurry H) ((anglesVolume N).prod angleVolume) :=
    integrable_angleProduct hH
  have hrotate (t : ℝ) :
      (∫ θ, H θ t ∂anglesVolume N) = ∫ θ, H θ 0 ∂anglesVolume N := by
    have hm : Measurable (fun θ => H θ t) :=
      (hH.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← integral_rotateAngles N t hm]
    apply integral_congr_ae
    filter_upwards with θ
    simp [H, circularWeight_rotate, partition_rotate hs, characteristic_rotate]
  have hmass : angleVolume.real Set.univ = 2 * Real.pi := by
    simp [Measure.real, angleVolume, angleInterval, Real.volume_Ico, Real.pi_pos.le]
    ring
  calc
    _ = (2 * Real.pi)⁻¹ * (∫ θ, ∫ t, H θ t ∂angleVolume ∂anglesVolume N) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with θ
      have hp : 0 < partition s θ := partition_pos hs θ
      rw [show k = 1 + (k-1) by ring, Real.rpow_add hp, Real.rpow_one]
      simp only [H, integral_mul_const, integral_const_mul]
      unfold partition
      ring
    _ = (2 * Real.pi)⁻¹ * (∫ t, ∫ θ, H θ 0 ∂anglesVolume N ∂angleVolume) := by
      rw [integral_integral_swap hI]
      simp_rw [hrotate]
    _ = _ := by
      rw [integral_const, hmass, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
      simp [H]

private theorem tilt_moment_integrand {N : ℕ} {β k s : ℝ} {θ : Angles N}
    (hs : 0 ≤ s) (hθ : characteristic θ 1 ≠ 0) :
    jacobiWeight β (k*s) θ * jacobiPartition s θ ^ (k-1) =
      circularWeight β θ * ‖characteristic θ 1‖ ^ (2*s) * partition s θ ^ (k-1) := by
  have hp : 0 < ‖characteristic θ 1‖ := norm_pos_iff.mpr hθ
  have hB : 0 < ‖characteristic θ 1‖ ^ (2*s) := Real.rpow_pos_of_pos hp _
  rw [jacobiPartition_eq_div hθ,
    Real.div_rpow (partition_pos hs θ).le hB.le]
  unfold jacobiWeight
  have hpow : ‖characteristic θ 1‖ ^ (2 * (k*s)) = (‖characteristic θ 1‖ ^ (2*s)) ^ (k-1 + 1) := by
    rw [← Real.rpow_mul hp.le]
    congr 1
    ring
  rw [hpow, Real.rpow_add hB, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hB (k-1)).ne']

/-- Proposition 2.3, with real moment exponents in the range stated in the paper. -/
theorem prove_proposition2_3 : proposition2_3 := by
  intro β k s N hβ hk hs
  have hks : 0 ≤ k*s := (mul_pos hk hs).le
  have hZ := jacobiZ_pos hβ.le hks N
  unfold moment
  rw [integral_circularLaw hβ.le N, weighted_moment_anchor N hβ.le hs.le,
    onePointMoment_eq_normalizerRatio hβ.le, integral_jacobiLaw hβ.le hks N]
  have htilt :
      (∫ θ, jacobiWeight β (k*s) θ * jacobiPartition s θ ^ (k-1) ∂anglesVolume N) =
        ∫ θ, circularWeight β θ * ‖characteristic θ 1‖ ^ (2*s) *
          partition s θ ^ (k-1) ∂anglesVolume N := by
    apply integral_congr_ae
    filter_upwards [characteristic_one_ne_zero_ae N] with θ hθ
    exact tilt_moment_integrand hs.le hθ
  rw [htilt, div_mul_div_comm, mul_comm (jacobiZ β (k*s) N), mul_div_mul_right _ _ hZ.ne']

end SineBetaMom

end
