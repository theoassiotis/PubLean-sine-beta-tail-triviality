module

public import SineBetaMom.DiracGreenLeftPower
public import SineBetaMom.DiracReflectRotateMeasure

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The same integrable triangular envelope used at the right endpoint
also covers the singular left endpoint after reflecting Lebesgue time. -/
theorem integrable_diracResolventKernel_sq_of_leftPower {P : DiracPath} {C a η : ℝ}
    (hC : 0 < C) (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₄ : 4*η < 1)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hLow : ∀ t ∈ Ioo (0 : ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hHigh : ∀ t ∈ Ioo (0 : ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioo (0 : ℝ) 1, |P.x t| ≤ C*t^(-a-η)) :
    Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume) := by
  let r := a-η
  let s := -a-3*η
  let M := ((C+|P.endpoint|)^2+1)*(C/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let refl (p : ℝ × ℝ) := (diracTimeReflect p.1,diracTimeReflect p.2)
  let E p := diracPowerEnvelope s r (refl p)
  have hRefl : MeasurePreserving refl (diracTimeVolume.prod diracTimeVolume)
      (diracTimeVolume.prod diracTimeVolume) := measurePreserving_diracTimeReflect.prod measurePreserving_diracTimeReflect
  have hE : Integrable E (diracTimeVolume.prod diracTimeVolume) :=
    hRefl.integrable_comp_of_integrable (integrable_diracPowerEnvelope (by dsimp [r]; linarith)
      (by dsimp [r,s]; linarith))
  have hm : ∀ᵐ p ∂diracTimeVolume.prod diracTimeVolume, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae ae_diracTimeVolume_mem_Ioo).and
      (Measure.quasiMeasurePreserving_snd.ae ae_diracTimeVolume_mem_Ioo)
  have hK := measurable_diracResolventKernel P hx hy
  have hMeas : Measurable (fun p => ‖diracResolventKernel P p‖^2) := by
    simp_rw [diracMatrix_frobenius_norm_sq]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hK.eval_matrix (i := i) (j := j)).pow_const (2 : ℕ)
  refine (hE.const_mul (4*(C/2)*M)).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [hm] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hPos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < P.y t :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLow t ht)
  have hRight {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 2) :
      (diracGreenVector P true t i)^2 ≤ M*t^s :=
    diracGreenVector_right_sq_le_leftPower hC ha hη ⟨ht.1,ht.2.le⟩ (hLow t ht) (hHigh t ht) (hX t ht) i
  have hLeft {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : Fin 2) :
      (diracGreenVector P false t i)^2 ≤ (C/2)*t^r := diracGreenVector_left_sq_le_leftPower hC ht.1 (hLow t ht) i
  have hElt (i j : Fin 2) : (diracResolventKernel P p i j)^2 ≤ ((C/2)*M)*E p := by
    rw [show p = (p.1,p.2) from Prod.eta p |>.symm, diracResolventKernel_eq_greenVectors P
      (hPos _ hp.1) (hPos _ hp.2)]
    by_cases hs : p.1 < p.2
    · have hr : 1-p.2 ≤ 1-p.1 := sub_le_sub_left hs.le 1
      simp only [if_pos hs, mul_pow, E, refl, diracPowerEnvelope, diracTimeReflect_apply,
        min_eq_right hr,max_eq_left hr,sub_sub_cancel]
      refine (mul_le_mul (hLeft hp.1 i) (hRight hp.2 j) (sq_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hp.1.1.le _))).trans_eq ?_
      ring
    · have hr : 1-p.1 ≤ 1-p.2 := sub_le_sub_left (le_of_not_gt hs) 1
      simp only [if_neg hs, mul_pow, E, refl, diracPowerEnvelope, diracTimeReflect_apply,
        min_eq_left hr,max_eq_right hr,sub_sub_cancel]
      refine (mul_le_mul (hRight hp.1 i) (hLeft hp.2 j) (sq_nonneg _)
        (mul_nonneg hM (Real.rpow_nonneg hp.1.1.le _))).trans_eq ?_
      ring
  rw [diracMatrix_frobenius_norm_sq]
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ((C/2)*M)*E p :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hElt i j
    _ = _ := by simp [Fin.sum_univ_two]; ring

end SineBetaMom

end
