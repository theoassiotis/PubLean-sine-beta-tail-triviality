module

public import SineBetaMom.ReversedCanonicalPhase
public import SineBetaMom.DiracReflectRotateMeasure
public import SineBetaMom.FiniteJacobiCanonicalRealL2

@[expose] public section

open Filter Matrix MeasureTheory Set unitInterval
open scoped BigOperators ENNReal Interval Matrix Topology

namespace SineBetaMom

/-- Lower reversed height growth gives precisely the inverse-height
integrability used in the unweighted L² frame. -/
theorem integrable_diracTime_inv_height_of_powerLower {P : DiracPath} {a η C : ℝ}
    (hC : 0 < C) (hr : -1 < a-η) (hy : Measurable P.y)
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t) :
    Integrable (fun t => (P.y t)⁻¹) diracTimeVolume := by
  rw [diracTimeVolume,Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hP := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul C)
  apply hP.mono' hy.inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  have hL : 0 < C⁻¹*t^(-a+η) := mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)
  have hY : 0 < P.y t := hL.trans_le (hLower t ht)
  change ‖(P.y t)⁻¹‖ ≤ C*t^(a-η)
  rw [Real.norm_of_nonneg (inv_pos.mpr hY).le]
  refine (inv_anti₀ hL (hLower t ht)).trans_eq ?_
  rw [mul_inv,inv_inv,← Real.rpow_neg ht.1.le]
  congr 2
  ring

theorem diracFrameCoordinates_eq_reversedCanonicalFrameVector (P : DiracPath)
    (H : ℝ → Fin 2 → ℝ) (t : ℝ) :
    (diracFrameCoordinates P H (t,0) = (Real.sqrt (2*P.y t))⁻¹ *
      (reversedCanonicalFrameVector P H t).1) ∧
    (diracFrameCoordinates P H (t,1) = (Real.sqrt (2*P.y t))⁻¹ *
      (reversedCanonicalFrameVector P H t).2) := by
  unfold diracFrameCoordinates diracFrame reversedCanonicalFrameVector
  constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] <;> ring

theorem aestronglyMeasurable_diracFrameCoordinates_of_continuousOn {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y) {H : ℝ → Fin 2 → ℝ}
    (hH : ContinuousOn H (Icc (0:ℝ) 1)) :
    AEStronglyMeasurable (diracFrameCoordinates P H) diracHilbertVolume := by
  have hH' : AEMeasurable H diracTimeVolume :=
    (hH.mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  have hV (i : Fin 2) : AEMeasurable (fun t => (diracFrame P t *ᵥ H t) i) diracTimeVolume := by
    have h := Finset.aemeasurable_sum Finset.univ (fun j _ =>
      (measurable_diracFrame_entries hx hy i j).aemeasurable.mul (hH'.eval j))
    convert h using 1
    funext t
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.mul_apply]
  have hPair (i : Fin 2) : AEMeasurable (fun p : ℝ × Fin 2 => (diracFrame P p.1 *ᵥ H p.1) i)
      diracHilbertVolume :=
    (hV i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hSum := Finset.aemeasurable_sum Finset.univ (fun i _ =>
    (hPair i).indicator ((measurableSet_singleton i).preimage measurable_snd))
  apply AEMeasurable.aestronglyMeasurable
  convert hSum using 1
  funext p
  simp [diracFrameCoordinates,Set.indicator,Finset.sum_apply]

set_option maxHeartbeats 600000 in
/-- The normalized canonical solution has finite energy in the actual
unweighted operator space, even when the left endpoint is singular. -/
theorem memLp_reversedDiracGlobalSolution_frameCoordinates {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    MemLp (diracFrameCoordinates P (reversedDiracGlobalSolution ha hA z)) 2 diracHilbertVolume := by
  let H := reversedDiracGlobalSolution ha hA z
  have hAug : Continuous (fun t : I => (z,t)) := continuous_const.prodMk continuous_id
  let W₀ : C(ℝ×I, ℝ × ℝ) :=
    ⟨fun p => reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA p.1) p.2,
      continuous_reversedCanonicalGlobalFrame ha hC hη hη₃ hx hy hLower hUpper hX hA⟩
  let W := W₀.comp (⟨fun t : I => (z,t),hAug⟩ : C(I,ℝ×I))
  have hHC : Continuous H := by
    have hG := continuous_reversedCanonicalExtend zero_le_one
      (reversedDiracWeightedGlobalSolution ha zero_le_one hA z)
    apply continuous_pi
    intro i
    fin_cases i
    · exact hG.fst
    · exact (Real.continuous_rpow_const ha).mul hG.snd
  have hMeas := aestronglyMeasurable_diracFrameCoordinates_of_continuousOn hxM hyM hHC.continuousOn
  apply (memLp_two_iff_integrable_sq hMeas).mpr
  have hW : Integrable (fun p : ℝ × Fin 2 => (‖W‖^2/2)*(P.y p.1)⁻¹) diracHilbertVolume :=
    ((integrable_diracTime_inv_height_of_powerLower hC (by linarith) hyM hLower).const_mul (‖W‖^2/2)).comp_fst
      (Measure.count : Measure (Fin 2))
  refine hW.mono' ((hMeas.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable) ?_
  have hT : ∀ᵐ p : ℝ × Fin 2 ∂diracHilbertVolume, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_diracTimeVolume_mem_Ioo
  filter_upwards [hT] with p hp
  have hPos : 0 < P.y p.1 :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hp.1 _)).trans_le
      (hLower p.1 (Ioo_subset_Ioc_self hp))
  let t : I := ⟨p.1,Ioo_subset_Icc_self hp⟩
  have hU := ContinuousMap.norm_coe_le_norm W t
  have hN {v : ℝ} (hv : ‖v‖ ≤ ‖W‖) :
      (Real.sqrt (2*P.y p.1))⁻¹^2 * v^2 ≤ (‖W‖^2/2)*(P.y p.1)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv]
    have h2 : v^2 ≤ ‖W‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hv) 2
    calc
      _ ≤ (2:ℝ)⁻¹ * (P.y p.1)⁻¹ * ‖W‖^2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases Fin.eq_zero_or_eq_succ p.2 with h | ⟨j,hj⟩
  · rw [show p = (p.1,0) from Prod.ext rfl h,
      (diracFrameCoordinates_eq_reversedCanonicalFrameVector P H p.1).1,mul_pow]
    exact hN ((le_max_left _ _).trans hU)
  · have hj₀ : j = 0 := Fin.eq_zero j
    have h : p.2 = 1 := by simpa [hj₀] using hj
    rw [show p = (p.1,1) from Prod.ext rfl h,
      (diracFrameCoordinates_eq_reversedCanonicalFrameVector P H p.1).2,mul_pow]
    exact hN ((le_max_right _ _).trans hU)

/-- The L² class is nonzero because its pointwise frame is nonzero at
each interior time. The zero-time representative is immaterial. -/
theorem reversedDiracGlobalSolution_frameCoordinates_toLp_ne_zero {P : DiracPath} {a : ℝ}
    (ha : 0 ≤ a) (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hPos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < P.y t)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ)
    (hLp : MemLp (diracFrameCoordinates P (reversedDiracGlobalSolution ha hA z)) 2 diracHilbertVolume) :
    hLp.toLp (diracFrameCoordinates P (reversedDiracGlobalSolution ha hA z)) ≠ 0 := by
  let H := reversedDiracGlobalSolution ha hA z
  intro hbad
  have hEq := hLp.coeFn_toLp
  rw [hbad] at hEq
  have hZ : ∀ᵐ p ∂diracHilbertVolume, diracFrameCoordinates P H p = 0 := by
    filter_upwards [hEq,Lp.coeFn_zero ℝ 2 diracHilbertVolume] with p h₁ h₂
    exact h₁.symm.trans h₂
  have hFalse : ∀ᵐ t ∂diracTimeVolume, False := by
    filter_upwards [ae_diracTime_forall_coordinates hZ,ae_diracTimeVolume_mem_Ioo] with t ht hI
    let s : I := ⟨t,Ioo_subset_Icc_self hI⟩
    have hN := reversedCanonicalGlobalFrame_ne_zero ha hx hy hPos hA z s
    have hP := diracFrameCoordinates_eq_reversedCanonicalFrameVector P H t
    have hScalar : (Real.sqrt (2*P.y t))⁻¹ ≠ 0 := by
      have := hPos t (Ioo_subset_Ioc_self hI)
      positivity
    apply hN
    apply Prod.ext
    · exact (mul_eq_zero.mp (hP.1.symm.trans (ht 0))).resolve_left hScalar
    · exact (mul_eq_zero.mp (hP.2.symm.trans (ht 1))).resolve_left hScalar
  rw [ae_iff] at hFalse
  have hVol : diracTimeVolume Set.univ = 1 := by
    rw [diracTimeVolume,Measure.restrict_apply_univ,Real.volume_Ico]
    norm_num
  simp [hVol] at hFalse

end SineBetaMom

end
