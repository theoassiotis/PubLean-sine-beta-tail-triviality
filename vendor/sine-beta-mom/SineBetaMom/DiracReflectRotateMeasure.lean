module

public import SineBetaMom.DiracReflectRotate
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius

namespace SineBetaMom

/-- Reflection across the midpoint preserves the unweighted time measure. -/
def diracTimeReflect : ℝ ≃ᵐ ℝ where
  toFun t := 1-t
  invFun t := 1-t
  left_inv t := by ring
  right_inv t := by ring
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

@[simp] theorem diracTimeReflect_apply (t : ℝ) : diracTimeReflect t = 1-t := rfl

@[simp] theorem diracTimeReflect_involutive (t : ℝ) :
    diracTimeReflect (diracTimeReflect t) = t := by simp

theorem diracTimeReflect_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    diracTimeReflect t ∈ Ioo (0:ℝ) 1 := by
  change 0 < 1-t ∧ 1-t < 1
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem ae_diracTimeVolume_mem_Ioo : ∀ᵐ t ∂diracTimeVolume, t ∈ Ioo (0:ℝ) 1 := by
  rw [diracTimeVolume, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact ae_restrict_mem measurableSet_Ioo

theorem measurePreserving_diracTimeReflect :
    MeasurePreserving diracTimeReflect diracTimeVolume diracTimeVolume := by
  have hBase : MeasurePreserving diracTimeReflect volume volume := volume.measurePreserving_sub_left 1
  have hPre : diracTimeReflect ⁻¹' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
    ext t
    exact ⟨fun h => by
      have h' := diracTimeReflect_mem_Ioo h
      rwa [diracTimeReflect_involutive] at h', diracTimeReflect_mem_Ioo⟩
  have h := hBase.restrict_preimage (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  rw [hPre, Measure.restrict_congr_set Ioo_ae_eq_Ico] at h
  exact h

theorem measurable_diracReflectRotate_x (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y) :
    Measurable (diracReflectRotate P).x := by
  change Measurable fun t => P.endpoint - (P.endpoint^2+1) * (P.endpoint - P.x (1-t)) /
    diracReflectRadiusSq P (1-t)
  unfold diracReflectRadiusSq
  fun_prop

theorem measurable_diracReflectRotate_y (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y) :
    Measurable (diracReflectRotate P).y := by
  change Measurable fun t => (P.endpoint^2+1) * P.y (1-t) / diracReflectRadiusSq P (1-t)
  unfold diracReflectRadiusSq
  fun_prop

theorem measurable_diracReflectOrthogonal (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y) :
    Measurable (diracReflectOrthogonal P) := by
  apply Measurable.of_eval_matrix
  intro i j
  let rInv (t : ℝ) := (Real.sqrt (diracReflectRadiusSq P t))⁻¹
  have hr : Measurable rInv := by
    unfold rInv diracReflectRadiusSq
    fun_prop
  have hd : Measurable (fun t => P.endpoint - P.x t) := measurable_const.sub hx
  fin_cases i <;> fin_cases j
  · exact hr.mul hd
  · exact hr.mul hy
  · exact hr.mul hy
  · exact hr.mul hd.neg

theorem ae_diracTimeVolume_ne (s : ℝ) : ∀ᵐ t ∂diracTimeVolume, t ≠ s := by
  rw [ae_iff]
  simp [diracTimeVolume]

/-- The Green-kernel relation holds on the product time measure, since the
time interval endpoints and coincidence diagonal have measure zero. -/
theorem ae_diracResolventKernel_reflectRotate {P : DiracPath} (hy : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) :
    ∀ᵐ p ∂diracTimeVolume.prod diracTimeVolume,
      diracResolventKernel (diracReflectRotate P) p =
        diracReflectOrthogonal P (diracTimeReflect p.1) *
          diracResolventKernel P (diracTimeReflect p.1,diracTimeReflect p.2) *
          (diracReflectOrthogonal P (diracTimeReflect p.2))ᵀ := by
  have hNe : ∀ᵐ p ∂diracTimeVolume.prod diracTimeVolume, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
    exact Eventually.of_forall fun s => (ae_diracTimeVolume_ne s).mono fun _ h => h.symm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_diracTimeVolume_mem_Ioo,
    Measure.quasiMeasurePreserving_snd.ae ae_diracTimeVolume_mem_Ioo, hNe] with p h₁ h₂ h
  exact diracResolventKernel_reflectRotate h (hy _ (diracTimeReflect_mem_Ioo h₁))
    (hy _ (diracTimeReflect_mem_Ioo h₂))

theorem sum_diracReflectOrthogonal_mulVec_sq {P : DiracPath} {t : ℝ} (ht : 0 < P.y t)
    (v : Fin 2 → ℝ) : (∑ i, (diracReflectOrthogonal P t *ᵥ v) i ^ 2) = ∑ i, v i ^ 2 := by
  let M := diracReflectOrthogonal P t
  have h : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, diracReflectOrthogonal_transpose,
      diracReflectOrthogonal_mul_self ht, Matrix.one_mulVec]
  simpa only [dotProduct, pow_two, M] using h

theorem norm_diracReflectOrthogonal_mul {P : DiracPath} {t : ℝ} (ht : 0 < P.y t)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖diracReflectOrthogonal P t * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [diracMatrix_frobenius_norm_sq, diracMatrix_frobenius_norm_sq]
  calc
    _ = ∑ j, ∑ i, ((diracReflectOrthogonal P t * A) i j)^2 := Finset.sum_comm
    _ = ∑ j, ∑ i, (A i j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_diracReflectOrthogonal_mulVec_sq ht (fun i => A i j)
    _ = _ := Finset.sum_comm

theorem norm_mul_diracReflectOrthogonal_transpose {P : DiracPath} {t : ℝ} (ht : 0 < P.y t)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A * (diracReflectOrthogonal P t)ᵀ‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * _), Matrix.transpose_mul, Matrix.transpose_transpose,
    norm_diracReflectOrthogonal_mul ht, Matrix.frobenius_norm_transpose]

theorem ae_norm_diracResolventKernel_reflectRotate {P : DiracPath}
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) :
    ∀ᵐ p ∂diracTimeVolume.prod diracTimeVolume,
      ‖diracResolventKernel (diracReflectRotate P) p‖ =
        ‖diracResolventKernel P (diracTimeReflect p.1,diracTimeReflect p.2)‖ := by
  filter_upwards [ae_diracResolventKernel_reflectRotate hPos,
    Measure.quasiMeasurePreserving_fst.ae ae_diracTimeVolume_mem_Ioo,
    Measure.quasiMeasurePreserving_snd.ae ae_diracTimeVolume_mem_Ioo] with p hK hs ht
  rw [hK, norm_mul_diracReflectOrthogonal_transpose (hPos _ (diracTimeReflect_mem_Ioo ht)),
    norm_diracReflectOrthogonal_mul (hPos _ (diracTimeReflect_mem_Ioo hs))]

theorem integrable_diracResolventKernel_reflectRotate {P : DiracPath}
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    Integrable (fun p => ‖diracResolventKernel (diracReflectRotate P) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) := by
  have hR := measurePreserving_diracTimeReflect.prod measurePreserving_diracTimeReflect
  apply ((hR.integrable_comp hI.1).mpr hI).congr
  exact (ae_norm_diracResolventKernel_reflectRotate hPos).mono fun p h => congrArg (fun a : ℝ => a^2) h.symm

theorem integral_diracTraceIntegrand_reflectRotate {P : DiracPath}
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) :
    (∫ t, diracTraceIntegrand (diracReflectRotate P) t ∂diracTimeVolume) =
      ∫ t, diracTraceIntegrand P t ∂diracTimeVolume := by
  rw [← measurePreserving_diracTimeReflect.integral_comp' (diracTraceIntegrand P)]
  apply integral_congr_ae
  exact ae_diracTimeVolume_mem_Ioo.mono fun t ht =>
    diracTraceIntegrand_reflectRotate (hPos _ (diracTimeReflect_mem_Ioo ht))

end SineBetaMom

end
