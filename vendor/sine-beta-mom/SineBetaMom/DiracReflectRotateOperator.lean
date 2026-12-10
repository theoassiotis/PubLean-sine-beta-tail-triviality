module

public import SineBetaMom.DiracReflectRotateL2
public import SineBetaMom.DiracGreenAction

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius

namespace SineBetaMom

private theorem ae_diracResolventOperator_timeIntegral (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (f : DiracHilbertSpace) :
    ∀ᵐ s ∂diracTimeVolume, ∀ i : Fin 2,
      let F := fun t => (diracResolventKernel P (s,t) *ᵥ (fun j => f (t,j))) i
      diracResolventOperator P hx hy hI f (s,i) = (∫ t, F t ∂diracTimeVolume) ∧
        Integrable F diracTimeVolume := by
  let M := diracResolventKernel P
  let K := diracKernelAsL2 M (measurable_diracResolventKernel P hx hy) hI
  have hEq : ∀ᵐ p ∂diracHilbertVolume,
      (fun q => K (p,q)) =ᵐ[diracHilbertVolume] (fun q => M (p.1,q.1) p.2 q.2) :=
    Measure.ae_ae_of_ae_prod (diracKernelAsL2_ae_eq (measurable_diracResolventKernel P hx hy) hI)
  have hInt : ∀ᵐ p ∂diracHilbertVolume,
      Integrable (fun q => M (p.1,q.1) p.2 q.2 * f q) diracHilbertVolume := by
    filter_upwards [ae_L2Kernel_section_memLp K, hEq] with p hp he
    exact integrable_realL2_product ((memLp_congr_ae he).mp hp) (Lp.memLp f)
  filter_upwards [ae_diracHilbertVolume_coordinates (diracResolventOperator_ae_integral P hx hy hI f),
    ae_diracHilbertVolume_coordinates hInt] with s hA hJ i
  have hi : Integrable (fun q => M (s,q.1) i q.2 * f q) (diracTimeVolume.prod Measure.count) := hJ i
  dsimp only
  constructor
  · rw [hA i]
    change (∫ q, M (s,q.1) i q.2 * f q ∂diracTimeVolume.prod Measure.count) = _
    rw [integral_prod _ hi]
    simp only [integral_count, Matrix.mulVec, dotProduct, M]
  · simpa only [integral_count, Matrix.mulVec, dotProduct, M] using hi.integral_prod_left

theorem ae_diracReflectRotateL2_coordinates {P : DiracPath} (hx : Measurable P.x) (hy : Measurable P.y)
    (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t) (f : DiracHilbertSpace) :
    ∀ᵐ s ∂diracTimeVolume, ∀ i : Fin 2,
      diracReflectRotateL2 hx hy hPos f (s,i) =
        (diracReflectOrthogonal P (diracTimeReflect s) *ᵥ (fun j => f (diracTimeReflect s,j))) i :=
  ae_diracHilbertVolume_coordinates (ae_diracReflectRotateL2 hx hy hPos f)

private theorem diracReflectOrthogonal_intertwine_mulVec {P : DiracPath} {t : ℝ} (ht : 0 < P.y t)
    (L K : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (L * K * (diracReflectOrthogonal P t)ᵀ) *ᵥ (diracReflectOrthogonal P t *ᵥ v) =
      L *ᵥ (K *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (L*K), diracReflectOrthogonal_transpose,
    diracReflectOrthogonal_mul_self ht, mul_one, Matrix.mulVec_mulVec]

/-- Direct isometric intertwining of the two unweighted Green operators
in Li–Valkó v1, Lemma 41. Both real endpoints may be singular. -/
theorem diracResolventOperator_reflectRotate_intertwine {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y) (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (f : DiracHilbertSpace) :
    diracResolventOperator (diracReflectRotate P) (measurable_diracReflectRotate_x P hx hy)
      (measurable_diracReflectRotate_y P hx hy) (integrable_diracResolventKernel_reflectRotate hPos hI)
      (diracReflectRotateL2 hx hy hPos f) =
      diracReflectRotateL2 hx hy hPos (diracResolventOperator P hx hy hI f) := by
  let U := diracReflectRotateL2 hx hy hPos
  let T := diracResolventOperator P hx hy hI
  let Q := diracReflectRotate P
  let hQx := measurable_diracReflectRotate_x P hx hy
  let hQy := measurable_diracReflectRotate_y P hx hy
  let hQI := integrable_diracResolventKernel_reflectRotate hPos hI
  let R := diracTimeReflect
  let O := diracReflectOrthogonal P
  have hP := measurePreserving_diracTimeReflect.quasiMeasurePreserving.ae
    (ae_diracResolventOperator_timeIntegral P hx hy hI f)
  have hK := Measure.ae_ae_of_ae_prod (ae_diracResolventKernel_reflectRotate hPos)
  apply Lp.ext
  apply ae_diracHilbertVolume_of_coordinates
  filter_upwards [hP, ae_diracResolventOperator_timeIntegral Q hQx hQy hQI (U f),
    ae_diracReflectRotateL2_coordinates hx hy hPos (T f), hK] with s hPs hQs hUs hKs i
  rw [(hQs i).1, hUs i]
  let F (u : ℝ) := diracResolventKernel P (R s,u) *ᵥ (fun j => f (u,j))
  have hTcoord : (fun j => T f (R s,j)) = fun j => ∫ u, F u j ∂diracTimeVolume :=
    funext fun j => (hPs j).1
  calc
    (∫ t, (diracResolventKernel Q (s,t) *ᵥ (fun j => U f (t,j))) i ∂diracTimeVolume) =
        ∫ t, (O (R s) *ᵥ F (R t)) i ∂diracTimeVolume := by
      apply integral_congr_ae
      filter_upwards [hKs, ae_diracReflectRotateL2_coordinates hx hy hPos f, ae_diracTimeVolume_mem_Ioo]
        with t ht hUt hInt
      have hUf : (fun j => U f (t,j)) = O (R t) *ᵥ (fun j => f (R t,j)) := funext hUt
      change diracResolventKernel Q (s,t) =
        O (R s) * diracResolventKernel P (R s,R t) * (O (R t))ᵀ at ht
      rw [ht, hUf]
      exact congrArg (fun v : Fin 2 → ℝ => v i)
        (diracReflectOrthogonal_intertwine_mulVec (hPos _ (diracTimeReflect_mem_Ioo hInt))
          (O (R s)) (diracResolventKernel P (R s,R t)) (fun j => f (R t,j)))
    _ = ∫ u, (O (R s) *ᵥ F u) i ∂diracTimeVolume :=
      measurePreserving_diracTimeReflect.integral_comp' (fun u => (O (R s) *ᵥ F u) i)
    _ = _ := by
      rw [hTcoord]
      simp only [Matrix.mulVec, dotProduct]
      rw [integral_finsetSum _ (fun j _ => ((hPs j).2).const_mul _)]
      simp only [integral_const_mul]
      rfl

/-- The operators are conjugate by the explicitly constructed linear
isometry of the unweighted real L² space. -/
theorem diracResolventOperator_reflectRotate_conj {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y) (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    diracResolventOperator (diracReflectRotate P) (measurable_diracReflectRotate_x P hx hy)
      (measurable_diracReflectRotate_y P hx hy) (integrable_diracResolventKernel_reflectRotate hPos hI) =
      let U := diracReflectRotateL2 hx hy hPos
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((diracResolventOperator P hx hy hI).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
  ext1 f
  let U := diracReflectRotateL2 hx hy hPos
  have h := diracResolventOperator_reflectRotate_intertwine hx hy hPos hI (U.symm f)
  change diracResolventOperator (diracReflectRotate P) (measurable_diracReflectRotate_x P hx hy)
    (measurable_diracReflectRotate_y P hx hy) (integrable_diracResolventKernel_reflectRotate hPos hI)
    (U (U.symm f)) = _ at h
  rw [U.apply_symm_apply] at h
  exact h

end SineBetaMom

end
