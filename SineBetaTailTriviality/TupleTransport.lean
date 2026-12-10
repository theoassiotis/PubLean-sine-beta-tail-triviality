module

public import SineBetaTailTriviality.Gibbs
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace SineBetaTailTriviality

/-- Apply the real homeomorphism to every label. The empty sector is included. -/
noncomputable def tupleTransport (e : ℝ ≃ₜ ℝ) (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ => e.toMeasurableEquiv)

@[simp] theorem tupleTransport_apply (e : ℝ ≃ₜ ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    tupleTransport e n x i = e (x i) := rfl

/-- The Jacobian is the product of the absolute values of the scalar derivatives. -/
noncomputable def tupleJacobian {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal |d (x i)|

private noncomputable def tupleDerivative {n : ℕ} (d : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i

private theorem det_tupleDerivative {n : ℕ} (d : Fin n → ℝ) :
    (tupleDerivative d).det = ∏ i, d i := by
  classical
  let b := Pi.basisFun ℝ (Fin n)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hMatrix : LinearMap.toMatrix b b (tupleDerivative d).toLinearMap = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [b, tupleDerivative, Pi.basisFun_apply]
    · simp [b, tupleDerivative, Pi.basisFun_apply, hij]
  rw [hMatrix, Matrix.det_diagonal]

private theorem hasFDerivAt_tupleTransport (e : ℝ ≃ₜ ℝ) {n : ℕ} {x : Fin n → ℝ}
    {d : ℝ → ℝ} (hd : ∀ i, HasDerivAt e (d (x i)) (x i)) :
    HasFDerivAt (tupleTransport e n) (tupleDerivative (fun i => d (x i))) x := by
  apply hasFDerivAt_pi.2
  intro i
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (d (x i))
  have hi : HasFDerivAt (fun v : Fin n → ℝ => v i) L x := hasFDerivAt_apply i x
  have hd' : HasFDerivAt e D (x i) := (hd i).hasFDerivAt
  have h := hd'.comp x hi
  have hD : D.comp L = d (x i) • L := by
    ext v
    change v i * d (x i) = d (x i) * v i
    exact mul_comm _ _
  rw [hD] at h
  exact h

private theorem volume_image_null_real (e : ℝ ≃ₜ ℝ) {K : ℝ≥0} (he : LipschitzWith K e)
    {D : Set ℝ} (hD : (volume : Measure ℝ) D = 0) : (volume : Measure ℝ) (e '' D) = 0 := by
  have h := he.hausdorffMeasure_image_le (show 0 ≤ (1 : ℝ) by norm_num) D
  rw [hausdorffMeasure_real, hD, mul_zero] at h
  exact le_zero_iff.mp h

/-- Finite-sector change of variables for the coordinatewise map, v1 Lemma 2.1.
The measurable set `D` records where the scalar derivative agrees with `d`. -/
theorem map_labelledInteriorVolume_withDensity_jacobian (e : ℝ ≃ₜ ℝ) {K : ℝ≥0}
    (he : LipschitzWith K e) (W : BoundedRegion) (hW : e '' W.carrier = W.carrier)
    (n : ℕ) (d : ℝ → ℝ) {D : Set ℝ} (hD : MeasurableSet D)
    (hDFull : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ D)
    (hDeriv : ∀ x ∈ D, HasDerivAt e (d x) x) :
    ((labelledInteriorVolume W n).withDensity (tupleJacobian d)).map (tupleTransport e n) =
      labelledInteriorVolume W n := by
  let s := univ.pi (fun _ : Fin n => W.carrier ∩ D)
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ => W.measurable.inter hD
  have hFullImage : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ e '' D := by
    rw [ae_iff] at hDFull ⊢
    have h := volume_image_null_real e he (D := Dᶜ) hDFull
    rwa [image_compl_eq e.bijective] at h
  have hsVolume : (volume : Measure (Fin n → ℝ)).restrict s = labelledInteriorVolume W n := by
    rw [volume_pi, Measure.restrict_pi_pi]
    unfold labelledInteriorVolume
    apply congrArg Measure.pi
    funext i
    apply Measure.restrict_congr_set
    filter_upwards [hDFull] with x hx
    simp [hx]
  have hImage : tupleTransport e n '' s = univ.pi (fun _ : Fin n => W.carrier ∩ e '' D) := by
    change Pi.map (fun _ : Fin n => (e : ℝ → ℝ)) ''
      (univ.pi (fun _ : Fin n => W.carrier ∩ D)) = _
    rw [piMap_image_univ_pi]
    simp [image_inter e.injective, hW]
  have hImageVolume : (volume : Measure (Fin n → ℝ)).restrict (tupleTransport e n '' s) =
      labelledInteriorVolume W n := by
    rw [hImage, volume_pi, Measure.restrict_pi_pi]
    unfold labelledInteriorVolume
    apply congrArg Measure.pi
    funext i
    apply Measure.restrict_congr_set
    filter_upwards [hFullImage] with x hx
    simp [hx]
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (Fin n → ℝ))
    hs.nullMeasurableSet (fun x hx => (hasFDerivAt_tupleTransport e fun i =>
      hDeriv (x i) (hx i (mem_univ i)).2).hasFDerivWithinAt)
    (tupleTransport e n).injective.injOn
  have hJac : (fun x : Fin n → ℝ => ENNReal.ofReal |(tupleDerivative (fun i => d (x i))).det|) =
      tupleJacobian d := by
    funext x
    rw [det_tupleDerivative, Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · exact fun _ _ => abs_nonneg _
  rwa [hJac, hsVolume, hImageVolume] at h

/-- The Jacobian factor in the pushforward of a labelled-sector density. -/
theorem map_withDensity_div_jacobian {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) (J p : X → ℝ≥0∞) (hJ : Measurable J)
    (hp : Measurable p) (hJ₀ : ∀ᵐ x ∂μ, J x ≠ 0) (hJtop : ∀ᵐ x ∂μ, J x ≠ ⊤)
    (hMap : (μ.withDensity J).map e = μ) :
    (μ.withDensity p).map e = μ.withDensity (fun y => p (e.symm y) / J (e.symm y)) := by
  ext A hA
  rw [e.measurableEmbedding.map_apply, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (e.measurable hA), ← lintegral_indicator hA]
  let g := A.indicator (fun y => p (e.symm y) / J (e.symm y))
  have hg : Measurable g := ((hp.comp e.symm.measurable).div
    (hJ.comp e.symm.measurable)).indicator hA
  change (∫⁻ x, (e ⁻¹' A).indicator p x ∂μ) = ∫⁻ y, g y ∂μ
  calc
    _ = ∫⁻ x, J x * g (e x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hJ₀, hJtop] with x h0 hTop
      by_cases hx : e x ∈ A
      · simp only [g]
        rw [indicator_of_mem (show x ∈ e ⁻¹' A from hx), indicator_of_mem hx,
          e.symm_apply_apply, ENNReal.mul_div_cancel h0 hTop]
      · simp only [g]
        rw [indicator_of_notMem (show x ∉ e ⁻¹' A from hx), indicator_of_notMem hx,
          mul_zero]
    _ = ∫⁻ x, g (e x) ∂μ.withDensity J :=
      (lintegral_withDensity_eq_lintegral_mul μ hJ (hg.comp e.measurable)).symm
    _ = _ := by rw [← lintegral_map hg e.measurable, hMap]

/-- The ratio to the untransformed sector density, including its partition factor. -/
theorem map_withDensity_eq_density_ratio {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) (J p : X → ℝ≥0∞) (hJ : Measurable J)
    (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, p x ≠ 0) (hptop : ∀ᵐ x ∂μ, p x ≠ ⊤)
    (hJ₀ : ∀ᵐ x ∂μ, J x ≠ 0) (hJtop : ∀ᵐ x ∂μ, J x ≠ ⊤)
    (hMap : (μ.withDensity J).map e = μ) :
    (μ.withDensity p).map e = (μ.withDensity p).withDensity
      (fun y => (p (e.symm y) / J (e.symm y)) / p y) := by
  let r : X → ℝ≥0∞ := fun y => (p (e.symm y) / J (e.symm y)) / p y
  have hr : Measurable r := ((hp.comp e.symm.measurable).div
    (hJ.comp e.symm.measurable)).div hp
  change (μ.withDensity p).map e = (μ.withDensity p).withDensity r
  rw [map_withDensity_div_jacobian e μ J p hJ hp hJ₀ hJtop hMap, ← withDensity_mul μ hp hr]
  apply withDensity_congr_ae
  filter_upwards [hp₀, hptop] with y h0 hTop
  exact (ENNReal.mul_div_cancel h0 hTop).symm

end SineBetaTailTriviality

end
