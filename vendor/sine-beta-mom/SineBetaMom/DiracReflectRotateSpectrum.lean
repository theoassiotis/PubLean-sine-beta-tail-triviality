module

public import SineBetaMom.DiracReflectRotateOperator
public import SineBetaMom.DiracSpectralMeasurableCounts

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

private noncomputable def transportSignedDiagonalSpectrum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B : E →L[ℝ] E}
    (S : SignedDiagonalSpectrum A) (U : E ≃ₗᵢ[ℝ] E) (hU : ∀ f : E, B (U f) = U (A f)) :
    SignedDiagonalSpectrum B := by
  let b := HilbertBasis.ofRepr (U.symm.trans S.basis.repr)
  have hb (i : S.index) : b i = U (S.basis i) := by
    classical
    rw [← b.repr_symm_single, ← S.basis.repr_symm_single]
    rfl
  exact {
    index := S.index
    countable_index := S.countable_index
    basis := b
    ev := S.ev
    diagonal := fun i => by rw [hb, hU, S.diagonal, map_smul]
    positive := S.positive
    negative := S.negative }

private theorem intValue_eq_of_signedDiagonalSpectrum_intertwine {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B : E →L[ℝ] E}
    (S : SignedDiagonalSpectrum A) (R : SignedDiagonalSpectrum B) (hSymm : B.IsSymmetric)
    (U : E ≃ₗᵢ[ℝ] E) (hU : ∀ f : E, B (U f) = U (A f)) : R.intValue = S.intValue := by
  let R' := transportSignedDiagonalSpectrum S U hU
  have hTransport (k : ℤ) : R'.intValue k = S.intValue k := rfl
  funext k
  have h := R.abs_sub_le_operatorNorm R' hSymm hSymm (Equiv.intEquivNatSumNat k)
  change |R.intValue k - R'.intValue k| ≤ ‖B - B‖ at h
  rw [sub_self, norm_zero, hTransport] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- The signed reciprocal spectral lists, including multiplicity and any
zero padding, agree under the reflection and rotation of Lemma 41. -/
theorem diracResolventSpectrum_reflectRotate_intValue {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y) (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    (diracResolventSpectrum (diracReflectRotate P) (measurable_diracReflectRotate_x P hx hy)
      (measurable_diracReflectRotate_y P hx hy) (integrable_diracResolventKernel_reflectRotate hPos hI)).intValue =
      (diracResolventSpectrum P hx hy hI).intValue := by
  let Q := diracReflectRotate P
  let hQx := measurable_diracReflectRotate_x P hx hy
  let hQy := measurable_diracReflectRotate_y P hx hy
  let hQI := integrable_diracResolventKernel_reflectRotate hPos hI
  exact intValue_eq_of_signedDiagonalSpectrum_intertwine (diracResolventSpectrum P hx hy hI)
    (diracResolventSpectrum Q hQx hQy hQI) (diracResolventOperator_isSymmetric Q hQx hQy hQI)
    (diracReflectRotateL2 hx hy hPos) (diracResolventOperator_reflectRotate_intertwine hx hy hPos hI)

/-- The unweighted reflection preserves the complete trace-normalized
secular function, since both the signed spectrum and integral trace agree. -/
theorem diracResolventSecular_reflectRotate {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y) (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    diracResolventSecular (diracReflectRotate P) (measurable_diracReflectRotate_x P hx hy)
      (measurable_diracReflectRotate_y P hx hy) (integrable_diracResolventKernel_reflectRotate hPos hI) =
      diracResolventSecular P hx hy hI := by
  unfold diracResolventSecular
  rw [diracResolventSpectrum_reflectRotate_intValue hx hy hPos hI,
    integral_diracTraceIntegrand_reflectRotate hPos]

/-- All reciprocal spectral counting observations agree, in particular
every joint rational interval count used to couple the phase model. -/
theorem diracResolventSpectrum_reflectRotate_counts {P : DiracPath}
    (hx : Measurable P.x) (hy : Measurable P.y) (hPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < P.y t)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (A : Set ℝ) :
    (reciprocalSpectralPoints ((diracResolventSpectrum (diracReflectRotate P)
      (measurable_diracReflectRotate_x P hx hy) (measurable_diracReflectRotate_y P hx hy)
      (integrable_diracResolventKernel_reflectRotate hPos hI)).intValue) ∩ A).encard =
      (reciprocalSpectralPoints (diracResolventSpectrum P hx hy hI).intValue ∩ A).encard := by
  rw [diracResolventSpectrum_reflectRotate_intValue hx hy hPos hI]

end SineBetaMom

end
