module

public import SineBetaDLR.PeriodicElectricPotential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology BigOperators Gradient Laplacian

namespace SineBetaDLR

noncomputable section

private theorem integrable_mul_on_compact {K : Set Plane} (hK : IsCompact K)
    {f g : Plane → ℝ} (hf : Continuous f) (hf₀ : ∀ X ∉ K, f X = 0)
    (hg : ∀ X ∈ K, ContinuousAt g X) : Integrable (fun X => f X * g X) := by
  have hC : Continuous (fun X => f X * g X) := by
    apply continuous_iff_continuousAt.mpr
    intro X
    by_cases hX : X ∈ K
    · exact hf.continuousAt.mul (hg X hX)
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show X ∈ Kᶜ from hX)] with Y hY
    rw [hf₀ Y hY, zero_mul]
  exact hC.integrable_of_hasCompactSupport (HasCompactSupport.intro hK (fun X hX => by simp [hf₀ X hX]))

private theorem fderiv_apply_fixed {ψ : Plane → ℝ} {X : Plane} (h : ContDiffAt ℝ 2 ψ X)
    (e : Plane) : fderiv ℝ (fun Y => fderiv ℝ ψ Y e) X e =
      iteratedFDeriv ℝ 2 ψ X ![e, e] := by
  rw [iteratedFDeriv_two_apply]
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp X hd.hasFDerivAt).fderiv
  have happly := congrArg (fun L : Plane →L[ℝ] ℝ => L e) he
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using happly

/-- A harmonic potential near the support of a compact test has zero weak
charge pairing. The potential may be singular away from that support. -/
theorem integral_fderiv_harmonicGradient_eq_zero {φ ψ : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hS : HasCompactSupport φ) (hH : HarmonicOnNhd ψ (tsupport φ)) :
    (∫ X, fderiv ℝ φ X (∇ ψ X)) = 0 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let d (i : Fin 2) (X : Plane) := fderiv ℝ ψ X (e i)
  have hC (i : Fin 2) (X : Plane) (hX : X ∈ tsupport φ) : ContDiffAt ℝ 1 (d i) X :=
    ((hH X hX).1.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hV (X : Plane) (hX : X ∉ tsupport φ) : φ X = 0 := image_eq_zero_of_notMem_tsupport hX
  have hD (i : Fin 2) (X : Plane) (hX : X ∉ tsupport φ) : fderiv ℝ φ X (e i) = 0 := by
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hX, zero_apply]
  have h₁ (i : Fin 2) : Integrable (fun X => fderiv ℝ φ X (e i) * d i X) := by
    apply integrable_mul_on_compact hS ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hD i)
    exact fun X hX => (hC i X hX).continuousAt
  have h₂ (i : Fin 2) : Integrable (fun X => φ X * fderiv ℝ (d i) X (e i)) := by
    apply integrable_mul_on_compact hS hφ.continuous hV
    intro X hX
    exact ((hC i X hX).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have h₀ (i : Fin 2) : Integrable (fun X => φ X * d i X) :=
    integrable_mul_on_compact hS hφ.continuous hV (fun X hX => (hC i X hX).continuousAt)
  have hparts (i : Fin 2) :
      (∫ X, fderiv ℝ φ X (e i) * d i X) = -(∫ X, φ X * fderiv ℝ (d i) X (e i)) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₁ i) (h₂ i) (h₀ i)
      (fun X _ => hφ.differentiable one_ne_zero X)
      (fun X hX => (hC i X hX).differentiableAt one_ne_zero)
    linarith
  have hGrad (X : Plane) : fderiv ℝ φ X (∇ ψ X) =
      ∑ i : Fin 2, fderiv ℝ φ X (e i) * d i X := by
    conv_lhs => rw [← e.sum_repr (∇ ψ X)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, real_inner_comm,
      inner_gradient_left]
    dsimp [d]
    ring
  simp_rw [hGrad, integral_finsetSum _ (fun i _ => h₁ i), hparts]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => h₂ i)]
  suffices he : (fun X => ∑ i : Fin 2, φ X * fderiv ℝ (d i) X (e i)) = 0 by rw [he]; simp
  funext X
  by_cases hX : X ∈ tsupport φ
  · change (∑ i : Fin 2, φ X * fderiv ℝ (d i) X (e i)) = 0
    rw [← Finset.mul_sum, show (∑ i : Fin 2, fderiv ℝ (d i) X (e i)) = Δ ψ X from by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ e]
      exact Finset.sum_congr rfl fun i _ => fderiv_apply_fixed (hH X hX).1 (e i),
      (hH X hX).2.eq_of_nhds, Pi.zero_apply, mul_zero]
  · simp [hV X hX]


/-- The fixed real-linear isometry between the energy plane and the complex plane. -/
def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem planeToComplex_onAxis (x : ℝ) : planeToComplex (onAxis x) = (x : ℂ) := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp [onAxis]

theorem laplacian_comp_planeToComplex (f : ℂ → ℝ) (X : Plane) :
    Δ (fun Y => f (planeToComplex Y)) X = Δ f (planeToComplex X) := by
  let L := planeToComplex.toContinuousLinearEquiv
  let b := Complex.orthonormalBasisOneI.map planeToComplex.symm
  have h := L.iteratedFDerivWithin_comp_right f (s := Set.univ) uniqueDiffOn_univ
    (x := X) (mem_univ (L X)) 2
  have h' : iteratedFDeriv ℝ 2 (fun Y => f (planeToComplex Y)) X =
      (iteratedFDeriv ℝ 2 f (planeToComplex X)).compContinuousLinearMap
        (fun _ => (L : Plane →L[ℝ] ℂ)) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ, Function.comp_def, L,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using h
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f Complex.orthonormalBasisOneI]
  simp only [h', ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> simp [b, L]

theorem harmonicAt_comp_planeToComplex {f : ℂ → ℝ} {X : Plane}
    (h : HarmonicAt f (planeToComplex X)) : HarmonicAt (fun Y => f (planeToComplex Y)) X := by
  refine ⟨h.1.comp X planeToComplex.contDiff.contDiffAt, ?_⟩
  filter_upwards [planeToComplex.continuous.continuousAt.tendsto.eventually h.2] with Y hY
  rw [laplacian_comp_planeToComplex]
  exact hY

end

end SineBetaDLR

end
