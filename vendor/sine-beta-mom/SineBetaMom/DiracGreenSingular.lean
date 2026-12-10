module

public import SineBetaMom.DiracGreenEigenfunction
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

/-- For a singular right endpoint only the right boundary vector needs
finite energy on all of `[0,1)`. The left vector is used on compact prefixes. -/
theorem diracGreenPrimitive_of_eigenvector_locally
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0:ℝ) 1, 0 < P.y t)
    (hRight : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume)
    (hLeft : ∀ T ∈ Ico (0:ℝ) 1,
      MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2
        (diracHilbertVolume.restrict (Iic T ×ˢ univ)))
    {z : ℝ} (hz : z ≠ 0) (f : DiracHilbertSpace)
    (hEq : diracResolventOperator P hx hy hK f = z⁻¹ • f) :
    let F := diracGreenPrimitive P f
    (∀ T ∈ Ico (0:ℝ) 1, AbsolutelyContinuousOnInterval F 0 T ∧
      ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) T → HasDerivAt F (diracCanonicalRHS P z t (F t)) t) ∧
      (∀ᵐ p ∂diracHilbertVolume, f p = z*diracFrameCoordinates P F p) := by
  let F := diracGreenPrimitive P f
  have hRFlat : Integrable (diracGreenPairingFlat P true f) diracHilbertVolume :=
    integrable_realL2_product hRight (Lp.memLp f)
  have hLFlat : ∀ T ∈ Ico (0:ℝ) 1, IntegrableOn (diracGreenPairingFlat P false f)
      (Iic T ×ˢ univ) diracHilbertVolume := fun T hT =>
    integrable_realL2_product (hLeft T hT) ((Lp.memLp f).mono_measure Measure.restrict_le_self)
  have hA := diracResolventOperator_ae_greenPrimitive P hx hy hK hPos f hRFlat hLFlat
  have hR := intervalIntegrable_diracTime (by
    have h := integrable_diracGreenPairing_of_flat P true f univ hRFlat.integrableOn
    simpa only [integrableOn_univ] using h)
  have hRep : ∀ᵐ p ∂diracHilbertVolume, f p = z*diracFrameCoordinates P F p := by
    rw [hEq] at hA
    filter_upwards [hA,Lp.coeFn_smul z⁻¹ f] with p hp hs
    rw [hs, Pi.smul_apply, smul_eq_mul] at hp
    change z⁻¹ * f p = diracFrameCoordinates P F p at hp
    rw [← hp, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  refine ⟨fun T hT => ?_, hRep⟩
  have hT' : T ∈ Icc (0:ℝ) 1 := ⟨hT.1,hT.2.le⟩
  have hL := intervalIntegrable_diracTime_left hT'
    (integrable_diracGreenPairing_of_flat P false f (Iic T) (hLFlat T hT))
  refine ⟨absolutelyContinuousOnInterval_diracGreenPrimitive P f hT' hR hL, ?_⟩
  have hRepAll := ae_volume_of_ae_diracTime (ae_diracTime_forall_coordinates hRep)
  filter_upwards [ae_hasDerivAt_diracGreenPrimitive P f hT' hR hL,hRepAll] with t hd hr ht
  have hp : (fun i => f (t,i)) = z • (diracFrame P t *ᵥ F t) := by
    funext i
    exact hr ⟨ht.1.le,ht.2.trans hT.2⟩ i
  have h := hd ht
  rw [hp, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_neg,
    Matrix.mulVec_mulVec (F t) (diracFrame P t)ᵀ (diracFrame P t)] at h
  exact h

/-- A locally bounded canonical coefficient gives simplicity even at a
singular right endpoint. Only compact prefix uniqueness is used. -/
theorem diracResolventOperator_eigenspace_finrank_le_one_of_localBound
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0:ℝ) 1, 0 < P.y t)
    (hRight : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume)
    (hLeft : ∀ T ∈ Ico (0:ℝ) 1,
      MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2
        (diracHilbertVolume.restrict (Iic T ×ˢ univ)))
    {z : ℝ} (hz : z ≠ 0)
    (hBound : ∀ T ∈ Ico (0:ℝ) 1, ∃ C : ℝ, ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P z t u‖ ≤ C*‖u‖) :
    Module.finrank ℝ (Module.End.eigenspace (diracResolventOperator P hx hy hK).toLinearMap z⁻¹) ≤ 1 := by
  let K := diracResolventOperator P hx hy hK
  let E := Module.End.eigenspace K.toLinearMap z⁻¹
  by_cases hE : Module.End.HasEigenvalue K.toLinearMap z⁻¹
  · obtain ⟨v,hv⟩ := hE.exists_hasEigenvector
    let F := diracGreenPrimitive P v
    let A := ∫ s in 0..1, diracGreenPairing P true v s
    obtain ⟨hF,hV⟩ := diracGreenPrimitive_of_eigenvector_locally P hx hy hK hPos hRight hLeft hz v
      hv.apply_eq_smul
    have hTae : ∀ᵐ p : ℝ × Fin 2 ∂diracHilbertVolume, p.1 ∈ Ico (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae ae_diracTimeVolume_mem
    have hA : A ≠ 0 := by
      intro hAZ
      apply hv.2
      apply Lp.ext
      filter_upwards [hV,Lp.coeFn_zero ℝ 2 diracHilbertVolume,hTae] with p hp hzero hpt
      obtain ⟨C,hC⟩ := hBound p.1 hpt
      obtain ⟨hAC,hD⟩ := hF p.1 hpt
      have hF0 : F 0 = 0 := by rw [show F 0 = A • diracLeftBoundary from diracGreenPrimitive_zero P v, hAZ, zero_smul]
      have hDeriv : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) p.1 →
          HasDerivAt F (diracCanonicalRHS P z t (F t)) t ∧
            ‖diracCanonicalRHS P z t (F t)‖ ≤ C*‖F t‖ := by
        filter_upwards [hC,hD,(Ioo_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := p.1))] with t hc hd he ht
        exact ⟨hd (he.mpr ht),hc ht _⟩
      have hFz := eq_zero_of_ac_ae_norm_deriv_le hpt.1 hAC hF0 hDeriv p.1 ⟨hpt.1,le_rfl⟩
      rw [hp, hzero]
      change z*diracFrameCoordinates P F p = 0
      change F p.1 = 0 at hFz
      rw [diracFrameCoordinates,hFz,Matrix.mulVec_zero,Pi.zero_apply,mul_zero]
    change Module.finrank ℝ E ≤ 1
    apply finrank_le_one (⟨v,hv.1⟩ : E)
    intro w
    let w₀ : DiracHilbertSpace := w
    let H := diracGreenPrimitive P w₀
    let B := ∫ s in 0..1, diracGreenPairing P true w₀ s
    let r := B/A
    have hw : K w₀ = z⁻¹ • w₀ := Module.End.mem_eigenspace_iff.mp w.property
    obtain ⟨hH,hW⟩ := diracGreenPrimitive_of_eigenvector_locally P hx hy hK hPos hRight hLeft hz w₀ hw
    have h0 : H 0 = (r • F) 0 := by
      rw [Pi.smul_apply, show H 0 = B • diracLeftBoundary from diracGreenPrimitive_zero P w₀,
        show F 0 = A • diracLeftBoundary from diracGreenPrimitive_zero P v, smul_smul]
      rw [show r*A = B from div_mul_cancel₀ _ hA]
    refine ⟨r,Subtype.ext ?_⟩
    change r • v = w₀
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r v,hV,hW,hTae] with p hp hvp hwp hpt
    obtain ⟨C,hC⟩ := hBound p.1 hpt
    obtain ⟨hFAC,hFD⟩ := hF p.1 hpt
    obtain ⟨hHAC,hHD⟩ := hH p.1 hpt
    have hRD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) p.1 → HasDerivAt (r • F)
        (diracCanonicalRHS P z t ((r • F) t)) t := by
      filter_upwards [hFD] with t htD ht
      rw [Pi.smul_apply,diracCanonicalRHS_smul]
      exact (htD ht).const_smul r
    have hP := eqOn_of_same_diracCanonicalRHS P hpt.1 hC hHAC (hFAC.const_smul r) h0 hHD hRD
      ⟨hpt.1,le_rfl⟩
    rw [hp, Pi.smul_apply, smul_eq_mul,hvp,hwp]
    change r*(z*diracFrameCoordinates P F p) = z*diracFrameCoordinates P H p
    change H p.1 = r • F p.1 at hP
    simp only [diracFrameCoordinates,hP,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    ring
  · have he : E = ⊥ := by simpa [Module.End.hasEigenvalue_iff,E] using hE
    change Module.finrank ℝ E ≤ 1
    rw [he,finrank_bot]
    exact Nat.zero_le _

end SineBetaMom

end
