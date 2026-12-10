module

public import SineBetaMom.DiracGreenEigenvalue
public import SineBetaMom.CanonicalLinearUniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The canonical differential equation in real coordinates, with the
spectral parameter outside the Hamiltonian. -/
noncomputable def diracCanonicalRHS (P : DiracPath) (z t : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  z • -(diracJ *ᵥ (diracHamiltonian P t *ᵥ u))

private theorem diracCanonicalRHS_sub (P : DiracPath) (z t : ℝ) (u v : Fin 2 → ℝ) :
    diracCanonicalRHS P z t (u-v) = diracCanonicalRHS P z t u - diracCanonicalRHS P z t v := by
  simp only [diracCanonicalRHS, Matrix.mulVec_sub, neg_sub, smul_sub]
  simp only [smul_neg, sub_eq_add_neg, neg_neg]
  exact add_comm _ _

theorem diracCanonicalRHS_smul (P : DiracPath) (z t r : ℝ) (u : Fin 2 → ℝ) :
    diracCanonicalRHS P z t (r • u) = r • diracCanonicalRHS P z t u := by
  simp only [diracCanonicalRHS, Matrix.mulVec_smul, smul_neg, smul_smul, mul_comm z r]

/-- Uniqueness for the canonical differential equation with bounded
coefficient on the whole comparison interval. The coefficients may jump. -/
theorem eqOn_of_same_diracCanonicalRHS (P : DiracPath) {z A B C : ℝ}
    (hAB : A ≤ B)
    (hBound : ∀ᵐ t ∂volume, t ∈ Icc A B → ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P z t u‖ ≤ C*‖u‖)
    {H F : ℝ → Fin 2 → ℝ} (hH : AbsolutelyContinuousOnInterval H A B)
    (hF : AbsolutelyContinuousOnInterval F A B) (h0 : H A = F A)
    (hHD : ∀ᵐ t ∂volume, t ∈ Ioo A B → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hFD : ∀ᵐ t ∂volume, t ∈ Ioo A B → HasDerivAt F (diracCanonicalRHS P z t (F t)) t) :
    EqOn H F (Icc A B) := by
  have hInterior : ∀ᵐ t ∂volume, t ∈ Icc A B → t ∈ Ioo A B :=
    (Ioo_ae_eq_Icc (μ := volume) (a := A) (b := B)).mono fun _ h => h.mpr
  have hDerivative : ∀ᵐ t ∂volume, t ∈ Icc A B →
      HasDerivAt (H-F) (diracCanonicalRHS P z t ((H-F) t)) t ∧
        ‖diracCanonicalRHS P z t ((H-F) t)‖ ≤ C*‖(H-F) t‖ := by
    filter_upwards [hInterior, hBound, hHD, hFD] with t htI hb hdH hdF ht
    refine ⟨?_,hb ht _⟩
    simp only [Pi.sub_apply, diracCanonicalRHS_sub]
    exact (hdH (htI ht)).sub (hdF (htI ht))
  have hEq := eq_zero_of_ac_ae_norm_deriv_le hAB (hH.sub hF)
    (show (H-F) A = 0 by simp [h0]) hDerivative
  intro t ht
  exact sub_eq_zero.mp (hEq t ht)

/-- Every nonzero-eigenvalue vector of the Green operator has a canonical
absolutely continuous primitive, and its weighted representative and
boundary conditions are determined by the exact integral formula. -/
theorem diracGreenPrimitive_of_eigenvector
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0:ℝ) 1, 0 < P.y t)
    (hRight : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    {z : ℝ} (hz : z ≠ 0) (f : DiracHilbertSpace)
    (hEq : diracResolventOperator P hx hy hK f = z⁻¹ • f) :
    let F := diracGreenPrimitive P f
    AbsolutelyContinuousOnInterval F 0 1 ∧
      (∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt F (diracCanonicalRHS P z t (F t)) t) ∧
      (F 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0) ∧
      (∀ᵐ p ∂diracHilbertVolume, f p = z*diracFrameCoordinates P F p) := by
  let F := diracGreenPrimitive P f
  have hRFlat : Integrable (diracGreenPairingFlat P true f) diracHilbertVolume :=
    integrable_realL2_product hRight (Lp.memLp f)
  have hLFlat : Integrable (diracGreenPairingFlat P false f) diracHilbertVolume :=
    integrable_realL2_product hLeft (Lp.memLp f)
  have hA := diracResolventOperator_ae_greenPrimitive P hx hy hK hPos f hRFlat
    (fun _ _ => hLFlat.integrableOn)
  have hR := intervalIntegrable_diracTime (by
    have h := integrable_diracGreenPairing_of_flat P true f univ hRFlat.integrableOn
    simpa only [integrableOn_univ] using h)
  have hL := intervalIntegrable_diracTime (by
    have h := integrable_diracGreenPairing_of_flat P false f univ hLFlat.integrableOn
    simpa only [integrableOn_univ] using h)
  have hT : (1:ℝ) ∈ Icc 0 1 := by norm_num
  have hRep : ∀ᵐ p ∂diracHilbertVolume, f p = z*diracFrameCoordinates P F p := by
    rw [hEq] at hA
    filter_upwards [hA,Lp.coeFn_smul z⁻¹ f] with p hp hs
    rw [hs, Pi.smul_apply, smul_eq_mul] at hp
    change z⁻¹ * f p = diracFrameCoordinates P F p at hp
    rw [← hp, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  refine ⟨absolutelyContinuousOnInterval_diracGreenPrimitive P f hT hR hL, ?_, ?_, hRep⟩
  · have hRepAll := ae_volume_of_ae_diracTime (ae_diracTime_forall_coordinates hRep)
    filter_upwards [ae_hasDerivAt_diracGreenPrimitive P f hT hR hL,hRepAll] with t hd hr ht
    have hp : (fun i => f (t,i)) = z • (diracFrame P t *ᵥ F t) := by
      funext i
      exact hr (Ioo_subset_Ico_self ht) i
    have h := hd ht
    rw [hp, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_neg,
      Matrix.mulVec_mulVec (F t) (diracFrame P t)ᵀ (diracFrame P t)] at h
    exact h
  · rw [diracGreenPrimitive_rightPairing P f hT, intervalIntegral.integral_same]

theorem diracGreenPrimitive_eqOn_scaled_solution (P : DiracPath)
    (f : DiracHilbertSpace) (H : ℝ → Fin 2 → ℝ) {z C : ℝ}
    (hFAC : AbsolutelyContinuousOnInterval (diracGreenPrimitive P f) 0 1)
    (hFD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (diracGreenPrimitive P f)
      (diracCanonicalRHS P z t (diracGreenPrimitive P f t)) t)
    (hAC : AbsolutelyContinuousOnInterval H 0 1)
    (hD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hZero : H 0 = diracLeftBoundary)
    (hBound : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 →
      ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P z t u‖ ≤ C*‖u‖) :
    EqOn (diracGreenPrimitive P f)
      ((∫ s in 0..1, diracGreenPairing P true f s) • H) (Icc 0 1) := by
  let a := ∫ s in 0..1, diracGreenPairing P true f s
  have h0 : diracGreenPrimitive P f 0 = (a • H) 0 := by
    rw [Pi.smul_apply, hZero]
    exact diracGreenPrimitive_zero P f
  have hAD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt (a • H)
      (diracCanonicalRHS P z t ((a • H) t)) t := by
    filter_upwards [hD] with t hd ht
    rw [Pi.smul_apply, diracCanonicalRHS_smul]
    exact (hd ht).const_smul a
  exact eqOn_of_same_diracCanonicalRHS P (show (0:ℝ) ≤ 1 by norm_num) hBound hFAC
    (hAC.const_smul a) h0 hFD hAD

/-- Any nonzero Green eigenvalue forces the endpoint pairing of the
normalized canonical solution to vanish. -/
theorem dirac_boundary_zero_of_hasEigenvalue
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0:ℝ) 1, 0 < P.y t)
    (hRight : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    {z : ℝ} (hz : z ≠ 0)
    (hEigen : Module.End.HasEigenvalue (diracResolventOperator P hx hy hK).toLinearMap z⁻¹)
    (H : ℝ → Fin 2 → ℝ) (hAC : AbsolutelyContinuousOnInterval H 0 1)
    (hD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hZero : H 0 = diracLeftBoundary)
    {C : ℝ} (hBound : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 →
      ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P z t u‖ ≤ C*‖u‖) :
    H 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 := by
  obtain ⟨f,hf⟩ := hEigen.exists_hasEigenvector
  let F := diracGreenPrimitive P f
  let a := ∫ s in 0..1, diracGreenPairing P true f s
  obtain ⟨hFAC,hFD,hF1,hRep⟩ := diracGreenPrimitive_of_eigenvector P hx hy hK hPos hRight hLeft hz f
    hf.apply_eq_smul
  have hSame := diracGreenPrimitive_eqOn_scaled_solution P f H hFAC hFD hAC hD hZero hBound
  have ha : a ≠ 0 := by
    intro ha₀
    apply hf.2
    apply Lp.ext
    have hTime : ∀ᵐ p : ℝ × Fin 2 ∂diracHilbertVolume, p.1 ∈ Ico (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae
        ae_diracTimeVolume_mem
    filter_upwards [hRep, Lp.coeFn_zero ℝ 2 diracHilbertVolume, hTime] with p hp hzero hpt
    rw [hp, hzero]
    have h := hSame ⟨hpt.1,hpt.2.le⟩
    change F p.1 = (a • H) p.1 at h
    change z*diracFrameCoordinates P F p = 0
    simp [diracFrameCoordinates, h, ha₀]
  have h1 := hSame (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  change F 1 = a • H 1 at h1
  change F 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 at hF1
  rw [h1, smul_dotProduct, smul_eq_mul] at hF1
  exact (mul_eq_zero.mp hF1).resolve_left ha

end SineBetaMom

end
