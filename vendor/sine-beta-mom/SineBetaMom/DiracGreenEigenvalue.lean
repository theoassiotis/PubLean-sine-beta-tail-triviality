module

public import SineBetaMom.DiracGreenDifferential
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- Coordinates of a canonical solution in the unweighted L² space. -/
noncomputable def diracFrameCoordinates (P : DiracPath) (H : ℝ → Fin 2 → ℝ)
    (p : ℝ × Fin 2) : ℝ := (diracFrame P p.1 *ᵥ H p.1) p.2

theorem ae_diracTime_forall_coordinates {g : ℝ × Fin 2 → Prop}
    (h : ∀ᵐ p ∂diracHilbertVolume, g p) : ∀ᵐ t ∂diracTimeVolume, ∀ i : Fin 2, g (t,i) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ ht => Measure.ae_count_iff.mp ht

theorem ae_volume_of_ae_diracTime {g : ℝ → Prop} (h : ∀ᵐ t ∂diracTimeVolume, g t) :
    ∀ᵐ t ∂volume, t ∈ Ico (0:ℝ) 1 → g t :=
  (ae_restrict_iff' measurableSet_Ico).mp h

private theorem diracJ_mulVec_neg_mulVec (v : Fin 2 → ℝ) :
    diracJ *ᵥ (-(diracJ *ᵥ v)) = v := by
  ext i
  fin_cases i <;> simp [diracJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A nonzero absolutely continuous solution with the two canonical
boundary conditions is an eigenfunction of the Green operator, with the
reciprocal spectral parameter. This version includes the finite canonical
systems, for which both transformed boundary vectors are in L². -/
theorem diracResolventOperator_hasEigenvector_of_boundarySolution
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0:ℝ) 1, 0 < P.y t)
    (hRight : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    {z : ℝ} (hz : z ≠ 0) (H : ℝ → Fin 2 → ℝ)
    (hAC : AbsolutelyContinuousOnInterval H 0 1)
    (hD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 →
      HasDerivAt H (z • -(diracJ *ᵥ (diracHamiltonian P t *ᵥ H t))) t)
    (hZero : H 0 = diracLeftBoundary)
    (hOne : H 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0)
    (hMem : MemLp (diracFrameCoordinates P H) 2 diracHilbertVolume)
    (hNe : hMem.toLp (diracFrameCoordinates P H) ≠ 0) :
    Module.End.HasEigenvector (diracResolventOperator P hx hy hK).toLinearMap z⁻¹
      (hMem.toLp (diracFrameCoordinates P H)) := by
  let f := hMem.toLp (diracFrameCoordinates P H)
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
  have hF := absolutelyContinuousOnInterval_diracGreenPrimitive P f hT hR hL
  have hDF := ae_hasDerivAt_diracGreenPrimitive P f hT hR hL
  have hRep := ae_volume_of_ae_diracTime (ae_diracTime_forall_coordinates hMem.coeFn_toLp)
  have hInterior : ∀ᵐ t ∂volume, t ∈ uIcc (0:ℝ) 1 → t ∈ Ioo (0:ℝ) 1 :=
    (show Ioo (0:ℝ) 1 =ᵐ[volume] uIcc (0:ℝ) 1 by
      rw [uIcc_of_le zero_le_one]; exact Ioo_ae_eq_Icc).mono fun _ h => h.mpr
  have hDiff : ∀ᵐ t ∂volume, t ∈ uIcc (0:ℝ) 1 → HasDerivAt (H-z • F) 0 t := by
    filter_upwards [hD, hDF, hRep, hInterior] with t htH htF htRep htI ht
    have ht' := htI ht
    have hPoint : (fun i => f (t,i)) = diracFrame P t *ᵥ H t := by
      funext i
      exact htRep (Ioo_subset_Ico_self ht') i
    have hDFF := htF ht'
    rw [hPoint, Matrix.mulVec_mulVec (H t) (diracFrame P t)ᵀ (diracFrame P t)] at hDFF
    change HasDerivAt (diracGreenPrimitive P f)
      (-(diracJ *ᵥ (diracHamiltonian P t *ᵥ H t))) t at hDFF
    convert (htH ht').sub (hDFF.const_smul z) using 1
    simp
  obtain ⟨C, hC⟩ := (hAC.sub (hF.const_smul z)).const_of_ae_hasDerivAt_zero hDiff
  have hC0 := hC 0 (by simp)
  have hC1 := hC 1 (by simp)
  have hF0 : F 0 = (∫ s in 0..1, diracGreenPairing P true f s) • diracLeftBoundary :=
    diracGreenPrimitive_zero P f
  have hCeq : C = (1-z*(∫ s in 0..1, diracGreenPairing P true f s)) • diracLeftBoundary := by
    change H 0-z • F 0 = C at hC0
    rw [hZero, hF0, smul_smul, sub_smul, one_smul] at *
    exact hC0.symm
  have hF1 : F 1 ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 := by
    rw [show F 1 = diracGreenPrimitive P f 1 by rfl, diracGreenPrimitive_rightPairing P f hT]
    simp
  have hCpair : C ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 := by
    change H 1-z • F 1 = C at hC1
    rw [← hC1, sub_dotProduct, smul_dotProduct, hOne, hF1]
    simp
  rw [hCeq, smul_dotProduct, diracBoundary_pairing_eq_one, smul_eq_mul, mul_one] at hCpair
  have hCzero : C = 0 := by rw [hCeq, hCpair, zero_smul]
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hNe⟩
  change diracResolventOperator P hx hy hK f = z⁻¹ • f
  apply Lp.ext
  filter_upwards [hA, hMem.coeFn_toLp, Lp.coeFn_smul z⁻¹ f,
    (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae ae_diracTimeVolume_mem]
    with p hp hpf hpS ht
  have hh := hC p.1 (by simpa [uIcc_of_le zero_le_one] using (show p.1 ∈ Icc (0:ℝ) 1 from
    ⟨ht.1,ht.2.le⟩))
  change H p.1-z • F p.1 = C at hh
  have he := sub_eq_zero.mp (hh.trans hCzero)
  rw [hp, hpS, Pi.smul_apply, hpf]
  unfold diracFrameCoordinates
  rw [he, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hz, one_mul]

end SineBetaMom

end
