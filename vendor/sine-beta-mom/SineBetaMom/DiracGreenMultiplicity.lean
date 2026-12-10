module

public import SineBetaMom.DiracGreenEigenfunction
import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- One left boundary scalar determines a real Green eigenfunction. Thus
all nonzero eigenvalues of a finite canonical system are simple. -/
theorem diracResolventOperator_eigenspace_finrank_le_one_of_solution
    (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hPos : ∀ t ∈ Ico (0:ℝ) 1, 0 < P.y t)
    (hRight : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2 diracHilbertVolume)
    (hLeft : MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume)
    {z : ℝ} (hz : z ≠ 0) (H : ℝ → Fin 2 → ℝ)
    (hAC : AbsolutelyContinuousOnInterval H 0 1)
    (hD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t)
    (hZero : H 0 = diracLeftBoundary)
    (hMem : MemLp (diracFrameCoordinates P H) 2 diracHilbertVolume)
    (hNe : hMem.toLp (diracFrameCoordinates P H) ≠ 0)
    {C : ℝ} (hBound : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 →
      ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P z t u‖ ≤ C*‖u‖) :
    Module.finrank ℝ (Module.End.eigenspace (diracResolventOperator P hx hy hK).toLinearMap z⁻¹) ≤ 1 := by
  let T := (diracResolventOperator P hx hy hK).toLinearMap
  by_cases hEigen : Module.End.HasEigenvalue T z⁻¹
  · have hOne := dirac_boundary_zero_of_hasEigenvalue P hx hy hK hPos hRight hLeft hz hEigen
      H hAC hD hZero hBound
    let v := hMem.toLp (diracFrameCoordinates P H)
    have hv : v ∈ Module.End.eigenspace T z⁻¹ :=
      (diracResolventOperator_hasEigenvector_of_boundarySolution P hx hy hK hPos hRight hLeft
        hz H hAC hD hZero hOne hMem hNe).1
    apply finrank_le_one (⟨v,hv⟩ : Module.End.eigenspace T z⁻¹)
    intro w
    let f : DiracHilbertSpace := w
    have hf : diracResolventOperator P hx hy hK f = z⁻¹ • f :=
      Module.End.mem_eigenspace_iff.mp w.property
    obtain ⟨hFAC,hFD,_,hRep⟩ := diracGreenPrimitive_of_eigenvector P hx hy hK hPos hRight hLeft hz f hf
    have hSame := diracGreenPrimitive_eqOn_scaled_solution P f H hFAC hFD hAC hD hZero hBound
    let a := ∫ s in 0..1, diracGreenPairing P true f s
    refine ⟨z*a, Subtype.ext ?_⟩
    change (z*a) • v = f
    apply Lp.ext
    have hTime : ∀ᵐ p : ℝ × Fin 2 ∂diracHilbertVolume, p.1 ∈ Ico (0:ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae ae_diracTimeVolume_mem
    filter_upwards [Lp.coeFn_smul (z*a) v,hMem.coeFn_toLp,hRep,hTime] with p hp hvp hfp hpt
    rw [hp, Pi.smul_apply, smul_eq_mul, hfp]
    change z*a*(hMem.toLp (diracFrameCoordinates P H)) p = z * diracFrameCoordinates P (diracGreenPrimitive P f) p
    rw [hvp]
    have h := hSame ⟨hpt.1,hpt.2.le⟩
    change diracGreenPrimitive P f p.1 = a • H p.1 at h
    simp only [diracFrameCoordinates, h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · have he : Module.End.eigenspace T z⁻¹ = ⊥ := by simpa [Module.End.hasEigenvalue_iff] using hEigen
    change Module.finrank ℝ (Module.End.eigenspace T z⁻¹) ≤ 1
    rw [he, finrank_bot]
    exact Nat.zero_le _

end SineBetaMom

end
