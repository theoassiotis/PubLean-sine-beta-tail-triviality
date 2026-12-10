module

public import SineBetaMom.DiracGreenSingular
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

theorem continuousOn_diracFrame (P : DiracPath) {S : Set ℝ}
    (hx : ContinuousOn P.x S) (hy : ContinuousOn P.y S) (hPos : ∀ t ∈ S, 0 < P.y t) :
    ContinuousOn (diracFrame P) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hX : Continuous (fun t : S => P.x t) := continuousOn_iff_continuous_domRestrict.mp hx
  have hY : Continuous (fun t : S => P.y t) := continuousOn_iff_continuous_domRestrict.mp hy
  have hInv : Continuous (fun t : S => (√(2*P.y t))⁻¹) := by
    apply (Real.continuous_sqrt.comp (hY.const_mul 2)).inv₀
    intro t
    exact (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hPos t t.2))).ne'
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · change Continuous (fun t : S => (√(2*P.y t))⁻¹ * 1)
    exact hInv.mul continuous_const
  · change Continuous (fun t : S => (√(2*P.y t))⁻¹ * (-P.x t))
    exact hInv.mul hX.neg
  · change Continuous (fun t : S => (√(2*P.y t))⁻¹ * 0)
    exact hInv.mul continuous_const
  · change Continuous (fun t : S => (√(2*P.y t))⁻¹ * P.y t)
    exact hInv.mul hY

/-- On a compact prefix with continuous coordinates and positive height,
the canonical coefficient is uniformly bounded in operator norm. -/
theorem exists_diracCanonicalRHS_bound_of_continuousOn (P : DiracPath) {S : Set ℝ}
    (hS : IsCompact S) (hx : ContinuousOn P.x S) (hy : ContinuousOn P.y S)
    (hPos : ∀ t ∈ S, 0 < P.y t) (z : ℝ) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P z t u‖ ≤ C*‖u‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  let A (t : ℝ) := M ((-z) • (diracJ * diracHamiltonian P t))
  have hFrame := continuousOn_diracFrame P hx hy hPos
  have hH : ContinuousOn (diracHamiltonian P) S := by
    rw [continuousOn_iff_continuous_domRestrict] at hFrame ⊢
    exact hFrame.matrix_transpose.matrix_mul hFrame
  have hA : ContinuousOn A S := by
    apply M.continuous_of_finiteDimensional.comp_continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at hH ⊢
    have hJ : Continuous (fun _ : S => diracJ) := continuous_const
    exact (hJ.matrix_mul hH).const_smul (-z)
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hA
  refine ⟨C,fun t ht u => ?_⟩
  have he : A t u = diracCanonicalRHS P z t u := by
    change ((-z) • (diracJ * diracHamiltonian P t)) *ᵥ u = _
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec u diracJ (diracHamiltonian P t),
      diracCanonicalRHS, neg_smul, smul_neg]
  rw [← he]
  exact ((A t).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))

/-- The singular resolvent of a bounded continuous canonical path has simple
nonzero eigenvalues. The left Green vector only needs local energy. -/
theorem diracResolventOperator_finrank_le_one_of_continuous_pathBounds {P : DiracPath}
    {N : ℕ} {c₁ c₂ c₃ κ : ℝ} (hP : DiracPathBounds P N c₁ c₂ c₃ κ)
    (hκ : 0 < κ) (hc₁ : -1 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃)
    (h23 : c₂-1 < c₃)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hX : ContinuousOn P.x (Ico (0:ℝ) 1)) (hY : ContinuousOn P.y (Ico (0:ℝ) 1))
    (hK : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    {a : ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (diracResolventOperator P hx hy hK).toLinearMap a) ≤ 1 := by
  have hPos (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) := hP.height_pos hκ ht
  have hBound : ∀ T ∈ Ico (0:ℝ) 1, ∃ C : ℝ, ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      ∀ u : Fin 2 → ℝ, ‖diracCanonicalRHS P a⁻¹ t u‖ ≤ C*‖u‖ := by
    intro T hT
    have hSub : Icc (0:ℝ) T ⊆ Ico 0 1 := fun _ ht => ⟨ht.1,ht.2.trans_lt hT.2⟩
    obtain ⟨C,hC⟩ := exists_diracCanonicalRHS_bound_of_continuousOn P isCompact_Icc
      (hX.mono hSub) (hY.mono hSub) (fun t ht => hPos t (hSub ht)) a⁻¹
    exact ⟨C,Filter.Eventually.of_forall hC⟩
  have h := diracResolventOperator_eigenspace_finrank_le_one_of_localBound P hx hy hK hPos
    (memLp_diracGreenVector_right hP hκ hc₁ hc₃ h23 hx hy)
    (fun T hT => memLp_diracGreenVector_left_on hP hκ hc₂ hx hy hT) (inv_ne_zero ha) hBound
  rwa [inv_inv] at h

end SineBetaMom

end
