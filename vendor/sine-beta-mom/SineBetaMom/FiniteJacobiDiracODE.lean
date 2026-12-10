module

public import SineBetaMom.FiniteJacobiDirac
public import SineBetaMom.FiniteJacobiDiracCell
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Matrix

namespace SineBetaMom

/-- The boundary vector from (23), normalized by `u₀ᵀ J u₁ = 1`. -/
def finiteJacobiRightBoundary (x : ℝ) : Fin 2 → ℂ := ![-(x : ℂ), -1]

@[simp] theorem finiteJacobi_rightBoundary_pairing_one (x : ℝ) :
    (![1, 0] : Fin 2 → ℂ) ⬝ᵥ (finiteJacobiJ *ᵥ finiteJacobiRightBoundary x) = 1 := by
  simp [finiteJacobiJ, finiteJacobiRightBoundary, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem finiteJacobiSecular_eq_rightBoundary_pairing (γ : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    finiteJacobiSecular γ N z =
      finiteJacobiDiracNode γ (z / (2*(N:ℂ))) N ⬝ᵥ
        (finiteJacobiJ *ᵥ finiteJacobiRightBoundary (finiteJacobiWalk γ N).1) := by
  simp [finiteJacobiSecular, finiteJacobiJ, finiteJacobiRightBoundary, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, sub_eq_add_neg, mul_comm]

theorem hasDerivAt_finiteJacobiCellSolution_real (x y : ℝ) (hy : y ≠ 0)
    (z : ℂ) (a : ℝ) (p : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => finiteJacobiCellSolution x y z a p s)
      ((-z) • (finiteJacobiJ *ᵥ (finiteJacobiHamiltonian x y *ᵥ
        finiteJacobiCellSolution x y z a p t))) t := by
  have A : HasFDerivAt ((↑) : ℝ → ℂ) Complex.ofRealCLM t :=
    Complex.ofRealCLM.hasFDerivAt
  have B := (hasDerivAt_finiteJacobiCellSolution x y hy z (a : ℂ) p (t : ℂ)).hasFDerivAt.restrictScalars ℝ
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofReal_one, one_smul] using (B.comp t A).hasDerivAt

theorem finiteJacobiCellSolution_real_dirac (x y : ℝ) (hy : y ≠ 0)
    (z : ℂ) (a : ℝ) (p : Fin 2 → ℂ) (t : ℝ) :
    finiteJacobiJ *ᵥ deriv (fun s : ℝ => finiteJacobiCellSolution x y z a p s) t =
      z • (finiteJacobiHamiltonian x y *ᵥ finiteJacobiCellSolution x y z a p t) := by
  rw [(hasDerivAt_finiteJacobiCellSolution_real x y hy z a p t).deriv,
    ← (hasDerivAt_finiteJacobiCellSolution x y hy z (a : ℂ) p (t : ℂ)).deriv]
  exact finiteJacobiCellSolution_dirac x y hy z (a : ℂ) p (t : ℂ)

private theorem finiteJacobiRotation_zero : finiteJacobiRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finiteJacobiRotation]

theorem finiteJacobiCellSolution_left (x y : ℝ) (hy : y ≠ 0)
    (z a : ℂ) (p : Fin 2 → ℂ) :
    finiteJacobiCellSolution x y z a p a = p := by
  rw [finiteJacobiCellSolution, sub_self, mul_zero, finiteJacobiCanonicalStep,
    finiteJacobiRotation_zero, one_mul, finiteJacobiX_inv_mul x y hy, Matrix.one_mulVec]

/-- The restriction of the continuous transfer to the kth cell, including
both endpoints of the cell. -/
noncomputable def finiteJacobiCellPath (γ : ℕ → ℂ) (N k : ℕ) (z : ℂ)
    (t : ℝ) : Fin 2 → ℂ :=
  let p := finiteJacobiWalk γ k
  finiteJacobiCellSolution p.1 p.2 z ((k : ℝ)/(N : ℝ) : ℝ)
    (finiteJacobiDiracNode γ (z/(2*(N:ℂ))) k) t

theorem finiteJacobiCellPath_left (γ : ℕ → ℂ) (N k : ℕ)
    (hy : (finiteJacobiWalk γ k).2 ≠ 0) (z : ℂ) :
    finiteJacobiCellPath γ N k z ((k : ℝ)/(N : ℝ)) =
      finiteJacobiDiracNode γ (z/(2*(N:ℂ))) k := by
  apply finiteJacobiCellSolution_left _ _ hy

theorem finiteJacobiCellPath_right (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) :
    finiteJacobiCellPath γ N k z (((k+1 : ℕ):ℝ)/(N : ℝ)) =
      finiteJacobiDiracNode γ (z/(2*(N:ℂ))) (k+1) := by
  have hCast : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h : (z/2) * ((((k+1 : ℕ):ℝ)/(N : ℝ) : ℝ) - ((k:ℝ)/(N:ℝ) : ℝ)) =
      z/(2*(N:ℂ)) := by
    push_cast
    field_simp
    ring
  simp only [finiteJacobiCellPath, finiteJacobiCellSolution, h, finiteJacobiDiracNode]

/-- The analytic cell propagator gives the Dirac equation on every real
time inside the cell. The terminal boundary uses its value at the right
endpoint, so the terminal zero height is absent from the denominator. -/
theorem finiteJacobiCellPath_dirac (γ : ℕ → ℂ) (N k : ℕ)
    (hy : (finiteJacobiWalk γ k).2 ≠ 0) (z : ℂ) (t : ℝ) :
    finiteJacobiJ *ᵥ deriv (finiteJacobiCellPath γ N k z) t =
      z • (finiteJacobiHamiltonian (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 *ᵥ
        finiteJacobiCellPath γ N k z t) := by
  apply finiteJacobiCellSolution_real_dirac _ _ hy

end SineBetaMom

end
