module

public import SineBetaMom.FiniteJacobiDiracTracePath
public import SineBetaMom.DiracGreenMultiplicity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

private noncomputable def finiteJacobiConstantCell (γ : ℕ → ℂ) (N k : ℕ) : DiracPath where
  x _ := (finiteJacobiWalk γ k).1
  y _ := (finiteJacobiWalk γ k).2
  endpoint := (finiteJacobiWalk γ N).1

/-- Both boundary vectors have finite energy on every finite Jacobi row. -/
theorem memLp_finiteJacobiDiracPath_greenVector (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (side : Bool) :
    MemLp (fun p : ℝ × Fin 2 => diracGreenVector (finiteJacobiDiracPath γ N) side p.1 p.2)
      2 diracHilbertVolume := by
  let P := finiteJacobiDiracPath γ N
  let F (j : Fin N × Fin 2) := (diracGreenVector (finiteJacobiConstantCell γ N j.1.val) side 0 j.2)^2
  obtain ⟨M,hM⟩ := (Set.finite_range F).bddAbove
  have hMeas := measurable_diracGreenVector_flat P (measurable_finiteJacobiDiracPath_x γ N)
    (measurable_finiteJacobiDiracPath_y γ N) side
  apply (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
  refine (integrable_const M).mono' (hMeas.pow_const (2:ℕ)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let j : Fin N × Fin 2 := ⟨⟨finiteJacobiCellIndex N p.1, finiteJacobiCellIndex_lt hN p.1⟩,p.2⟩
  change F j ≤ M
  exact hM (Set.mem_range_self j)

/-- The canonical differential equation is uniformly bounded on a finite
row, since its coefficient is a single fixed matrix on each mesh cell. -/
theorem exists_finiteJacobiDiracPath_canonicalRHS_bound (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) (z : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, ∀ u : Fin 2 → ℝ,
      ‖diracCanonicalRHS (finiteJacobiDiracPath γ N) z t u‖ ≤ C*‖u‖ := by
  let Q (j : Fin N) := finiteJacobiConstantCell γ N j.val
  let A (j : Fin N) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (Matrix.mulVecLin ((-z) • (diracJ * diracHamiltonian (Q j) 0))).toContinuousLinearMap
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j => ‖A j‖)).bddAbove
  refine ⟨C,fun t u => ?_⟩
  let j : Fin N := ⟨finiteJacobiCellIndex N t, finiteJacobiCellIndex_lt hN t⟩
  have he : A j u = diracCanonicalRHS (finiteJacobiDiracPath γ N) z t u := by
    change ((-z) • (diracJ * diracHamiltonian (Q j) 0)) *ᵥ u = _
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec u diracJ (diracHamiltonian (Q j) 0)]
    change (-z) • (diracJ *ᵥ (diracHamiltonian (Q j) 0 *ᵥ u)) =
      z • -(diracJ *ᵥ (diracHamiltonian (Q j) 0 *ᵥ u))
    rw [neg_smul, smul_neg]
  rw [← he]
  exact ((A j).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self j)) (norm_nonneg _))

end SineBetaMom

end
