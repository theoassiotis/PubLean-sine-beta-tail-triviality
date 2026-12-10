module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Metric Module.End Set
open scoped InnerProductSpace

namespace SineBetaMom

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthonormal family in a separable real Hilbert space is countable. -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace E]
    {ι : Type*} {v : ι → E} (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i => ball (v i) (1 / 3)) ?_ (fun _ => isOpen_ball)
    (fun i => ⟨v i, mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply ball_disjoint_ball
  have hNorm : ‖v i - v j‖^2 = 2 := by
    rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (v i - v j)]

/-- A compact real symmetric operator on a Hilbert space admits a Hilbert
basis of eigenvectors, assembled from Hilbert bases of its closed eigenspaces. -/
theorem exists_hilbertBasis_eigenvectors [CompleteSpace E]
    {T : E →L[ℝ] E} (hC : IsCompactOperator T) (hT : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ E) (ev : ι → ℝ),
      ∀ i, T (b i) = ev i • b i := by
  classical
  let V (a : ℝ) := eigenspace T.toLinearMap a
  have hBases (a : ℝ) : ∃ (w : Set (V a)) (b : HilbertBasis w ℝ (V a)), True := by
    let : IsClosed (V a : Set E) := T.isClosed_eigenspace a
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (V a)
    exact ⟨w, b, trivial⟩
  choose w b _ using hBases
  let v (i : Σ a : ℝ, w a) : E := (b i.1 i.2 : V i.1)
  have hv : Orthonormal ℝ v := hT.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun a => (b a).orthonormal)
  have hOrth : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hC hT, ← Submodule.iInf_orthogonal]
    intro x hx
    refine (Submodule.mem_iInf _).mpr fun a => ?_
    rw [Submodule.mem_orthogonal]
    intro y hy
    let ya : V a := ⟨y, hy⟩
    let f : V a →L[ℝ] ℝ := (innerSL ℝ x).comp (V a).subtypeL
    have hf : HasSum (fun i => f ((b a).repr ya i • b a i)) (f ya) :=
      f.hasSum ((b a).hasSum_repr ya)
    have hf0 (i : w a) : f ((b a).repr ya i • b a i) = 0 := by
      have hInner : ⟪v ⟨a, i⟩, x⟫_ℝ = 0 := hx _ (Submodule.subset_span ⟨⟨a, i⟩, rfl⟩)
      have hFi : f (b a i) = 0 := (real_inner_comm (v ⟨a, i⟩) x).trans hInner
      rw [map_smul, hFi, smul_zero]
    simp only [hf0] at hf
    have hya := hf.unique hasSum_zero
    have hEq : f ya = ⟪x, y⟫_ℝ := rfl
    rw [hEq] at hya
    exact (real_inner_comm x y).trans hya
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot hv hOrth, fun i => i.1, ?_⟩
  intro i
  rw [show HilbertBasis.mkOfOrthogonalEqBot hv hOrth i = v i from
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hOrth) i]
  exact (mem_eigenspace_iff.mp (b i.1 i.2).property)

end SineBetaMom

end
