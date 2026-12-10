module

public import SineBetaMom.CompactSpectrumStability
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

open Module Module.End
open scoped InnerProductSpace

namespace SineBetaMom

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}

namespace SignedDiagonalSpectrum

variable (S : SignedDiagonalSpectrum T)

/-- Restricting the diagonalizing Hilbert basis to a single eigenvalue gives
a Hilbert basis of the eigenspace of that value. -/
noncomputable def eigenspaceBasis (hT : T.IsSymmetric) (a : ℝ) :
    HilbertBasis {i // S.ev i = a} ℝ (eigenspace T.toLinearMap a) := by
  let F := eigenspace T.toLinearMap a
  let : IsClosed (F : Set E) := T.isClosed_eigenspace a
  let v (i : {i // S.ev i = a}) : F :=
    ⟨S.basis i, mem_eigenspace_iff.mpr <|
      (S.diagonal i).trans (congrArg (fun r : ℝ => r • S.basis i) i.property)⟩
  have hv : Orthonormal ℝ v := F.subtypeₗᵢ.orthonormal_comp_iff.mp
    (S.basis.orthonormal.comp _ Subtype.val_injective)
  refine HilbertBasis.mkOfOrthogonalEqBot hv (le_antisymm ?_ bot_le)
  intro x hx
  have hInner (i : S.index) : ⟪S.basis i, (x : E)⟫_ℝ = 0 := by
    by_cases hi : S.ev i = a
    · exact hx (v ⟨i, hi⟩) (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · let y : eigenspace T.toLinearMap (S.ev i) :=
        ⟨S.basis i, mem_eigenspace_iff.mpr (S.diagonal i)⟩
      exact hT.orthogonalFamily_eigenspaces hi y x
  have hs := S.basis.hasSum_inner_mul_inner (x : E) (x : E)
  simp only [hInner, mul_zero] at hs
  have hx0 : (x : E) = 0 := inner_self_eq_zero.mp (hs.unique hasSum_zero)
  rw [Submodule.mem_bot]
  exact Subtype.ext hx0

private noncomputable def valueFiberEquiv {a : ℝ} (ha : a ≠ 0) :
    {i // S.value i = a} ≃ {i // S.ev i = a} :=
  (Equiv.subtypeSubtypeEquivSubtype (fun {_} h => h.trans_ne ha)).symm.trans
    ((S.nonzeroIndexEquiv.subtypeEquiv (fun i => by rw [S.value_eq_ev])).trans
      (Equiv.subtypeSubtypeEquivSubtype (fun {_} h => h.trans_ne ha)))

/-- The slots for each nonzero eigenvalue form a finite type. -/
theorem finite_valueFiber (hC : IsCompactOperator T) (hT : T.IsSymmetric)
    {a : ℝ} (ha : a ≠ 0) : Finite {i // S.value i = a} := by
  let : FiniteDimensional ℝ (eigenspace T.toLinearMap a) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hC a ha
  let : Finite {i // S.ev i = a} := (S.eigenspaceBasis hT a).orthonormal.linearIndependent.finite
  exact Finite.of_equiv _ (S.valueFiberEquiv ha).symm

/-- A nonzero eigenvalue occurs exactly as often in the signed list as the
dimension of its eigenspace. The fiber is finite by compactness. -/
theorem multiplicity_eq_finrank (hC : IsCompactOperator T) (hT : T.IsSymmetric)
    {a : ℝ} (ha : a ≠ 0) :
    Nat.card {i // S.value i = a} = Module.finrank ℝ (eigenspace T.toLinearMap a) := by
  let : FiniteDimensional ℝ (eigenspace T.toLinearMap a) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hC a ha
  let b := S.eigenspaceBasis hT a
  let : Finite {i // S.ev i = a} := b.orthonormal.linearIndependent.finite
  let : Fintype {i // S.ev i = a} := Fintype.ofFinite _
  exact (Nat.card_congr (S.valueFiberEquiv ha)).trans (Module.finrank_eq_nat_card_basis
    b.toOrthonormalBasis.toBasis).symm

/-- When every nonzero eigenspace has dimension at most one, the nonzero
slots of the signed list are distinct. -/
theorem injOn_value_of_finrank_le_one (hC : IsCompactOperator T) (hT : T.IsSymmetric)
    (hSimple : ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ (eigenspace T.toLinearMap a) ≤ 1) :
    Set.InjOn S.value {i | S.value i ≠ 0} := by
  intro i hi j _ hj
  let : Finite {k // S.value k = S.value i} := S.finite_valueFiber hC hT hi
  have hCard : Nat.card {k // S.value k = S.value i} ≤ 1 :=
    (S.multiplicity_eq_finrank hC hT hi).trans_le (hSimple _ hi)
  let : Subsingleton {k // S.value k = S.value i} := Finite.card_le_one_iff_subsingleton.mp hCard
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨i, rfl⟩ : {k // S.value k = S.value i}) ⟨j, hj.symm⟩)

/-- The nonzero values in the signed list are exactly the eigenvalues. -/
theorem hasEigenvalue_iff_exists_value (hT : T.IsSymmetric) {a : ℝ} (ha : a ≠ 0) :
    HasEigenvalue (T : Module.End ℝ E) a ↔ ∃ i, S.value i = a := by
  constructor
  · intro h
    obtain ⟨x, hx, hx0⟩ := h.exists_hasEigenvector
    have hEx : Nonempty {i // S.ev i = a} := by
      by_contra! h
      let : IsEmpty {i // S.ev i = a} := h
      let b := S.eigenspaceBasis hT a
      let y : eigenspace T.toLinearMap a := ⟨x, hx⟩
      have hSum := b.hasSum_repr y
      have hZero (i : {i // S.ev i = a}) : b.repr y i • b i = 0 := isEmptyElim i
      simp only [hZero] at hSum
      exact hx0 (congrArg Subtype.val (hSum.unique hasSum_zero))
    obtain ⟨i, hi⟩ := hEx
    let i₀ : {i // S.ev i ≠ 0} := ⟨i, hi.trans_ne ha⟩
    let j := S.nonzeroIndexEquiv.symm i₀
    refine ⟨j, (S.value_eq_ev j).trans ?_⟩
    change S.ev (S.nonzeroIndexEquiv (S.nonzeroIndexEquiv.symm i₀)) = a
    rw [Equiv.apply_symm_apply]
    exact hi
  · rintro ⟨i, hi⟩
    let i₀ : {i // S.value i ≠ 0} := ⟨i, hi.trans_ne ha⟩
    let j := S.nonzeroIndexEquiv i₀
    have hEv : S.ev j = a := (S.value_eq_ev i₀).symm.trans hi
    apply hasEigenvalue_of_hasEigenvector (x := S.basis j)
    refine ⟨mem_eigenspace_iff.mpr <|
      (S.diagonal j).trans (congrArg (fun r : ℝ => r • S.basis j) hEv), ?_⟩
    intro hZero
    have hNorm := S.basis.orthonormal.1 j
    rw [hZero, norm_zero] at hNorm
    exact zero_ne_one hNorm

end SignedDiagonalSpectrum

end SineBetaMom

end
