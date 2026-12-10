module

public import SineBetaMom.CompactSpectrumStabilityBasis
public import SineBetaMom.CompactSpectrumStabilityOrder
public import SineBetaMom.CompactSpectrumStabilitySquares
public import SineBetaMom.L2IntegralKernelCompact
public import SineBetaMom.L2IntegralKernelHilbertSchmidt
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace SineBetaMom

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A signed, zero-padded enumeration of the eigenvalues of a diagonalized
operator. Each sign is listed in decreasing order of absolute value.
The internal Hilbert basis records multiplicities. -/
structure SignedDiagonalSpectrum (T : E →L[ℝ] E) where
  index : Type u
  countable_index : Countable index
  basis : HilbertBasis index ℝ E
  ev : index → ℝ
  diagonal : ∀ i, T (basis i) = ev i • basis i
  positive : PositiveDiagonalEnumeration ev
  negative : PositiveDiagonalEnumeration (fun i => -ev i)

namespace SignedDiagonalSpectrum

variable {T : E →L[ℝ] E} (S : SignedDiagonalSpectrum T)

/-- The left branch contains positive entries and the right branch negative
entries. Each branch is padded by zeros if it terminates. -/
def value : ℕ ⊕ ℕ → ℝ := Sum.elim S.positive.value (fun k => -S.negative.value k)

/-- Splitting a nonzero real list entry by its sign gives an equivalent index. -/
noncomputable def positiveNegativeEquiv {ι : Type*} (ev : ι → ℝ) :
    {i // 0 < ev i} ⊕ {i // 0 < -ev i} ≃ {i // ev i ≠ 0} where
  toFun := Sum.elim (fun i => ⟨i, i.property.ne'⟩)
    (fun i => ⟨i, (neg_pos.mp i.property).ne⟩)
  invFun i := if h : 0 < ev i then Sum.inl ⟨i, h⟩ else
    Sum.inr ⟨i, neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) i.property)⟩
  left_inv := by
    intro i
    cases i with
    | inl i => simp [i.property]
    | inr i => simp [(neg_pos.mp i.property).not_gt]
  right_inv := by
    intro i
    by_cases h : 0 < ev i <;> simp [h]

/-- Nonzero slots correspond to the individual nonzero basis eigenvalues.
This identifies the values with their multiplicities and discards padding. -/
noncomputable def nonzeroIndexEquiv : {i // S.value i ≠ 0} ≃ {i // S.ev i ≠ 0} :=
  Equiv.subtypeSum.trans <| (Equiv.sumCongr
    ((Equiv.subtypeEquivRight fun k => ne_comm.trans (S.positive.nonneg k).lt_iff_ne.symm).trans
      S.positive.toIndex)
    ((Equiv.subtypeEquivRight fun k =>
      (neg_ne_zero : -S.negative.value k ≠ 0 ↔ S.negative.value k ≠ 0).trans
        (ne_comm.trans (S.negative.nonneg k).lt_iff_ne.symm)).trans
      S.negative.toIndex)).trans (positiveNegativeEquiv S.ev)

theorem value_eq_ev (i : {i // S.value i ≠ 0}) :
    S.value i = S.ev (S.nonzeroIndexEquiv i) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | inl k => exact S.positive.value_eq ⟨k, lt_of_le_of_ne (S.positive.nonneg k) (Ne.symm hi)⟩
  | inr k =>
    have hk : 0 < S.negative.value k :=
      lt_of_le_of_ne (S.negative.nonneg k) (Ne.symm (neg_ne_zero.mp hi))
    change -S.negative.value k = S.ev (S.negative.toIndex ⟨k, hk⟩)
    simpa using congrArg Neg.neg (S.negative.value_eq ⟨k, hk⟩)

private theorem support_sq_subset_nonzero {ι : Type*} (f : ι → ℝ) :
    Function.support (fun i => (f i)^2) ⊆ {i | f i ≠ 0} := by
  intro i hi hi0
  exact hi (by simp [hi0])

/-- Parseval energy is invariant under the signed ordering and zero padding. -/
theorem hasSum_value_sq {c : ℝ} (h : HasSum (fun i => (S.ev i)^2) c) :
    HasSum (fun i => (S.value i)^2) c := by
  have hEv : HasSum (fun i : {i // S.ev i ≠ 0} => (S.ev i)^2) c :=
    (hasSum_subtype_iff_of_support_subset (support_sq_subset_nonzero S.ev)).mpr h
  have hValue : HasSum (fun i : {i // S.value i ≠ 0} => (S.value i)^2) c := by
    have hReindex := (S.nonzeroIndexEquiv.hasSum_iff
      (f := fun i : {i // S.ev i ≠ 0} => (S.ev i)^2)).mpr hEv
    convert hReindex using 1
    funext i
    exact congrArg (· ^ 2) (S.value_eq_ev i)
  exact (hasSum_subtype_iff_of_support_subset (support_sq_subset_nonzero S.value)).mp hValue

private theorem isSymmetric_neg {A : E →L[ℝ] E} (hA : A.IsSymmetric) :
    (-A : E →L[ℝ] E).IsSymmetric := by
  intro x y
  change ⟪-(A x), y⟫_ℝ = ⟪x, -(A y)⟫_ℝ
  rw [inner_neg_left, inner_neg_right]
  exact congrArg Neg.neg (hA x y)

/-- Each signed slot of the eigenvalue list is 1-Lipschitz in operator norm. -/
theorem abs_sub_le_operatorNorm {U : E →L[ℝ] E} (R : SignedDiagonalSpectrum U)
    (hT : T.IsSymmetric) (hU : U.IsSymmetric) (i : ℕ ⊕ ℕ) :
    |S.value i - R.value i| ≤ ‖T - U‖ := by
  cases i with
  | inl k =>
    exact S.positive.abs_sub_le_operatorNorm R.positive hT hU
      S.basis R.basis S.diagonal R.diagonal k
  | inr k =>
    have h := S.negative.abs_sub_le_operatorNorm R.negative
      (A := -T) (B := -U) (isSymmetric_neg hT) (isSymmetric_neg hU)
      S.basis R.basis (fun i => by simp [S.diagonal]) (fun i => by simp [R.diagonal]) k
    have hEq : -T - (-U) = -(T - U) := by abel
    rw [hEq, norm_neg] at h
    change |-S.negative.value k - (-R.negative.value k)| ≤ ‖T - U‖
    rw [show -S.negative.value k - (-R.negative.value k) =
      -(S.negative.value k - R.negative.value k) by abel, abs_neg]
    exact h

end SignedDiagonalSpectrum

section Kernel

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem hasSum_realL2KernelOperator_eigenvalue_sq {ι : Type*} [Countable ι]
    (K : Lp ℝ 2 (μ.prod μ)) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (ev : ι → ℝ)
    (hDiag : ∀ i, realL2KernelOperator K (b i) = ev i • b i) :
    HasSum (fun i => (ev i)^2) (‖K‖^2) := by
  simpa only [hDiag, norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs] using
    hasSum_realL2KernelOperator_basis_sq μ b K

/-- The signed eigenvalue enumeration of a symmetric square-integrable
kernel on separable real L², including multiplicities and zero padding. -/
noncomputable def realL2KernelSpectrum [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (K : Lp ℝ 2 (μ.prod μ)) (hSym : (realL2KernelOperator K).IsSymmetric) :
    SignedDiagonalSpectrum (realL2KernelOperator K) := by
  have hBasis := exists_hilbertBasis_eigenvectors (isCompactOperator_realL2KernelOperator K) hSym
  let ι := Classical.choose hBasis
  let b := Classical.choose (Classical.choose_spec hBasis)
  let ev := Classical.choose (Classical.choose_spec (Classical.choose_spec hBasis))
  have hDiag : ∀ i : ι, realL2KernelOperator K (b i) = ev i • b i :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hBasis))
  let : Countable ι := countable_of_orthonormal b.orthonormal
  have hSum := hasSum_realL2KernelOperator_eigenvalue_sq K b ev hDiag
  have hNeg : Summable (fun i => (-ev i)^2) := by simpa using hSum.summable
  exact {
    index := ι
    countable_index := inferInstance
    basis := b
    ev := ev
    diagonal := hDiag
    positive := (PositiveDiagonalEnumeration.exists_of_summable_sq hSum.summable).some
    negative := (PositiveDiagonalEnumeration.exists_of_summable_sq hNeg).some }

theorem hasSum_realL2KernelSpectrum_value_sq
    (K : Lp ℝ 2 (μ.prod μ)) (S : SignedDiagonalSpectrum (realL2KernelOperator K)) :
    HasSum (fun i => (S.value i)^2) (‖K‖^2) := by
  let : Countable S.index := S.countable_index
  exact S.hasSum_value_sq (hasSum_realL2KernelOperator_eigenvalue_sq K S.basis S.ev S.diagonal)

/-- L² convergence of real symmetric kernels gives ℓ² convergence of their
signed eigenvalue lists on the common zero-padded index type. This conclusion
uses only the qualitative kernel limit and is independent of basis choices. -/
theorem tendsto_signedKernelSpectrum_sq_sub
    {α : Type*} {l : Filter α} {K : α → Lp ℝ 2 (μ.prod μ)} {L : Lp ℝ 2 (μ.prod μ)}
    (hK : Tendsto K l (𝓝 L))
    (hSymK : ∀ a, (realL2KernelOperator (K a)).IsSymmetric)
    (hSymL : (realL2KernelOperator L).IsSymmetric)
    (R : ∀ a, SignedDiagonalSpectrum (realL2KernelOperator (K a)))
    (S : SignedDiagonalSpectrum (realL2KernelOperator L)) :
    Tendsto (fun a => ∑' i, ((R a).value i - S.value i)^2) l (𝓝 0) := by
  have hRK (a : α) := hasSum_realL2KernelSpectrum_value_sq (K a) (R a)
  have hSL := hasSum_realL2KernelSpectrum_value_sq L S
  apply tendsto_tsum_sq_sub_of_coord_and_tsum_sq (fun a => (hRK a).summable) hSL.summable
  · intro i
    rw [Metric.tendsto_nhds] at hK ⊢
    intro ε hε
    filter_upwards [hK ε hε] with a ha
    rw [dist_eq_norm, Real.norm_eq_abs]
    rw [dist_eq_norm] at ha
    exact ((R a).abs_sub_le_operatorNorm S (hSymK a) hSymL i).trans_lt
      ((norm_realL2KernelOperator_sub_le (K a) L).trans_lt ha)
  · simp only [(hRK _).tsum_eq, hSL.tsum_eq]
    exact hK.norm.pow 2

end Kernel

end SineBetaMom

end
