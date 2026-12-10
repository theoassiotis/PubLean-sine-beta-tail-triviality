module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators InnerProductSpace Topology

namespace SineBetaMom

/-- Decreasing list of the positive diagonal entries, with their multiplicities.
The equivalence accounts for each positive entry once. Any unused slots are zero. -/
structure PositiveDiagonalEnumeration {ι : Type*} (ev : ι → ℝ) where
  value : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ value k
  antitone : Antitone value
  toIndex : {k // 0 < value k} ≃ {i // 0 < ev i}
  value_eq : ∀ k : {k // 0 < value k}, value k = ev (toIndex k)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_nonzero_sum_inner_eq_zero {k : ℕ}
    {v : Fin (k + 1) → E} (hv : Orthonormal ℝ v) (w : Fin k → E) :
    ∃ c : Fin (k + 1) → ℝ, (∑ j, c j • v j) ≠ 0 ∧
      ∀ i, ⟪w i, ∑ j, c j • v j⟫_ℝ = 0 := by
  let V : (Fin (k + 1) → ℝ) →ₗ[ℝ] E :=
    ∑ j, (LinearMap.proj j).smulRight (v j)
  let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    (LinearMap.pi (fun i => innerₗ E (w i))).comp V
  have hV (c : Fin (k + 1) → ℝ) : V c = ∑ j, c j • v j := by
    simp [V, LinearMap.sum_apply]
  have hL (c : Fin (k + 1) → ℝ) (i : Fin k) : L c i = ⟪w i, V c⟫_ℝ := by
    rfl
  have hNoninj : ¬ Function.Injective L := by
    intro h
    have hDim := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_fin_fun, Nat.not_succ_le_self] at hDim
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hNoninj
  have hL0 : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
  refine ⟨a - b, ?_, fun i => ?_⟩
  · intro hc
    apply hne
    apply sub_eq_zero.mp
    funext j
    exact linearIndependent_iff'.mp hv.linearIndependent Finset.univ (a - b) hc j
      (Finset.mem_univ j)
  · rw [← hV, ← hL, hL0]
    rfl

private theorem inner_apply_le_of_diagonal_bound
    {ι : Type*} {T : E →L[ℝ] E} (hT : T.IsSymmetric)
    (b : HilbertBasis ι ℝ E) (ev : ι → ℝ) (hDiag : ∀ i, T (b i) = ev i • b i)
    (x : E) {t : ℝ} (hTail : ∀ i, ev i ≤ t ∨ ⟪b i, x⟫_ℝ = 0) :
    ⟪x, T x⟫_ℝ ≤ t * ‖x‖^2 := by
  have hInner (i : ι) : ⟪b i, T x⟫_ℝ = ev i * ⟪x, b i⟫_ℝ := by
    have hSym : ⟪T (b i), x⟫_ℝ = ⟪b i, T x⟫_ℝ := hT (b i) x
    rw [← hSym, hDiag, real_inner_smul_left, real_inner_comm (b i) x]
  have hS := b.hasSum_inner_mul_inner x (T x)
  have hS' : HasSum (fun i => ev i * (⟪x, b i⟫_ℝ)^2) ⟪x, T x⟫_ℝ := by
    convert hS using 1
    funext i
    rw [hInner]
    ring
  have hNorm : HasSum (fun i => (⟪x, b i⟫_ℝ)^2) (‖x‖^2) := by
    simpa only [real_inner_comm (b _) x, ← pow_two, real_inner_self_eq_norm_sq] using
      b.hasSum_inner_mul_inner x x
  have hN := hNorm.mul_left t
  rw [← hS'.tsum_eq, ← hN.tsum_eq]
  refine Summable.tsum_le_tsum (fun i => ?_) hS'.summable hN.summable
  rcases hTail i with h | h
  · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · have hZero : ⟪x, b i⟫_ℝ = 0 := (real_inner_comm (b i) x).trans h
    simp [hZero]

namespace PositiveDiagonalEnumeration

variable {ι : Type*} {ev : ι → ℝ} (p : PositiveDiagonalEnumeration ev)

private noncomputable def testingVector (b : HilbertBasis ι ℝ E) (k : ℕ) : E :=
  if hk : 0 < p.value k then b (p.toIndex ⟨k, hk⟩) else 0

private theorem eigenvalue_le_or_inner_eq_zero
    (b : HilbertBasis ι ℝ E) (k : ℕ) {x : E}
    (hx : ∀ j : Fin k, ⟪p.testingVector b j, x⟫_ℝ = 0) (i : ι) :
    ev i ≤ p.value k ∨ ⟪b i, x⟫_ℝ = 0 := by
  by_cases hi : ev i ≤ p.value k
  · exact Or.inl hi
  have hiPos : 0 < ev i := (p.nonneg k).trans_lt (lt_of_not_ge hi)
  let j := p.toIndex.symm ⟨i, hiPos⟩
  have hjEv : p.value j = ev i := by
    have h := p.value_eq j
    change p.value j = ev (p.toIndex (p.toIndex.symm ⟨i, hiPos⟩)) at h
    rwa [Equiv.apply_symm_apply] at h
  have hj : (j : ℕ) < k := by
    by_contra! h
    exact hi (hjEv ▸ p.antitone h)
  have hV : p.testingVector b j = b i := by
    rw [testingVector, dite_eq_left j.property]
    change b (p.toIndex (p.toIndex.symm ⟨i, hiPos⟩)) = b i
    rw [Equiv.apply_symm_apply]
  exact Or.inr (hV ▸ hx ⟨j, hj⟩)

private theorem sub_le_operatorNorm
    {κ : Type*} {other : κ → ℝ} (q : PositiveDiagonalEnumeration other)
    {A B : E →L[ℝ] E} (hB : B.IsSymmetric)
    (a : HilbertBasis ι ℝ E) (b : HilbertBasis κ ℝ E)
    (hA : ∀ i, A (a i) = ev i • a i) (hBdiag : ∀ i, B (b i) = other i • b i)
    (k : ℕ) : p.value k - q.value k ≤ ‖A - B‖ := by
  by_contra! h
  have hPos : 0 < p.value k := by
    linarith [q.nonneg k, norm_nonneg (A - B)]
  let j (i : Fin (k + 1)) : {j // 0 < p.value j} :=
    ⟨i, hPos.trans_le (p.antitone (Nat.le_of_lt_succ i.isLt))⟩
  let v (i : Fin (k + 1)) : E := a (p.toIndex (j i))
  have hv : Orthonormal ℝ v := a.orthonormal.comp (fun i => (p.toIndex (j i)).val) <| by
    intro i₁ i₂ hEq
    exact Fin.ext (congrArg Subtype.val (p.toIndex.injective (Subtype.ext hEq)))
  obtain ⟨c, hc, hx⟩ := exists_nonzero_sum_inner_eq_zero hv
    (fun i : Fin k => q.testingVector b i)
  let x := ∑ i, c i • v i
  have hPosx : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hBbound : ⟪x, B x⟫_ℝ ≤ q.value k * ‖x‖^2 :=
    inner_apply_le_of_diagonal_bound hB b other hBdiag x
      (q.eigenvalue_le_or_inner_eq_zero b k hx)
  have hAx : A x = ∑ i, (c i * p.value (j i)) • v i := by
    simp only [x, map_sum, map_smul, v, hA, smul_smul, p.value_eq]
  have hNorm : ‖x‖^2 = ∑ i, (c i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [x, pow_two] using hv.inner_sum c c Finset.univ
  have hAform : ⟪x, A x⟫_ℝ = ∑ i, p.value (j i) * (c i)^2 := by
    rw [hAx]
    convert hv.inner_sum c (fun i => c i * p.value (j i)) Finset.univ using 1
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  have hAbound : p.value k * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ := by
    rw [hNorm, hAform, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (p.antitone (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  have hDiff : ⟪x, A x⟫_ℝ - ⟪x, B x⟫_ℝ ≤ ‖A - B‖ * ‖x‖^2 := by
    rw [← inner_sub_right]
    calc
      _ ≤ ‖x‖ * ‖(A - B) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A - B‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((A - B).le_opNorm x) (norm_nonneg _)
      _ = _ := by ring
  have hContr := mul_lt_mul_of_pos_right h hPosx
  linarith

/-- The distance between corresponding positive eigenvalues of real symmetric
operators is bounded by their operator-norm distance. The lists include zero
padding and match multiplicities by their bijections with positive diagonal entries. -/
theorem abs_sub_le_operatorNorm
    {κ : Type*} {other : κ → ℝ} (q : PositiveDiagonalEnumeration other)
    {A B : E →L[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (a : HilbertBasis ι ℝ E) (b : HilbertBasis κ ℝ E)
    (hAdiag : ∀ i, A (a i) = ev i • a i) (hBdiag : ∀ i, B (b i) = other i • b i)
    (k : ℕ) : |p.value k - q.value k| ≤ ‖A - B‖ := by
  rw [abs_sub_le_iff]
  exact ⟨p.sub_le_operatorNorm q hB a b hAdiag hBdiag k,
    norm_sub_rev B A ▸ q.sub_le_operatorNorm p hA b a hBdiag hAdiag k⟩

end PositiveDiagonalEnumeration

end SineBetaMom

end
