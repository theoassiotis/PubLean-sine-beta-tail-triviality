module

public import SineBetaMom.CJHorizontalPathConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- Delete increments strictly before the left endpoint of a block. -/
noncomputable def cjHorizontalAfter {n : ℕ} (a : ℕ) (c : Fin n → ℝ) (j : Fin n) : ℝ :=
  if a ≤ j.val then c j else 0

theorem cjHorizontal_tail_eq_after {n k a : ℕ} (hak : a ≤ k) (c : Fin n → ℝ) (z : Fin n → ℝ) :
    cjHorizontalPartial (cjHorizontalAfter a c) n z - cjHorizontalPartial (cjHorizontalAfter a c) k z =
      cjHorizontalPartial c n z - cjHorizontalPartial c k z := by
  simp only [cjHorizontalPartial_eq_full]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : a ≤ j.val
  · simp [cjHorizontalAfter, hj]
  · have hjk : j.val < k := (Nat.lt_of_not_ge hj).trans_le hak
    simp [cjHorizontalAfter, hj, hjk, j.isLt]

/-- Weighted maximal estimate on a block, using only the variance after its
left endpoint. This is the finite-block probability estimate in (74). -/
theorem cjHorizontal_pearson_weighted_block_after {n : ℕ} (m c : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (a : ℕ) (I : Finset ℕ) (b : ℕ → ℝ) {B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hI : ∀ k ∈ I, a ≤ k ∧ k ≤ n)
    (hb : ∀ k ∈ I, B ≤ b k) :
    (Measure.pi fun j => cjPearsonLaw (m j))
      {z | ∃ k ∈ I, R * b k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ≤
      ENNReal.ofReal (4 * (∑ j, (cjHorizontalAfter a c j) ^ (2 : ℕ) / (2 * m j - 3)) /
        (R * B) ^ (2 : ℕ)) := by
  apply (measure_mono ?_).trans
    (cjHorizontal_pearson_weighted_block m (cjHorizontalAfter a c) hm I b hB hR
      (fun k hk => (hI k hk).2) hb)
  rintro z ⟨k, hk, hTail⟩
  refine ⟨k, hk, ?_⟩
  rw [cjHorizontal_tail_eq_after (hI k hk).1]
  exact hTail

/-- Summable block estimates control the global weighted maximum. The
choice of geometric blocks and their deterministic variance sum is separate. -/
theorem cjHorizontal_pearson_weighted_blocks {n : ℕ} (m c : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (I : ι → Finset ℕ) (b : ℕ → ℝ) (B : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hB : ∀ i, 0 < B i) (hI : ∀ i k, k ∈ I i → a i ≤ k ∧ k ≤ n)
    (hb : ∀ i k, k ∈ I i → B i ≤ b k)
    (hCover : ∀ k ≤ n, ∃ i, k ∈ I i) :
    (Measure.pi fun j => cjPearsonLaw (m j))
      {z | ∃ k ≤ n, R * b k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ≤
      ∑ i, ENNReal.ofReal (4 * (∑ j, (cjHorizontalAfter (a i) c j) ^ (2 : ℕ) / (2 * m j - 3)) /
        (R * B i) ^ (2 : ℕ)) := by
  classical
  let E (i : ι) := {z : Fin n → ℝ | ∃ k ∈ I i,
    R * b k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|}
  have hSub : {z : Fin n → ℝ | ∃ k ≤ n,
      R * b k ≤ |cjHorizontalPartial c n z - cjHorizontalPartial c k z|} ⊆ ⋃ i, E i := by
    rintro z ⟨k, hk, hTail⟩
    obtain ⟨i, hi⟩ := hCover k hk
    exact mem_iUnion.mpr ⟨i, k, hi, hTail⟩
  calc
    _ ≤ (Measure.pi fun j => cjPearsonLaw (m j)) (⋃ i, E i) := measure_mono hSub
    _ ≤ ∑ i, (Measure.pi fun j => cjPearsonLaw (m j)) (E i) := measure_iUnion_fintype_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      cjHorizontal_pearson_weighted_block_after m c hm (a i) (I i) b (hB i) hR (hI i) (hb i)


/-- The source's K⁻¹ block estimate: on a vertical good event the conditional
variance is at most R*V. The event may depend arbitrarily on the vertical row. -/
theorem cjHorizontal_conditional_weighted_block_after {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ j, 3 / 2 < m j) (c : Y → Fin n → ℝ)
    (hc : ∀ j, Measurable (fun y => c y j)) {A : Set Y} (hA : MeasurableSet A)
    (a : ℕ) (I : Finset ℕ) (b : ℕ → ℝ) {B R V : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hI : ∀ k ∈ I, a ≤ k ∧ k ≤ n)
    (hb : ∀ k ∈ I, B ≤ b k)
    (hVariance : ∀ y ∈ A,
      (∑ j, (cjHorizontalAfter a (c y) j) ^ (2 : ℕ) / (2 * m j - 3)) ≤ R * V) :
    μ.prod (Measure.pi fun j => cjPearsonLaw (m j))
      {p | p.1 ∈ A ∧ ∃ k ∈ I,
        R * b k ≤ |cjHorizontalPartial (c p.1) n p.2 - cjHorizontalPartial (c p.1) k p.2|} ≤
      ENNReal.ofReal (4 * V / (R * B ^ (2 : ℕ))) := by
  have hAfter (j : Fin n) : Measurable (fun y => cjHorizontalAfter a (c y) j) := by
    unfold cjHorizontalAfter
    split
    · exact hc j
    · exact measurable_const
  have h := cjHorizontal_conditional_pearson_maximal (μ := μ) m hm (fun y => cjHorizontalAfter a (c y))
    hAfter hA (mul_pos hR hB) hVariance
  apply (measure_mono ?_).trans (h.trans_eq ?_)
  · rintro ⟨y, z⟩ ⟨hy, k, hk, hTail⟩
    refine ⟨hy, k, (hI k hk).2, ?_⟩
    rw [cjHorizontal_tail_eq_after (hI k hk).1]
    exact (mul_le_mul_of_nonneg_left (hb k hk) hR.le).trans hTail
  · congr 1
    field_simp [hR.ne', hB.ne']

end SineBetaMom

end
