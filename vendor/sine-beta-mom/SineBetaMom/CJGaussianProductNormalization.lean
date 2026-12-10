module

public import SineBetaMom.CJGaussianProductMaximal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Deterministic multiplier obtained by taking the product of prefix
means. -/
noncomputable def cjGaussianPrefixMultiplier {n : ℕ} (c : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ cjVerticalPrefixIndices n k, c j

theorem cjGaussianPairedProduct_mul_coordinate {E : Type*} {n : ℕ}
    (a : Fin n → E → ℝ) (c : Fin n → ℝ) (k : ℕ) (x : Fin n → E) :
    cjGaussianPairedProduct (fun j v => c j * a j v) k x =
      cjGaussianPrefixMultiplier c k * cjGaussianPairedProduct a k x := by
  simp only [cjGaussianPairedProduct, cjGaussianPrefixMultiplier, Finset.prod_mul_distrib]

/-- Prefix products of means in the unit interval remain in that
interval. -/
theorem abs_cjGaussianPrefixMultiplier_le_one {n : ℕ}
    {c : Fin n → ℝ} (hc : ∀ j, |c j| ≤ 1) (k : ℕ) :
    |cjGaussianPrefixMultiplier c k| ≤ 1 := by
  rw [cjGaussianPrefixMultiplier, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hc j)

theorem abs_cjGaussianPrefixMultiplier_sub_le_sum {n : ℕ}
    {c d : Fin n → ℝ} (hc : ∀ j, |c j| ≤ 1) (hd : ∀ j, |d j| ≤ 1) (k : ℕ) :
    |cjGaussianPrefixMultiplier c k - cjGaussianPrefixMultiplier d k| ≤ ∑ j, |c j - d j| := by
  unfold cjGaussianPrefixMultiplier
  have h := cjGaussian_abs_finset_prod_sub_prod_le (cjVerticalPrefixIndices n k)
    c d (fun _ => 1) (fun _ _ => le_rfl) (fun j _ => hc j) (fun j _ => hd j)
  simp only [Finset.prod_const_one, one_mul] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => abs_nonneg _))

/-- The maximal difference event is measurable on the row space. -/
theorem measurableSet_cjGaussianPairedProduct_sub_max {E : Type*} [MeasurableSpace E]
    {m n : ℕ} {a b : Fin n → E → ℝ} (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j))
    (ε : ℝ) :
    MeasurableSet {x | ∃ k ≤ m, ε ≤ |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|} := by
  have hSet : {x | ∃ k ≤ m, ε ≤ |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|} =
      ⋃ k : ℕ, {x | k ≤ m ∧ ε ≤ |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|} := by
    ext x
    simp
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ m
  · have hMeas {f : Fin n → E → ℝ} (hf : ∀ j, Measurable (f j)) :
        Measurable (cjGaussianPairedProduct f k) :=
      (measurable_cjGaussianPairedProduct hf k).mono ((cjGaussianPairedFiltration n).le k) le_rfl
    have habs : Measurable (fun x => |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|) :=
      continuous_abs.measurable.comp ((hMeas ha).sub (hMeas hb))
    simpa only [hk, true_and] using measurableSet_le measurable_const habs
  · simp [hk]

/-- Comparison after restoring deterministic prefix multipliers, with
separate error from the difference of the mean products. -/
theorem cjGaussianPairedProduct_scaled_sub_maximal {E : Type*} [MeasurableSpace E]
    {n : ℕ} {μ : Fin n → Measure E} [∀ j, IsProbabilityMeasure (μ j)]
    {a b : Fin n → E → ℝ} (haM : ∀ j, Measurable (a j)) (hbM : ∀ j, Measurable (b j))
    (ha : ∀ j, MemLp (a j) 2 (μ j)) (hb : ∀ j, MemLp (b j) 2 (μ j))
    (haMean : ∀ j, (∫ v, a j v ∂μ j) = 1) (hbMean : ∀ j, (∫ v, b j v ∂μ j) = 1)
    (d : Fin n → ℝ) (hd : ∀ j, 0 ≤ d j) {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hVa : ∀ j, (∫ v, (a j v - 1)^2 ∂μ j) ≤ A * d j)
    (hVb : ∀ j, (∫ v, (b j v - 1)^2 ∂μ j) ≤ A * d j)
    (hErr : ∀ j, (∫ v, (a j v - b j v)^2 ∂μ j) ≤ e * d j)
    (c₁ c₂ : Fin n → ℝ) {M η ε : ℝ}
    (hM : 0 < M) (hη : 0 < η) (hε : 0 < ε)
    (hC₁ : ∀ k ≤ n, |cjGaussianPrefixMultiplier c₁ k| ≤ M)
    (hC : ∀ k ≤ n, |cjGaussianPrefixMultiplier c₁ k - cjGaussianPrefixMultiplier c₂ k| ≤ η) :
    (Measure.pi μ) {x | ∃ k ≤ n, ε ≤ |cjGaussianPairedProduct (fun j v => c₁ j * a j v) k x -
      cjGaussianPairedProduct (fun j v => c₂ j * b j v) k x|} ≤
      ENNReal.ofReal ((2 * Real.exp (A * ∑ j, d j) * Real.sqrt (A*e) * ∑ j, d j) / (ε / (2*M))^2) +
        ENNReal.ofReal (Real.exp (A * ∑ j, d j) / (ε / (2*η))^2) := by
  let E₁ := {x | ∃ k ≤ n, ε / (2*M) ≤ |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|}
  let E₂ := {x | ∃ k ≤ n, ε / (2*η) ≤ |cjGaussianPairedProduct b k x|}
  have hSub :
      {x | ∃ k ≤ n, ε ≤ |cjGaussianPairedProduct (fun j v => c₁ j * a j v) k x -
        cjGaussianPairedProduct (fun j v => c₂ j * b j v) k x|} ⊆ E₁ ∪ E₂ := by
    rintro x ⟨k, hk, hx⟩
    by_cases h₁ : ε / (2*M) ≤ |cjGaussianPairedProduct a k x - cjGaussianPairedProduct b k x|
    · exact Or.inl ⟨k, hk, h₁⟩
    by_cases h₂ : ε / (2*η) ≤ |cjGaussianPairedProduct b k x|
    · exact Or.inr ⟨k, hk, h₂⟩
    exfalso
    let U := cjGaussianPairedProduct a k x
    let V := cjGaussianPairedProduct b k x
    let c := cjGaussianPrefixMultiplier c₁ k
    let d := cjGaussianPrefixMultiplier c₂ k
    rw [cjGaussianPairedProduct_mul_coordinate, cjGaussianPairedProduct_mul_coordinate] at hx
    have hC₀ := hC₁ k hk
    have hCD := hC k hk
    have hFirst : |c| * |U - V| < ε / 2 := by
      refine (mul_le_mul_of_nonneg_right hC₀ (abs_nonneg _)).trans_lt ?_
      have h := mul_lt_mul_of_pos_left (lt_of_not_ge h₁) hM
      convert h using 1
      field_simp
    have hSecond : |c - d| * |V| < ε / 2 := by
      refine (mul_le_mul_of_nonneg_right hCD (abs_nonneg _)).trans_lt ?_
      have h := mul_lt_mul_of_pos_left (lt_of_not_ge h₂) hη
      convert h using 1
      field_simp
    change ε ≤ |c * U - d * V| at hx
    rw [show c * U - d * V = c * (U - V) + (c - d) * V by ring] at hx
    have h := (abs_add_le (c * (U - V)) ((c - d) * V))
    rw [abs_mul, abs_mul] at h
    linarith
  have h₁ : 0 < ε / (2*M) := div_pos hε (mul_pos (by norm_num) hM)
  have h₂ : 0 < ε / (2*η) := div_pos hε (mul_pos (by norm_num) hη)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add (cjGaussianPairedProduct_sub_maximal haM hbM ha hb haMean hbMean d hd hA he hVa hVb hErr h₁)
      (cjGaussianPairedProduct_maximal hbM hb hbMean d hVb h₂)))

end SineBetaMom

end
