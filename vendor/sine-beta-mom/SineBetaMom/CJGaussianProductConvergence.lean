module

public import SineBetaMom.CJGaussianProductNormalization

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Triangular-row product comparison in probability. The clock stays
bounded, the normalized mean-square error per unit clock tends to zero,
and the deterministic mean products agree uniformly in the prefix. -/
theorem tendsto_measure_cjGaussianPairedProduct_scaled_sub_max
    {I E : Type*} [MeasurableSpace E] {l : Filter I}
    {n : I → ℕ} {μ : (i : I) → Fin (n i) → Measure E}
    [∀ i j, IsProbabilityMeasure (μ i j)]
    (a b : (i : I) → Fin (n i) → E → ℝ)
    (haM : ∀ i j, Measurable (a i j)) (hbM : ∀ i j, Measurable (b i j))
    (d c₁ c₂ : (i : I) → Fin (n i) → ℝ)
    (e η : I → ℝ) (he : Tendsto e l (𝓝 0)) (hη : Tendsto η l (𝓝 0))
    {A D M ε : ℝ} (hA : 0 ≤ A) (hM : 0 < M) (hε : 0 < ε)
    (hRow : ∀ᶠ i in l,
      (∀ j, 0 ≤ d i j) ∧ (∑ j, d i j) ≤ D ∧ 0 ≤ e i ∧ 0 < η i ∧
      (∀ j, MemLp (a i j) 2 (μ i j)) ∧ (∀ j, MemLp (b i j) 2 (μ i j)) ∧
      (∀ j, (∫ v, a i j v ∂μ i j) = 1) ∧ (∀ j, (∫ v, b i j v ∂μ i j) = 1) ∧
      (∀ j, (∫ v, (a i j v - 1)^2 ∂μ i j) ≤ A * d i j) ∧
      (∀ j, (∫ v, (b i j v - 1)^2 ∂μ i j) ≤ A * d i j) ∧
      (∀ j, (∫ v, (a i j v - b i j v)^2 ∂μ i j) ≤ e i * d i j) ∧
      (∀ k ≤ n i, |cjGaussianPrefixMultiplier (c₁ i) k| ≤ M) ∧
      (∀ k ≤ n i, |cjGaussianPrefixMultiplier (c₁ i) k - cjGaussianPrefixMultiplier (c₂ i) k| ≤ η i)) :
    Tendsto (fun i => (Measure.pi (μ i)) {x | ∃ k ≤ n i, ε ≤
      |cjGaussianPairedProduct (fun j v => c₁ i j * a i j v) k x -
        cjGaussianPairedProduct (fun j v => c₂ i j * b i j v) k x|}) l (𝓝 0) := by
  let C := Real.exp (A*D)
  let X (i : I) := (2 * C * Real.sqrt (A*e i) * D) / (ε / (2*M))^2
  let Y (i : I) := C * (2*η i)^2 / ε^2
  have hE : Tendsto (fun i => A*e i) l (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul A
  have hSqrt : Tendsto (fun i => Real.sqrt (A*e i)) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hE
    rw [Real.sqrt_zero] at h
    exact h
  have hX : Tendsto X l (𝓝 0) := by
    simpa only [X, mul_zero, zero_mul, zero_div] using
      ((hSqrt.const_mul (2*C)).mul_const D).div_const ((ε/(2*M))^2)
  have hY : Tendsto Y l (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using
      (((hη.const_mul (2 : ℝ)).pow 2).const_mul C).div_const (ε^2)
  have hX' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hX
  have hY' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hY
  rw [ENNReal.ofReal_zero] at hX' hY'
  have hLim := hX'.add hY'
  rw [add_zero] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hRow] with i hi
  rcases hi with ⟨hd, hDI, heI, hηI, ha, hb, haMean, hbMean, hVa, hVb, hErr, hC, hDiff⟩
  refine (cjGaussianPairedProduct_scaled_sub_maximal (haM i) (hbM i) ha hb haMean hbMean
    (d i) hd hA heI hVa hVb hErr (c₁ i) (c₂ i) hM hηI hε hC hDiff).trans ?_
  apply add_le_add
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hE : Real.exp (A * ∑ j, d i j) ≤ C :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDI hA)
    have hSI : 0 ≤ ∑ j, d i j := Finset.sum_nonneg fun j _ => hd j
    have hF : 2 * Real.exp (A * ∑ j, d i j) * Real.sqrt (A*e i) ≤
        2 * C * Real.sqrt (A*e i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) (Real.sqrt_nonneg _)
    exact mul_le_mul hF hDI hSI (by dsimp [C]; positivity)
  · apply ENNReal.ofReal_le_ofReal
    change Real.exp (A * ∑ j, d i j) / (ε / (2*η i))^2 ≤ C * (2*η i)^2 / ε^2
    rw [div_pow, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDI hA)) (sq_nonneg _)) (sq_nonneg _)

end SineBetaMom

end
