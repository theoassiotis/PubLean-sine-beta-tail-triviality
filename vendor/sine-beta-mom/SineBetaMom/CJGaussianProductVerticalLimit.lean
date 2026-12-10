module

public import SineBetaMom.CJGaussianProductConvergence
public import SineBetaMom.CJGaussianProductFactorError

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private noncomputable def cjGaussianRealRowSup {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (Finset.univ.sup fun j => (v j).toNNReal : NNReal)

private theorem cjGaussianRealRowSup_nonneg {n : ℕ} (v : Fin n → ℝ) :
    0 ≤ cjGaussianRealRowSup v := NNReal.coe_nonneg _

private theorem le_cjGaussianRealRowSup {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    v j ≤ cjGaussianRealRowSup v := by
  calc
    v j ≤ ((v j).toNNReal : ℝ) := Real.le_coe_toNNReal _
    _ ≤ _ := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => (v i).toNNReal) (Finset.mem_univ j))

private theorem cjGaussianRealRowSup_le {n : ℕ} (v : Fin n → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ j, v j ≤ C) : cjGaussianRealRowSup v ≤ C := by
  rw [← Real.coe_toNNReal C hC]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ => Real.toNNReal_mono (hv j))

private theorem eventually_cjGaussianShape_property {n : ℕ → ℕ} {s : (N : ℕ) → Fin (n N) → ℝ}
    (hMin : ∀ C : ℝ, ∀ᶠ N in atTop, ∀ j, C ≤ s N j) {p : ℝ → Prop}
    (hp : ∀ᶠ t in atTop, p t) :
    ∀ᶠ N in atTop, ∀ j, p (s N j) := by
  rcases eventually_atTop.mp hp with ⟨C, hC⟩
  filter_upwards [hMin C] with N hN j
  exact hC (s N j) (hN j)

private theorem tendsto_cjGaussianRealRowSup_of_shape {n : ℕ → ℕ} {s : (N : ℕ) → Fin (n N) → ℝ}
    (hMin : ∀ C : ℝ, ∀ᶠ N in atTop, ∀ j, C ≤ s N j) {v : ℝ → ℝ}
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => cjGaussianRealRowSup (fun j => v (s N j))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    exact Eventually.of_forall fun N => hc.trans_le (cjGaussianRealRowSup_nonneg _)
  · intro c hc
    have h := eventually_cjGaussianShape_property hMin (hv.eventually_lt_const (half_pos hc))
    filter_upwards [h] with N hN
    exact (cjGaussianRealRowSup_le _ (half_pos hc).le (fun j => (hN j).le)).trans_lt
      (half_lt_self hc)

/-- The raw finite and geometric Gaussian vertical prefix products agree
uniformly in probability for rows whose total clock is bounded and whose
smallest shape diverges. The row law is the independent product of the
exact scalar beta-prime/Gaussian couplings. -/
theorem tendsto_measure_cjGaussianVerticalPrefixProducts_sub_max
    {δ D ε : ℝ} (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hε : 0 < ε)
    {n : ℕ → ℕ} (s : (N : ℕ) → Fin (n N) → ℝ)
    (hs : ∀ N j, 0 < s N j)
    (hMin : ∀ C : ℝ, ∀ᶠ N in atTop, ∀ j, C ≤ s N j)
    (hClock : ∀ᶠ N in atTop, (∑ j, cjGaussianProductWidth (s N j)) ≤ D) :
    Tendsto (fun N =>
      (Measure.pi (fun j => cjGaussianBetaPrimeCoupling δ (s N j)))
        {x | ∃ k ≤ n N, ε ≤
          |cjGaussianPairedProduct (fun j z => 1 + Real.sqrt (cjGaussianProductWidth (s N j)) * z.1) k x -
            cjGaussianPairedProduct (fun j z => Real.exp (Real.sqrt (cjGaussianProductWidth (s N j)) * z.2 -
              (δ+1/2) * cjGaussianProductWidth (s N j))) k x|})
      atTop (𝓝 0) := by
  let μ N j := cjGaussianBetaPrimeCoupling δ (s N j)
  let (N) (j) : IsProbabilityMeasure (μ N j) :=
    cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (hs N j)
  let d N j := cjGaussianProductWidth (s N j)
  let a N j := cjGaussianBetaPrimeVerticalFactor δ (s N j)
  let b N j := cjGaussianBrownianVerticalFactor (s N j)
  let c₁ N j := cjGaussianBetaPrimeVerticalMean δ (s N j)
  let c₂ N j := cjGaussianBrownianVerticalMean δ (s N j)
  let e N := cjGaussianRealRowSup (fun j => cjGaussianVerticalFactorError δ (s N j))
  let w N := cjGaussianRealRowSup (d N)
  let η N := (δ^2*D) * w N + 1/((N : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_cjGaussianRealRowSup_of_shape hMin (tendsto_cjGaussianVerticalFactorError hδ)
  have hw : Tendsto w atTop (𝓝 0) :=
    tendsto_cjGaussianRealRowSup_of_shape hMin tendsto_cjGaussianProductWidth
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hw.const_mul (δ^2*D)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hVar := eventually_cjGaussianShape_property hMin (eventually_cjGaussianVerticalFactor_variance_le hδ)
  have hLarge := eventually_cjGaussianShape_property hMin (eventually_gt_atTop (4 : ℝ))
  have hd N j : 0 < d N j := cjGaussianProductWidth_pos (hs N j)
  have h₁ N j : |c₁ N j| ≤ 1 := by
    have h := cjGaussianBetaPrimeVerticalMean_mem_Icc hδ (hs N j)
    exact (abs_of_nonneg h.1).trans_le h.2
  have h₂ N j : |c₂ N j| ≤ 1 := by
    have h := cjGaussianBrownianVerticalMean_mem_Icc hδ (hs N j)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hLim := tendsto_measure_cjGaussianPairedProduct_scaled_sub_max (μ := μ)
    a b (fun N j => measurable_cjGaussianBetaPrimeVerticalFactor _ _)
    (fun N j => measurable_cjGaussianBrownianVerticalFactor _)
    d c₁ c₂ e η he hη (A := 18) (D := D) (M := 1) (by norm_num) (by norm_num) hε ?_
  · apply hLim.congr
    intro N
    have hc₁ : (fun j v => c₁ N j * a N j v) =
        fun j z : _ => 1 + Real.sqrt (d N j) * z.1 := by
      funext j z
      exact cjGaussianBetaPrimeVerticalMean_mul_factor hδ (hs N j) z
    have hc₂ : (fun j v => c₂ N j * b N j v) =
        fun j z : _ => Real.exp (Real.sqrt (d N j) * z.2 - (δ+1/2) * d N j) := by
      funext j z
      exact cjGaussianBrownianVerticalMean_mul_factor δ (hs N j) z
    rw [hc₁, hc₂]
  filter_upwards [hClock, hLarge, hVar] with N hD' hL hV
  refine ⟨fun j => (hd N j).le, hD', cjGaussianRealRowSup_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sq_nonneg δ) hD) (cjGaussianRealRowSup_nonneg _))
      (one_div_pos.mpr (by positivity))
  · exact fun j => memLp_cjGaussianBetaPrimeVerticalFactor hδ (hL j)
  · exact fun j => memLp_cjGaussianBrownianVerticalFactor hδ (hs N j)
  · exact fun j => integral_cjGaussianBetaPrimeVerticalFactor hδ (hL j)
  · exact fun j => integral_cjGaussianBrownianVerticalFactor hδ (hs N j)
  · exact fun j => (hV j).1
  · exact fun j => (hV j).2
  · intro j
    apply (div_le_iff₀ (hd N j)).mp
    exact le_cjGaussianRealRowSup (fun j => cjGaussianVerticalFactorError δ (s N j)) j
  · exact fun k _ => abs_cjGaussianPrefixMultiplier_le_one (h₁ N) k
  · intro k _
    apply (abs_cjGaussianPrefixMultiplier_sub_le_sum (h₁ N) (h₂ N) k).trans
    calc
      (∑ j, |c₁ N j - c₂ N j|) ≤ ∑ j, δ^2 * (d N j)^2 :=
        Finset.sum_le_sum fun j _ => abs_cjGaussianVerticalMean_sub_le hδ (hs N j)
      _ ≤ ∑ j, (δ^2*w N) * d N j := by
        apply Finset.sum_le_sum
        intro j _
        rw [show δ^2 * (d N j)^2 = (δ^2 * d N j) * d N j by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_cjGaussianRealRowSup (d N) j) (sq_nonneg δ)) (hd N j).le
      _ = (δ^2*w N) * ∑ j, d N j := by rw [Finset.mul_sum]
      _ ≤ (δ^2*w N)*D := mul_le_mul_of_nonneg_left hD'
        (mul_nonneg (sq_nonneg δ) (cjGaussianRealRowSup_nonneg _))
      _ ≤ η N := by
        dsimp [η]
        have hPos : 0 ≤ (1 : ℝ) / ((N : ℝ)+1) := by positivity
        linarith [show δ^2 * w N * D = δ^2 * D * w N by ring]

end SineBetaMom

end
