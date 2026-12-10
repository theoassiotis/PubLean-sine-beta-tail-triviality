module

public import SineBetaMom.BrownianAdaptedIntegralAdditivity
public import SineBetaMom.BrownianAdaptedIntegralPrefixLimit

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

theorem brownianAdaptedIntegral_bounded_mul_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H X : Ω → ℝ} (hH : Measurable H) {K : ℝ}
    (hBound : ∀ ω, |H ω| ≤ K) (hX : MemLp X 2 μ) :
    MemLp (H*X) 2 μ := by
  apply hX.of_le_mul (hH.aestronglyMeasurable.mul hX.aestronglyMeasurable)
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hBound ω) (abs_nonneg (X ω))

theorem tendsto_eLpNorm_brownianAdaptedIntegral_bounded_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H I : Ω → ℝ} (hH : Measurable H) {K : ℝ} (hBound : ∀ ω, |H ω| ≤ K)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ) (hI : MemLp I 2 μ)
    (hT : Tendsto (fun n ↦ eLpNorm (X n-I) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (H*X n-H*I) 2 μ) atTop (𝓝 0) := by
  have hbound (n : ℕ) : eLpNorm (H*X n-H*I) 2 μ ≤
      ENNReal.ofReal K * eLpNorm (X n-I) 2 μ := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hH.aestronglyMeasurable.mul (hX n).aestronglyMeasurable).sub
        (hH.aestronglyMeasurable.mul hI.aestronglyMeasurable))
    exact Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound ω) (abs_nonneg _)
  have hKT := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hT (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hKT) (fun _ ↦ bot_le) hbound

theorem tendsto_eLpNorm_brownianAdaptedIntegral_sum_range
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℝ)
    (hX : ∀ i n, MemLp (X i n) 2 μ) (hI : ∀ i, MemLp (I i) 2 μ)
    (hT : ∀ i, Tendsto (fun n ↦ eLpNorm (X i n-I i) 2 μ) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ eLpNorm
      ((fun ω ↦ ∑ i ∈ Finset.range k, X i n ω) - (fun ω ↦ ∑ i ∈ Finset.range k, I i ω)) 2 μ)
      atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let U (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, X i n ω
    let J (ω : Ω) := ∑ i ∈ Finset.range k, I i ω
    have hU (n : ℕ) : MemLp (U n) 2 μ := memLp_finsetSum _ (fun i _ ↦ hX i n)
    have hJ : MemLp J 2 μ := memLp_finsetSum _ (fun i _ ↦ hI i)
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU J hJ).mpr ih
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (X k) (hX k) (I k) (hI k)).mpr (hT k)
    have hsum : Tendsto (fun n ↦ ((hU n).add (hX k n)).toLp (U n+X k n)) atTop
        (𝓝 ((hJ.add (hI k)).toLp (J+I k))) := by
      convert h1.add h2 using 1
      · funext n
        exact (hU n).toLp_add (hX k n)
      · rw [hJ.toLp_add (hI k)]
    have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ U n+X k n)
      (fun n ↦ (hU n).add (hX k n)) (J+I k) (hJ.add (hI k))).mp hsum
    convert hnorm using 1
    funext n
    congr 1
    funext ω
    simp only [Finset.sum_range_succ, U, J, Pi.sub_apply, Pi.add_apply]

theorem tendsto_eLpNorm_brownianAdaptedIntegral_finset_sum
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ι → ℕ → Ω → ℝ) (I : ι → Ω → ℝ)
    (hX : ∀ i n, MemLp (X i n) 2 μ) (hI : ∀ i, MemLp (I i) 2 μ)
    (hT : ∀ i, Tendsto (fun n ↦ eLpNorm (X i n-I i) 2 μ) atTop (𝓝 0)) (s : Finset ι) :
    Tendsto (fun n ↦ eLpNorm
      ((fun ω ↦ ∑ i ∈ s, X i n ω) - (fun ω ↦ ∑ i ∈ s, I i ω)) 2 μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    let U (n : ℕ) (ω : Ω) := ∑ j ∈ s, X j n ω
    let J (ω : Ω) := ∑ j ∈ s, I j ω
    have hU (n : ℕ) : MemLp (U n) 2 μ := memLp_finsetSum _ (fun j _ ↦ hX j n)
    have hJ : MemLp J 2 μ := memLp_finsetSum _ (fun j _ ↦ hI j)
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU J hJ).mpr ih
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (X i) (hX i) (I i) (hI i)).mpr (hT i)
    have hsum : Tendsto (fun n ↦ ((hX i n).add (hU n)).toLp (X i n+U n)) atTop
        (𝓝 (((hI i).add hJ).toLp (I i+J))) := by
      convert h2.add h1 using 1
      · funext n
        exact (hX i n).toLp_add (hU n)
      · rw [(hI i).toLp_add hJ]
    have hnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ X i n+U n)
      (fun n ↦ (hX i n).add (hU n)) (I i+J) ((hI i).add hJ)).mp hsum
    convert hnorm using 1
    funext n
    congr 1
    funext ω
    simp only [Finset.sum_insert hi, U, J, Pi.sub_apply, Pi.add_apply]

end SineBetaMom

end
