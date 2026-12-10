module

public import SineBetaMom.BrownianNoiseExistenceScalar
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SineBetaMom

/-- A finite sum of independent real centered Gaussian variables has the
centered Gaussian law with the sum of their variance parameters. -/
theorem hasLaw_sum_centeredGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hInd : iIndepFun X μ) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) μ) :
    HasLaw (fun ω => ∑ i, X i ω) (gaussianReal 0 (∑ i, v i)) μ := by
  have hM : AEMeasurable (fun ω => ∑ i, X i ω) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hLaw i).aemeasurable
  refine ⟨hM, ?_⟩
  let : IsProbabilityMeasure (μ.map (fun ω => ∑ i, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hM).2 inferInstance
  apply Measure.ext_of_charFun
  rw [iIndepFun.charFun_map_fun_sum_eq_prod (fun i => (hLaw i).aemeasurable) hInd]
  funext u
  simp only [Finset.prod_apply, fun i => (hLaw i).map_eq, charFun_gaussianReal,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_mul]

/-- The Brownian left-point sum with deterministic weights on a finite
array of times. The weights are indexed by the successive intervals. -/
def brownianWeightedSum {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {n : ℕ}
    (t : Fin (n+1) → ℝ≥0) (g : Fin n → ℝ) (ω : Ω) : ℝ :=
  ∑ i, g i * (B (t i.succ) ω - B (t i.castSucc) ω)

/-- The variance of the deterministic weighted Brownian sum for a
nondecreasing time array. -/
noncomputable def brownianWeightedVariance {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (g : Fin n → ℝ) : ℝ≥0 :=
  ∑ i, (NNReal.mk ((g i)^2) (sq_nonneg _)) * (t i.succ - t i.castSucc)

theorem coe_brownianWeightedVariance {n : ℕ} {t : Fin (n+1) → ℝ≥0}
    (ht : Monotone t) (g : Fin n → ℝ) :
    (brownianWeightedVariance t g : ℝ) =
      ∑ i, (g i)^2 * ((t i.succ : ℝ) - (t i.castSucc : ℝ)) := by
  simp only [brownianWeightedVariance, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ i))]

/-- The weighted increments of a Brownian row remain independent, and each
centered Gaussian variance is the interval length times the squared weight. -/
theorem brownianWeightedIncrements_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : Monotone t) (g : Fin n → ℝ) :
    iIndepFun (fun (i : Fin n) ω => g i * (B (t i.succ) ω - B (t i.castSucc) ω)) μ ∧
      ∀ i : Fin n, HasLaw (fun ω => g i * (B (t i.succ) ω - B (t i.castSucc) ω))
        (gaussianReal 0 ((NNReal.mk ((g i)^2) (sq_nonneg _)) * (t i.succ - t i.castSucc))) μ := by
  let X (i : Fin n) (ω : Ω) := B (t i.succ) ω - B (t i.castSucc) ω
  have hInd : iIndepFun X μ := hB.hasIndepIncrements n t ht
  refine ⟨hInd.comp (fun i x => g i * x) (fun _ => by fun_prop), fun i => ?_⟩
  have hLaw : HasLaw (X i) (gaussianReal 0 (t i.succ - t i.castSucc)) μ := by
    have hi := ht (Fin.castSucc_le_succ i)
    have hd : nndist (t i.succ : ℝ) (t i.castSucc : ℝ) = t i.succ - t i.castSucc := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hi]
      change dist (t i.succ : ℝ) (t i.castSucc : ℝ) = _
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hi))]
    rw [← hd]
    exact hB.hasLaw_sub (t i.succ) (t i.castSucc)
  simpa only [mul_zero, X] using gaussianReal_const_mul hLaw (g i)

/-- Exact Gaussian law for every nondecreasing deterministic time array
and each choice of real weights, including repeated times and empty arrays. -/
theorem hasLaw_brownianWeightedSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {n : ℕ} {t : Fin (n+1) → ℝ≥0} (ht : Monotone t) (g : Fin n → ℝ) :
    HasLaw (brownianWeightedSum B t g) (gaussianReal 0 (brownianWeightedVariance t g)) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hInd, hLaw⟩ := brownianWeightedIncrements_law hB ht g
  exact hasLaw_sum_centeredGaussian hInd hLaw

end SineBetaMom

end
