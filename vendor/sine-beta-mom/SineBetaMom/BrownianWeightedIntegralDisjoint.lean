module

public import SineBetaMom.BrownianWeightedIntegralBlocks
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory

namespace SineBetaMom

/-- An arbitrary finite collection of Brownian increments is jointly Gaussian.
Its intervals need not come from a single time mesh. -/
theorem hasGaussianLaw_brownianIncrementFamily {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (a b : ι → ℝ≥0) :
    HasGaussianLaw (fun ω i => B (b i) ω - B (a i) ω) μ := by
  classical
  let T := Finset.univ.image a ∪ Finset.univ.image b
  let sa (i : ι) : T := ⟨a i, Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem a (Finset.mem_univ _)))⟩
  let sb (i : ι) : T := ⟨b i, Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem b (Finset.mem_univ _)))⟩
  let L : (T → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) (sb i) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) (sa i)
  refine (HasGaussianLaw.map_of_measurable L (hB.isGaussianProcess.hasGaussianLaw T)
    L.continuous.measurable).congr (Eventually.of_forall fun ω => ?_)
  funext i
  rfl

/-- A finite collection of Brownian increments on disjoint time intervals
is independent, permitting touching endpoints and intervals of length zero. -/
theorem iIndepFun_brownianDisjointIncrements {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {a b : ι → ℝ≥0} (hab : ∀ i, a i ≤ b i)
    (hDisjoint : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i ω => B (b i) ω - B (a i) ω) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  apply (hasGaussianLaw_brownianIncrementFamily hB a b).iIndepFun_of_covariance_eq_zero
  let X (i : ι) (ω : Ω) := B (b i) ω - B (a i) ω
  have hCov {i j : ι} (hij : b i ≤ a j) : covariance (X i) (X j) μ = 0 := by
    change covariance (fun ω => B (b i) ω - B (a i) ω)
      (fun ω => B (b j) ω - B (a j) ω) μ = 0
    rw [covariance_fun_sub_fun_sub]
    · simp_rw [hB.covariance_fun_eval]
      have h₁ : b i ≤ b j := hij.trans (hab j)
      have h₂ : a i ≤ a j := (hab i).trans hij
      have h₃ : a i ≤ b j := h₂.trans (hab j)
      rw [min_eq_left h₁, min_eq_left hij, min_eq_left h₃, min_eq_left h₂]
      ring
    all_goals exact (hB.hasLaw_eval _).memLp (memLp_id_gaussianReal 2)
  intro i j hij
  rcases hDisjoint i j hij with h | h
  · exact hCov h
  · rw [covariance_comm]
    exact hCov h

/-- Weighted sums over disjoint groups of disjoint Brownian increments have
the product Gaussian law with the corresponding block variance clocks. -/
theorem hasLaw_brownianDisjointWeightedBlockSums {Ω ι J : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype J] [DecidableEq J] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) {a b : ι → ℝ≥0} (hab : ∀ i, a i ≤ b i)
    (hDisjoint : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (g : ι → ℝ) (block : ι → J) :
    HasLaw (fun ω j => ∑ i : {i // block i = j}, g i.val * (B (b i.val) ω - B (a i.val) ω))
      (Measure.pi fun j => gaussianReal 0 (∑ i : {i // block i = j},
        NNReal.mk ((g i.val)^2) (sq_nonneg _) * nndist (b i.val : ℝ) (a i.val : ℝ))) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hInd := iIndepFun_brownianDisjointIncrements hB hab hDisjoint
  have hWeighted : iIndepFun (fun i ω => g i * (B (b i) ω - B (a i) ω)) μ :=
    hInd.comp (fun i x => g i * x) (fun _ => by fun_prop)
  exact hasLaw_blockSums_centeredGaussian hWeighted
    (fun i => by simpa only [mul_zero, Pi.sub_apply] using
      gaussianReal_const_mul (hB.hasLaw_sub (b i) (a i)) (g i)) block

end SineBetaMom

end
