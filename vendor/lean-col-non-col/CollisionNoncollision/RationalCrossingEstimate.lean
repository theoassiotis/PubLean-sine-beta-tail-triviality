module

public import CollisionNoncollision.LocalSemigroupEstimate
public import CollisionNoncollision.RationalStationaryProducts
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Stationary adjacent observations in separated core regions have
probability smaller than first order in the time mesh. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

noncomputable section

theorem mixed_rational_crossing_le {μ : Law} (hcl : Closable μ)
    {K : ℚ≥0 → Kernel Configuration Configuration} [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r)
    (hK : ∀ q : ℚ≥0, K q =ᵐ[(μ : Measure Configuration)] properFormTransitionKernel hcl (rationalNNReal q))
    (r : ℚ≥0) {s : ℚ≥0} (hs : 0 < s)
    {U V : Set Configuration} (hU : MeasurableSet U) (hV : MeasurableSet V)
    {f g : Configuration → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ θ, f θ ∈ Icc (0 : ℝ) 1) (hg01 : ∀ θ, g θ ∈ Icc (0 : ℝ) 1)
    (hfLp : MemLp f 2 (μ : Measure Configuration)) (hgLp : MemLp g 2 (μ : Measure Configuration))
    (hfU : ∀ θ ∈ U, f θ = 1) (hgV : ∀ θ ∈ V, g θ = 1) :
    ((μ : Measure Configuration).bind (rationalMarkovKernel K hCK))
        {ω | ω r ∈ U ∧ ω (r + s) ∈ V} ≤
      ENNReal.ofReal ⟪hfLp.toLp f, formSemigroup μ (rationalNNReal s) (hgLp.toLp g)⟫ := by
  let A : Set (ℚ≥0 → Configuration) := {ω | ω r ∈ U ∧ ω (r + s) ∈ V}
  let M := (μ : Measure Configuration).bind (rationalMarkovKernel K hCK)
  have hA : MeasurableSet A := (measurable_pi_apply r hU).inter (measurable_pi_apply (r + s) hV)
  let I (y : Configuration) := ∫ z, g z ∂K s y
  have hI : Measurable I := (hg.stronglyMeasurable.integral_kernel (κ := K s)).measurable
  have hgI (y : Configuration) : Integrable g (K s y) := by
    apply Integrable.of_bound hg.aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hg01 z).1]; exact (hg01 z).2
  have hIB (y : Configuration) : I y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun z => (hg01 z).1), ?_⟩
    exact (integral_mono (hgI y) (integrable_const 1) fun z => (hg01 z).2).trans_eq (by simp)
  have hFI : Integrable (fun y => f y * I y) (μ : Measure Configuration) := by
    apply Integrable.of_bound (hf.mul hI).aestronglyMeasurable 1
    exact Eventually.of_forall fun y => by
      change ‖f y * I y‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf01 y).1 (hIB y).1)]
      exact (mul_le_mul_of_nonneg_right (hf01 y).2 (hIB y).1).trans (by simpa using (hIB y).2)
  have hInner :
      ⟪hfLp.toLp f, formSemigroup μ (rationalNNReal s) (hgLp.toLp g)⟫ = ∫ y, f y * I y ∂(μ : Measure Configuration) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfLp.coeFn_toLp, hK s,
      ae_integral_properFormTransitionKernel_eq hcl (rationalNNReal s) hg hgLp] with y h₁ h₂ h₃
    rw [RCLike.inner_apply, conj_trivial, h₁, ← h₃, ← h₂, mul_comm]
  rw [hInner, ofReal_integral_eq_lintegral_ofReal hFI
    (Eventually.of_forall fun y => mul_nonneg (hf01 y).1 (hIB y).1)]
  calc
    M A = ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂M := by simp [lintegral_indicator hA]
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f (ω r)) * ENNReal.ofReal (g (ω (r + s))) ∂M := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ A
      · rcases hω with ⟨h₁, h₂⟩
        have h : ω ∈ A := ⟨h₁, h₂⟩
        change A.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
          ENNReal.ofReal (f (ω r)) * ENNReal.ofReal (g (ω (r + s)))
        rw [indicator_of_mem h, hfU _ h₁, hgV _ h₂, ENNReal.ofReal_one, one_mul]
      · simp [indicator_of_notMem hω]
    _ = ∫⁻ y, ENNReal.ofReal (f y) * (∫⁻ z, ENNReal.ofReal (g z) ∂K s y) ∂(μ : Measure Configuration) :=
      lintegral_mixed_rationalMarkovKernel_two_times hCK (measure_bind_rationalKernel_eq hcl hK)
        r hs hf.ennreal_ofReal hg.ennreal_ofReal
    _ = ∫⁻ y, ENNReal.ofReal (f y * I y) ∂(μ : Measure Configuration) := by
      apply lintegral_congr
      intro y
      rw [← ofReal_integral_eq_lintegral_ofReal (hgI y) (Eventually.of_forall fun z => (hg01 z).1),
        ENNReal.ofReal_mul (hf01 y).1]

end

end CollisionNoncollision

end
