module

public import CollisionNoncollision.TransitionKernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Stationarity and the full L² action of the configuration transition
kernels. These assertions use actual Borel functions and Bochner integrals. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem integral_formSemigroup_eq (μ : Law) (t : ℝ≥0) (f : ConfigurationL2 μ) :
    (∫ θ, formSemigroup μ t f θ ∂(μ : Measure Configuration)) =
      ∫ θ, f θ ∂(μ : Measure Configuration) := by
  let h := configurationIndicator μ MeasurableSet.univ
  have hT (v : ConfigurationL2 μ) :
      ⟪h, v⟫ = ∫ θ, v θ ∂(μ : Measure Configuration) := by
    change ⟪indicatorConstLp 2 .univ (measure_ne_top (μ : Measure Configuration) univ) (1 : ℝ), v⟫ = _
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  have he : formSemigroup μ t h = h := by
    dsimp only [h]
    rw [configurationIndicator_univ, formSemigroup_constant]
  exact (hT _).symm.trans ((by
    have hs := (formSemigroup_isSymmetric μ t h f).symm
    change ⟪h, formSemigroup μ t f⟫ = ⟪formSemigroup μ t h, f⟫ at hs
    rwa [he] at hs : ⟪h, formSemigroup μ t f⟫ = ⟪h, f⟫).trans (hT f))

theorem measure_bind_formTransitionKernel_eq {μ : Law} (hcl : Closable μ) (t : ℝ≥0) :
    (μ : Measure Configuration).bind (formTransitionKernel μ t) = (μ : Measure Configuration) := by
  let K := formTransitionKernel μ t
  ext A hA
  rw [Measure.bind_apply hA K.aemeasurable]
  have hM : Measurable (fun θ => K θ A) := K.measurable_coe hA
  have hμT : (∫⁻ θ, K θ A ∂(μ : Measure Configuration)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (fun θ => prob_le_one)) ?_)
    simp
  apply (ENNReal.toReal_eq_toReal_iff' hμT (measure_ne_top _ _)).mp
  rw [← integral_toReal hM.aemeasurable (Eventually.of_forall fun θ => measure_lt_top (K θ) A)]
  calc
    _ = ∫ θ, formSemigroup μ t (configurationIndicator μ hA) θ ∂(μ : Measure Configuration) :=
      integral_congr_ae (ae_formTransitionKernel_apply hcl t hA)
    _ = ∫ θ, configurationIndicator μ hA θ ∂(μ : Measure Configuration) := integral_formSemigroup_eq μ t _
    _ = _ := (integral_congr_ae (configurationIndicator_coeFn μ hA)).trans (by
      change (∫ θ, A.indicator (1 : Configuration → ℝ) θ ∂(μ : Measure Configuration)) = _
      rw [integral_indicator_one hA]
      rfl)

theorem simpleFunc_memLp (μ : Law) (f : SimpleFunc Configuration ℝ) :
    MemLp f 2 (μ : Measure Configuration) := by
  obtain ⟨M, hM⟩ := f.finite_range.isBounded.exists_norm_le
  exact MemLp.of_bound f.measurable.aestronglyMeasurable M (Eventually.of_forall fun θ => hM _ (mem_range_self θ))

theorem integrable_simpleFunc (ν : Measure Configuration) [IsFiniteMeasure ν]
    (f : SimpleFunc Configuration ℝ) : Integrable f ν := by
  obtain ⟨M, hM⟩ := f.finite_range.isBounded.exists_norm_le
  exact Integrable.of_bound f.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun θ => hM _ (mem_range_self θ))

private theorem ae_integral_formTransitionKernel_simpleFunc {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    (f : SimpleFunc Configuration ℝ) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      (∫ η, f η ∂formTransitionKernel μ t θ) = formSemigroup μ t ((simpleFunc_memLp μ f).toLp f) θ := by
  let K := formTransitionKernel μ t
  let T := formSemigroup μ t
  induction f using SimpleFunc.induction with
  | @const c A hA =>
    let f := SimpleFunc.piecewise A hA (SimpleFunc.const Configuration c) (SimpleFunc.const Configuration 0)
    have he (η : Configuration) : f η = A.indicator (fun _ => c) η := by
      classical
      by_cases h : η ∈ A <;> simp [f, h]
    have hClass : (simpleFunc_memLp μ f).toLp f = c • configurationIndicator μ hA := by
      apply Lp.ext
      filter_upwards [(simpleFunc_memLp μ f).coeFn_toLp, Lp.coeFn_smul c (configurationIndicator μ hA),
        configurationIndicator_coeFn μ hA] with θ hθ hs h₁
      rw [hθ, hs, Pi.smul_apply, h₁, he]
      classical
      by_cases h : θ ∈ A <;> simp [h]
    change ∀ᵐ θ ∂(μ : Measure Configuration), (∫ η, f η ∂K θ) =
      T ((simpleFunc_memLp μ f).toLp f) θ
    rw [hClass, map_smul]
    filter_upwards [ae_formTransitionKernel_apply hcl t hA,
      Lp.coeFn_smul c (T (configurationIndicator μ hA))] with θ hθ hs
    simp_rw [he]
    rw [integral_indicator_const c hA, hs, Pi.smul_apply, ← hθ]
    exact mul_comm _ _
  | @add hf hg _ ihf ihg =>
    have hClass : (simpleFunc_memLp μ (hf + hg)).toLp (hf + hg) =
        (simpleFunc_memLp μ hf).toLp hf + (simpleFunc_memLp μ hg).toLp hg := by
      exact (simpleFunc_memLp μ hf).toLp_add (simpleFunc_memLp μ hg)
    rw [hClass, map_add]
    filter_upwards [ihf, ihg, Lp.coeFn_add (T ((simpleFunc_memLp μ hf).toLp hf))
      (T ((simpleFunc_memLp μ hg).toLp hg))] with θ hθ hθ' hs
    change (∫ η, hf η + hg η ∂K θ) = _
    rw [integral_add (integrable_simpleFunc (K θ) hf) (integrable_simpleFunc (K θ) hg),
      hs, Pi.add_apply, hθ, hθ']

/-- The kernel acts as the exact form semigroup on every measurable L²
observable, with the usual almost-everywhere equality at this stage. -/
theorem ae_integral_formTransitionKernel_eq {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {f : Configuration → ℝ} (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      (∫ η, f η ∂formTransitionKernel μ t θ) = formSemigroup μ t (hfLp.toLp f) θ := by
  let K := formTransitionKernel μ t
  let u (n : ℕ) := SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp) n
  let v (n : ℕ) := (simpleFunc_memLp μ (u n)).toLp (u n)
  have hu : Tendsto v atTop (𝓝 (hfLp.toLp f)) :=
    SimpleFunc.tendsto_approxOn_range_Lp (by decide : (2 : ℝ≥0∞) ≠ ⊤) hf hfLp
  have h := ((formSemigroup μ t).continuous.tendsto _).comp hu
  obtain ⟨ns, hns, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have hfInt : Integrable f (μ : Measure Configuration) :=
    hfLp.integrable fact_one_le_two_ennreal.elim
  have hstation := measure_bind_formTransitionKernel_eq hcl t
  have hIntcomp : Integrable f ((μ : Measure Configuration).bind K) := by
    rwa [hstation]
  have hInt := Measure.ae_integrable_of_integrable_comp hIntcomp
  have hEq := ae_all_iff.mpr (fun n => ae_integral_formTransitionKernel_simpleFunc hcl t (u n))
  filter_upwards [hpoint, hInt, hEq] with θ hθ hθI hθE
  have hdom := tendsto_integral_of_dominated_convergence (μ := K θ) (F := fun n => (u n : Configuration → ℝ))
    (f := f) (fun η => ‖f η‖ + ‖f η‖)
    (fun n => (u n).measurable.aestronglyMeasurable) (hθI.norm.add hθI.norm)
    (fun n => Eventually.of_forall fun η => SimpleFunc.norm_approxOn_zero_le hf (by simp) η n)
    (Eventually.of_forall fun η => SimpleFunc.tendsto_approxOn hf (by simp)
      (subset_closure (Or.inl (mem_range_self η))))
  exact tendsto_nhds_unique (hdom.comp hns.tendsto_atTop) (hθ.congr fun n => (hθE (ns n)).symm)

end

end CollisionNoncollision

end
