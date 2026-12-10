module

public import CollisionNoncollision.ProperTransitionIndicators

/-! Exact positive-time quasi-continuous transition action, including
unbounded measurable L² tests. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

theorem ae_integral_properFormTransitionKernel_eq {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {f : Configuration → ℝ} (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      (∫ η, f η ∂properFormTransitionKernel hcl t θ) = formSemigroup μ t (hfLp.toLp f) θ := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | ht
  · subst t
    rw [properFormTransitionKernel_zero, formSemigroup_zero]
    filter_upwards [hfLp.coeFn_toLp] with θ hθ
    rw [Kernel.id_apply, integral_dirac, one_apply_eq_self]
    exact hθ.symm
  · filter_upwards [properFormTransitionKernel_ae_eq hcl ht, ae_integral_formTransitionKernel_eq hcl t hf hfLp]
      with θ hK hθ
    exact (congrArg (fun ν : Measure Configuration => ∫ η, f η ∂ν) hK).trans hθ

theorem measure_bind_properFormTransitionKernel_eq {μ : Law} (hcl : Closable μ) (t : ℝ≥0) :
    (μ : Measure Configuration).bind (properFormTransitionKernel hcl t) = (μ : Measure Configuration) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | ht
  · subst t
    rw [properFormTransitionKernel_zero]
    exact Measure.bind_dirac
  · rw [Measure.bind_congr_right (properFormTransitionKernel_ae_eq hcl ht)]
    exact measure_bind_formTransitionKernel_eq hcl t

private theorem quasiContinuous_integral_properFormTransitionKernel_simpleFunc {μ : Law}
    (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) (f : SimpleFunc Configuration ℝ) :
    QuasiContinuous μ (fun θ => ∫ η, f η ∂properFormTransitionKernel hcl t θ) := by
  let K := properFormTransitionKernel hcl t
  induction f using SimpleFunc.induction with
  | @const c A hA =>
    let f := SimpleFunc.piecewise A hA (SimpleFunc.const Configuration c) (SimpleFunc.const Configuration 0)
    have he : (fun θ => ∫ η, f η ∂K θ) = fun θ => c * (K θ A).toReal := by
      funext θ
      have h (η : Configuration) : f η = A.indicator (fun _ => c) η := by
        classical
        by_cases h : η ∈ A <;> simp [f, h]
      simp_rw [h]
      rw [integral_indicator_const c hA]
      exact mul_comm _ _
    change QuasiContinuous μ (fun θ => ∫ η, f η ∂K θ)
    rw [he]
    exact (quasiContinuous_properFormTransitionKernel_apply hcl ht hA).comp_continuous
      (continuous_const.mul continuous_id)
  | @add f g _ hF hG =>
    have he : (fun θ => ∫ η, (f + g) η ∂K θ) =
        (fun θ => ∫ η, f η ∂K θ) + (fun θ => ∫ η, g η ∂K θ) := by
      funext θ
      exact integral_add (integrable_simpleFunc (K θ) f) (integrable_simpleFunc (K θ) g)
    rw [he]
    exact hF.add hcl hG

private def transitionApproximation {f : Configuration → ℝ} (hf : Measurable f) (n : ℕ) :
    SimpleFunc Configuration ℝ :=
  SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp) n

set_option maxHeartbeats 800000 in
private theorem exists_strictMono_qe_integral_approximation_tendsto {μ : Law}
    (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => ∫ η, transitionApproximation hf (ns n) η ∂properFormTransitionKernel hcl t θ)
        atTop (𝓝 (formSemigroupBorelVersion hcl ht (hfLp.toLp f) θ))) := by
  let u := transitionApproximation hf
  let v (n : ℕ) := (simpleFunc_memLp μ (u n)).toLp (u n)
  have hu : Tendsto v atTop (𝓝 (hfLp.toLp f)) :=
    SimpleFunc.tendsto_approxOn_range_Lp (by decide : (2 : ℝ≥0∞) ≠ ⊤) hf hfLp
  exact exists_strictMono_qe_formSemigroup_version_tendsto hcl ht hu
    (g := fun n θ => ∫ η, u n η ∂properFormTransitionKernel hcl t θ)
    (g' := formSemigroupBorelVersion hcl ht (hfLp.toLp f))
    (fun n => ae_integral_properFormTransitionKernel_eq hcl t (u n).measurable (simpleFunc_memLp μ (u n)))
    (formSemigroupBorelVersion_spec hcl ht _).2.1
    (fun n => quasiContinuous_integral_properFormTransitionKernel_simpleFunc hcl ht (u n))
    (formSemigroupBorelVersion_spec hcl ht _).2.2

theorem quasiEverywhere_integrable_properFormTransitionKernel {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {f : Configuration → ℝ} (hf : Measurable f)
    (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    QuasiEverywhere μ (fun θ => Integrable f (properFormTransitionKernel hcl t θ)) := by
  let p (η : Configuration) := ‖f η‖
  have hp : Measurable p := hf.norm
  have hpLp : MemLp p 2 (μ : Measure Configuration) := hfLp.norm
  obtain ⟨ns, hns, h⟩ := exists_strictMono_qe_integral_approximation_tendsto hcl ht hp hpLp
  refine h.mono fun θ hθ => ?_
  let ν := properFormTransitionKernel hcl t θ
  let u (n : ℕ) := transitionApproximation hp (ns n)
  have hu (n : ℕ) (η : Configuration) : 0 ≤ u n η :=
    SimpleFunc.approxOn_range_nonneg (fun η => norm_nonneg (f η)) (hfm := hp) (ns n) η
  have hpoint (η : Configuration) : Tendsto (fun n => u n η) atTop (𝓝 (p η)) :=
    (SimpleFunc.tendsto_approxOn hp (by simp) (subset_closure (Or.inl (mem_range_self η)))).comp hns.tendsto_atTop
  have he : (fun η => liminf (fun n => ENNReal.ofReal (u n η)) atTop) = fun η => ENNReal.ofReal (p η) := by
    funext η
    exact (ENNReal.tendsto_ofReal (hpoint η)).liminf_eq
  have hb := lintegral_liminf_le (μ := ν) (u := (atTop : Filter ℕ))
    (fun n => (u n).measurable.ennreal_ofReal)
  have heq (n : ℕ) : (∫⁻ η, ENNReal.ofReal (u n η) ∂ν) = ENNReal.ofReal (∫ η, u n η ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_simpleFunc ν (u n)) (Eventually.of_forall (hu n))).symm
  rw [he] at hb
  simp_rw [heq] at hb
  have ht := (ENNReal.tendsto_ofReal hθ).liminf_eq
  have hfint : (∫⁻ η, ENNReal.ofReal (p η) ∂ν) < ⊤ :=
    lt_of_le_of_lt (hb.trans_eq ht) ENNReal.ofReal_lt_top
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rwa [hasFiniteIntegral_iff_enorm, show (fun η => ‖f η‖ₑ) = fun η => ENNReal.ofReal (p η) from
    funext fun η => (ofReal_norm (f η)).symm]

/-- Every positive-time transition of a measurable L² observable is
quasi-continuous on the original capacity nests. -/
theorem quasiContinuous_integral_properFormTransitionKernel {μ : Law}
    (hcl : Closable μ) {t : ℝ≥0} (ht : 0 < t) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    QuasiContinuous μ (fun θ => ∫ η, f η ∂properFormTransitionKernel hcl t θ) := by
  obtain ⟨ns, hns, h⟩ := exists_strictMono_qe_integral_approximation_tendsto hcl ht hf hfLp
  refine (formSemigroupBorelVersion_spec hcl ht (hfLp.toLp f)).2.2.congr_quasiEverywhere hcl
    ((QuasiEverywhere.and hcl h (quasiEverywhere_integrable_properFormTransitionKernel hcl ht hf hfLp)).mono ?_)
  rintro θ ⟨hθ, hI⟩
  let ν := properFormTransitionKernel hcl t θ
  let u := transitionApproximation hf
  have hdom := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun n => (u n : Configuration → ℝ))
    (f := f) (fun η => ‖f η‖ + ‖f η‖)
    (fun n => (u n).measurable.aestronglyMeasurable) (hI.norm.add hI.norm)
    (fun n => Eventually.of_forall fun η => SimpleFunc.norm_approxOn_zero_le hf (by simp) η n)
    (Eventually.of_forall fun η => SimpleFunc.tendsto_approxOn hf (by simp)
      (subset_closure (Or.inl (mem_range_self η))))
  exact tendsto_nhds_unique hθ (hdom.comp hns.tendsto_atTop)

end

end CollisionNoncollision

end
