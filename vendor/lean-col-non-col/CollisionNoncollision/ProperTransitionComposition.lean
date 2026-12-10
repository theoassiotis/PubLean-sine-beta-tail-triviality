module

public import CollisionNoncollision.ProperTransitionAction
public import Mathlib.Probability.Kernel.Composition.Comp

/-! Chapman–Kolmogorov and null-set avoidance on the exact capacity scale. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

noncomputable section

theorem ae_properFormTransitionKernel_apply {μ : Law} (hcl : Closable μ) (t : ℝ≥0)
    {A : Set Configuration} (hA : MeasurableSet A) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ((properFormTransitionKernel hcl t θ) A).toReal =
      formSemigroup μ t (configurationIndicator μ hA) θ := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with h0 | ht
  · subst t
    rw [properFormTransitionKernel_zero, formSemigroup_zero]
    filter_upwards [configurationIndicator_coeFn μ hA] with θ hθ
    rw [Kernel.id_apply, one_apply_eq_self, hθ, Measure.dirac_apply' _ hA]
    classical
    by_cases h : θ ∈ A <;> simp [h]
  · filter_upwards [properFormTransitionKernel_ae_eq hcl ht, ae_formTransitionKernel_apply hcl t hA]
      with θ hEq h
    exact (congrArg (fun ν : Measure Configuration => (ν A).toReal) hEq).trans h

private theorem toReal_comp_properFormTransitionKernel_apply {μ : Law} (hcl : Closable μ) (s t : ℝ≥0)
    (θ : Configuration) {A : Set Configuration} (hA : MeasurableSet A) :
    (((properFormTransitionKernel hcl t ∘ₖ properFormTransitionKernel hcl s) θ) A).toReal =
      ∫ η, (properFormTransitionKernel hcl t η A).toReal ∂properFormTransitionKernel hcl s θ := by
  rw [Kernel.comp_apply' _ _ _ hA]
  exact (integral_toReal ((properFormTransitionKernel hcl t).measurable_coe hA).aemeasurable
    (Eventually.of_forall fun η => measure_lt_top _ _)).symm

/-- At any fixed time pair, the original semigroup law holds for the
quasi-continuous representatives outside a capacity-zero set. -/
theorem quasiEverywhere_properFormTransitionKernel_add_apply {μ : Law} (hcl : Closable μ)
    (s t : ℝ≥0) {A : Set Configuration} (hA : MeasurableSet A) :
    QuasiEverywhere μ (fun θ => (properFormTransitionKernel hcl (s + t) θ) A =
      (properFormTransitionKernel hcl t ∘ₖ properFormTransitionKernel hcl s) θ A) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from zero_le) with h0 | hs
  · subst s
    simp [properFormTransitionKernel_zero, QuasiEverywhere]
  let K := properFormTransitionKernel hcl
  let V := configurationIndicator μ hA
  let g (η : Configuration) := (K t η A).toReal
  have hg : Measurable g := ((K t).measurable_coe hA).ennreal_toReal
  have hgLp : MemLp g 2 (μ : Measure Configuration) := by
    apply MemLp.of_bound hg.aestronglyMeasurable 1
    exact Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (show K t θ A ≤ 1 from prob_le_one))
  have hgClass : hgLp.toLp g = formSemigroup μ t V :=
    Lp.ext (hgLp.coeFn_toLp.trans (ae_properFormTransitionKernel_apply hcl t hA))
  have h₁ := ae_integral_properFormTransitionKernel_eq hcl s hg hgLp
  rw [hgClass, ← show formSemigroup μ (s + t) V = formSemigroup μ s (formSemigroup μ t V) from
    congrArg (fun L : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ => L V) (formSemigroup_add μ s t)] at h₁
  have hAE : (fun θ => (K (s + t) θ A).toReal) =ᵐ[(μ : Measure Configuration)]
      fun θ => ∫ η, g η ∂K s θ := by
    filter_upwards [ae_properFormTransitionKernel_apply hcl (s + t) hA, h₁] with θ ha hb
    exact ha.trans hb.symm
  have hRight := quasiContinuous_integral_properFormTransitionKernel hcl hs hg hgLp
  have hst : 0 < s + t := hs.trans_le (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ t from zero_le))
  have hLeft := quasiContinuous_properFormTransitionKernel_apply hcl hst hA
  refine (hLeft.quasiEverywhere_eq_of_ae_eq hcl hRight hAE).mono fun θ hθ => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hθ.trans (toReal_comp_properFormTransitionKernel_apply hcl s t θ hA).symm

theorem measure_eq_of_coordinateHalfLine {ν ρ : Measure Configuration}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : ∀ q : ℚ, ν (coordinateHalfLine q) = ρ (coordinateHalfLine q)) : ν = ρ := by
  let e := embeddingReal Configuration
  have he := measurableEmbedding_embeddingReal Configuration
  apply he.map_injective
  have hν : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  have hρ : IsProbabilityMeasure (ρ.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ (by simp)
  intro B hB
  obtain ⟨q, hq⟩ := mem_iUnion.mp hB
  rw [mem_singleton_iff] at hq
  subst B
  rw [Measure.map_apply he.measurable measurableSet_Iic, Measure.map_apply he.measurable measurableSet_Iic]
  exact h q

theorem quasiEverywhere_properFormTransitionKernel_add {μ : Law} (hcl : Closable μ) (s t : ℝ≥0) :
    QuasiEverywhere μ (fun θ => properFormTransitionKernel hcl (s + t) θ =
      (properFormTransitionKernel hcl t ∘ₖ properFormTransitionKernel hcl s) θ) := by
  exact (QuasiEverywhere.forall_countable hcl (fun q : ℚ =>
    quasiEverywhere_properFormTransitionKernel_add_apply hcl s t (measurableSet_coordinateHalfLine q))).mono
    fun _ h => measure_eq_of_coordinateHalfLine h

/-- At positive time the proper Borel kernel avoids any measurable
reference-law null set from capacity-quasi-every initial state. -/
theorem quasiEverywhere_properFormTransitionKernel_apply_null {μ : Law} (hcl : Closable μ)
    {t : ℝ≥0} (ht : 0 < t) {N : Set Configuration} (hN : MeasurableSet N)
    (h0 : (μ : Measure Configuration) N = 0) :
    QuasiEverywhere μ (fun θ => properFormTransitionKernel hcl t θ N = 0) := by
  let K := properFormTransitionKernel hcl t
  have hMass := congrArg (fun ν : Measure Configuration => ν N) (measure_bind_properFormTransitionKernel_eq hcl t)
  change ((μ : Measure Configuration).bind K) N = (μ : Measure Configuration) N at hMass
  rw [Measure.bind_apply hN K.aemeasurable, h0] at hMass
  have hAE := (lintegral_eq_zero_iff (K.measurable_coe hN)).mp hMass
  have hReal : (fun θ => (K θ N).toReal) =ᵐ[(μ : Measure Configuration)] (fun _ => (0 : ℝ)) :=
    hAE.mono fun θ hθ => by simpa only [Pi.zero_apply, ENNReal.toReal_zero] using congrArg ENNReal.toReal hθ
  have hqe := (quasiContinuous_properFormTransitionKernel_apply hcl ht hN).quasiEverywhere_eq_of_ae_eq hcl
    (quasiContinuous_const μ 0) hReal
  exact hqe.mono fun θ hθ => (ENNReal.toReal_eq_zero_iff _).mp hθ |>.resolve_right (measure_ne_top _ _)

end

end CollisionNoncollision

end
