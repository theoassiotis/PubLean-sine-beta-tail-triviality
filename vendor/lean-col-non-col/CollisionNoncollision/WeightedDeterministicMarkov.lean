module

public import CollisionNoncollision.DeterministicMarkov
public import CollisionNoncollision.TransitionTimeContinuity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Extending the exact path Markov identity from past events to bounded
measurable weights, using conditional expectation uniqueness. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

theorem onState_mem_Icc {f : Configuration → ℝ} (hf : ∀ x, f x ∈ Icc 0 1) (z : State) :
    onState f z ∈ Icc 0 1 := by
  cases z with
  | inl x => exact hf x
  | inr _ => exact ⟨le_rfl, zero_le_one⟩

theorem integral_weighted_future_at_deterministic_time {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {θ : Configuration} (hMarkov : StrongMarkovAt X.laws θ) (t s : Time)
    {w : Path → ℝ} (hw : @Measurable Path ℝ (pathFiltration t) _ w)
    (hwb : ∀ ω, w ω ∈ Icc 0 1) {f : Configuration → ℝ}
    (hf : Measurable f) (hfb : ∀ x, f x ∈ Icc 0 1) :
    (∫ ω, w ω * onState f (ω.val (t + s)) ∂X.laws θ) =
      ∫ ω, w ω * onState (transition X.laws s f) (ω.val t) ∂X.laws θ := by
  let P := X.laws
  let : IsMarkovKernel P := X.markov
  let ν := P θ
  let g (ω : Path) := onState f (ω.val (t + s))
  let k (ω : Path) := onState (transition P s f) (ω.val t)
  let m₀ : MeasurableSpace Path := inferInstance
  let m : MeasurableSpace Path := pathFiltration t
  let : MeasurableSpace Path := m₀
  have hm : m ≤ (inferInstance : MeasurableSpace Path) := pathFiltration_le t
  have hgm : Measurable g := (hf.sumElim measurable_const).comp (measurable_pathEval (t + s))
  have hkm : @Measurable Path ℝ m _ k :=
    ((measurable_transition P s hf).sumElim measurable_const).comp (measurable_pathEval_of_le le_rfl)
  have hgb (ω : Path) : g ω ∈ Icc 0 1 := onState_mem_Icc hfb _
  have hkb (ω : Path) : k ω ∈ Icc 0 1 :=
    onState_mem_Icc (fun γ => transition_mem_Icc X γ hf zero_le_one hfb s) _
  have bounded_integrable (u : Path → ℝ) (hu : Measurable u) (hb : ∀ ω, u ω ∈ Icc 0 1) :
      Integrable u ν :=
    Integrable.of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hb ω).1] using (hb ω).2)
  have hgi := bounded_integrable g hgm hgb
  have hki := bounded_integrable k (hkm.mono hm le_rfl) hkb
  have hwi := bounded_integrable (w * g) ((hw.mono hm le_rfl).mul hgm)
    (fun ω => ⟨mul_nonneg (hwb ω).1 (hgb ω).1,
      (mul_le_mul_of_nonneg_right (hwb ω).2 (hgb ω).1).trans (by simpa using (hgb ω).2)⟩)
  have hfb' : Bornology.IsBounded (range f) :=
    isCompact_Icc.isBounded.subset (range_subset_iff.mpr hfb)
  have hcond : k =ᵐ[ν] ν[g | m] :=
    ae_eq_condExp_of_forall_setIntegral_eq hm hgi (fun _ _ _ => hki.integrableOn)
      (fun A hA _ => (integral_future_at_deterministic_time hMarkov t s hA hf hfb').symm)
      hkm.stronglyMeasurable.aestronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hwi hgi
  calc
    _ = ∫ ω, ν[(w * g) | m] ω ∂ν := (integral_condExp hm).symm
    _ = ∫ ω, w ω * ν[g | m] ω ∂ν := integral_congr_ae hpull
    _ = _ := integral_congr_ae (hcond.mono fun ω hω => congrArg (w ω * ·) hω.symm)

end

end CollisionNoncollision

end
