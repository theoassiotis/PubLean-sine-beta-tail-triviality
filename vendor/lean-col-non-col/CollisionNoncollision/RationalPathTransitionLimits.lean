module

public import CollisionNoncollision.ProperTransitionAction
public import CollisionNoncollision.RationalTrajectoryExtension
public import CollisionNoncollision.TransitionTimeContinuity

/-! Positive-time limiting form transitions along the original rational clock.
Right continuity of an actual path law identifies its continuous tests. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 800000 in
theorem exists_strictMono_qe_properFormTransition_tendsto {μ : Law} (hcl : Closable μ)
    {t : Time} (ht : 0 < t) {ts : ℕ → Time} (hge : ∀ n, t ≤ ts n)
    (hT : Tendsto ts atTop (𝓝 t)) {f : Configuration → ℝ}
    (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ QuasiEverywhere μ (fun θ =>
      Tendsto (fun n => ∫ η, f η ∂properFormTransitionKernel hcl (ts (ns n)) θ)
        atTop (𝓝 (∫ η, f η ∂properFormTransitionKernel hcl t θ))) := by
  let a : Time := t / 2
  have ha : 0 < a := div_pos ht (by norm_num)
  have hat : a ≤ t := div_le_self zero_le (by norm_num)
  have hdiff : Tendsto (fun n => ts n - a) atTop (𝓝 (t - a)) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto.comp hT
  refine exists_strictMono_qe_formSemigroup_version_tendsto hcl ha
    (f := fun n => formSemigroup μ (ts n - a) (hfLp.toLp f))
    (f' := formSemigroup μ (t - a) (hfLp.toLp f))
    ((continuous_formSemigroup_apply μ (hfLp.toLp f)).continuousAt.tendsto.comp hdiff)
    (g := fun n θ => ∫ η, f η ∂properFormTransitionKernel hcl (ts n) θ)
    (g' := fun θ => ∫ η, f η ∂properFormTransitionKernel hcl t θ) ?_ ?_ ?_ ?_
  · intro n
    have hsum : a + (ts n - a) = ts n := add_comm a _ |>.trans (tsub_add_cancel_of_le (hat.trans (hge n)))
    rw [← mul_apply_eq_comp, ← formSemigroup_add, hsum]
    exact ae_integral_properFormTransitionKernel_eq hcl _ hf hfLp
  · have hsum : a + (t - a) = t := add_comm a _ |>.trans (tsub_add_cancel_of_le hat)
    rw [← mul_apply_eq_comp, ← formSemigroup_add, hsum]
    exact ae_integral_properFormTransitionKernel_eq hcl _ hf hfLp
  · exact fun n => quasiContinuous_integral_properFormTransitionKernel hcl (ht.trans_le (hge n)) hf hfLp
  · exact quasiContinuous_integral_properFormTransitionKernel hcl ht hf hfLp

def HasRationalFormMarginals {μ : Law} (hcl : Closable μ) (P : PathKernel) : Prop :=
  QuasiEverywhere μ (fun θ => ∀ q : ℚ≥0,
    (P θ).map (fun ω => ω.val (rationalNNReal q)) =
      (properFormTransitionKernel hcl (rationalNNReal q) θ).map Sum.inl)

theorem transition_eq_of_marginal_eq {μ : Law} (hcl : Closable μ) {P : PathKernel}
    {θ : Configuration} {t : Time}
    (h : (P θ).map (fun ω => ω.val t) = (properFormTransitionKernel hcl t θ).map Sum.inl)
    {f : Configuration → ℝ} (hf : Measurable f) :
    transition P t f θ = ∫ η, f η ∂properFormTransitionKernel hcl t θ := by
  have hm : Measurable (onState f) := hf.sumElim measurable_const
  rw [transition, ← integral_map (measurable_pathEval t).aemeasurable hm.aestronglyMeasurable, h,
    integral_map measurable_inl.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem quasiEverywhere_transition_eq_properForm_of_continuous {μ : Law} (hcl : Closable μ)
    {P : PathKernel} [IsMarkovKernel P] (hP : HasRationalFormMarginals hcl P)
    {t : Time} (ht : 0 < t) {f : Configuration → ℝ}
    (hf : Continuous f) (hfb : Bornology.IsBounded (range f)) :
    QuasiEverywhere μ (fun θ => transition P t f θ = ∫ η, f η ∂properFormTransitionKernel hcl t θ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hfb
  have hfLp : MemLp f 2 (μ : Measure Configuration) :=
    MemLp.of_bound hf.measurable.aestronglyMeasurable C
      (Eventually.of_forall fun θ => hC _ (mem_range_self θ))
  let ts (n : ℕ) := rationalNNReal (rationalTimeApproximation t n)
  obtain ⟨ns, hns, h⟩ := exists_strictMono_qe_properFormTransition_tendsto hcl ht
    (fun n => (lt_rationalTimeApproximation t n).le) (tendsto_rationalTimeApproximation t) hf.measurable hfLp
  refine (QuasiEverywhere.and hcl hP h).mono fun θ hθ => ?_
  have hR : Tendsto (fun n => (ts n : ℝ)) atTop (𝓝[Ici (t : ℝ)] (t : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_subtype_val.continuousAt.tendsto.comp (tendsto_rationalTimeApproximation t), ?_⟩
    exact Eventually.of_forall fun n => (lt_rationalTimeApproximation t n).le
  have hT := (continuousWithinAt_transition_realTime_of_markovKernel P θ hf hfb (t : ℝ)).tendsto.comp hR
  have hT' : Tendsto (fun n => transition P (ts (ns n)) f θ) atTop (𝓝 (transition P t f θ)) := by
    convert hT.comp hns.tendsto_atTop using 1
    · funext n
      simp only [Function.comp_apply, Real.toNNReal_coe]
    · rw [Real.toNNReal_coe]
  apply tendsto_nhds_unique hT'
  exact hθ.2.congr (fun n => (transition_eq_of_marginal_eq hcl
    (hθ.1 (rationalTimeApproximation t (ns n))) hf.measurable).symm)

end

end CollisionNoncollision

end
