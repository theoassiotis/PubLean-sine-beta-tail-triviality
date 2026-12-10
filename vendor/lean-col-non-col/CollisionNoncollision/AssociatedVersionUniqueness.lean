module

public import CollisionNoncollision.FormResolvent
public import CollisionNoncollision.ContinuousTestDetermining
public import CollisionNoncollision.LaplaceUniqueness
public import CollisionNoncollision.NestExceptional
public import CollisionNoncollision.PathSkeleton
public import CollisionNoncollision.TransitionMeasures
public import CollisionNoncollision.TransitionTimeContinuity

                                                                           
                                                                                

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem ae_eq_laplace_transition_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) {a : ℝ} (ha : 0 < a)
    {f : Configuration → ℝ} (hf : Measurable f) (hfLp : MemLp f 2 (μ : Measure Configuration)) :
    (fun θ => ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * transition X.laws t.toNNReal f θ) =ᵐ[(μ : Measure Configuration)]
      (fun θ => ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * transition Y.laws t.toNNReal f θ) := by
  let u (P : PathKernel) (θ : Configuration) :=
    ∫ t in Ici (0 : ℝ), Real.exp (-a * t) * transition P t.toNNReal f θ
  obtain ⟨hX, hVX⟩ := X.realizesForm a ha f hf hfLp
  obtain ⟨hY, hVY⟩ := Y.realizesForm a ha f hf hfLp
  change ClosedDomain μ (u X.laws) at hX
  change ClosedDomain μ (u Y.laws) at hY
  have hXlp := hX.choose_spec.1
  have hYlp := hY.choose_spec.1
  have eX := toLp_eq_formResolvent_of_variational hcl ha hfLp hXlp hX hVX
  have eY := toLp_eq_formResolvent_of_variational hcl ha hfLp hYlp hY hVY
  filter_upwards [hXlp.coeFn_toLp, hYlp.coeFn_toLp] with θ hθX hθY
  have he : u X.laws θ = u Y.laws θ := by
    rw [← hθX, ← hθY, eX, eY]
  simpa only [u, integral_Ici_eq_integral_Ioi] using he

/-- For any two properly associated versions and a nonnegative bounded
continuous observable, one law-null exceptional set suffices for every time. -/
theorem ae_forall_transition_eq_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) {f : Configuration → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hB : ∀ θ, f θ ∈ Icc (0 : ℝ) C) :
    ∀ᵐ θ ∂(μ : Measure Configuration), ∀ t : Time, transition X.laws t f θ = transition Y.laws t f θ := by
  have hb : Bornology.IsBounded (range f) :=
    isCompact_Icc.isBounded.subset (range_subset_iff.mpr hB)
  have hfLp : MemLp f 2 (μ : Measure Configuration) := MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hB θ).1] using (hB θ).2)
  have hm := ae_all_iff.mpr (fun n : ℕ => ae_eq_laplace_transition_of_same_form hcl X Y
    (show 0 < (n : ℝ) + 1 by positivity) hf.measurable hfLp)
  filter_upwards [hm] with θ hθ
  let F (t : ℝ) := transition X.laws t.toNNReal f θ
  let G (t : ℝ) := transition Y.laws t.toNNReal f θ
  have hF : Measurable F := measurable_transition_realTime X θ hf hb
  have hG : Measurable G := measurable_transition_realTime Y θ hf hb
  have hFB (t : ℝ) : 0 ≤ F t ∧ F t ≤ C :=
    transition_mem_Icc X θ hf.measurable hC hB t.toNNReal
  have hGB (t : ℝ) : 0 ≤ G t ∧ G t ≤ C :=
    transition_mem_Icc Y θ hf.measurable hC hB t.toNNReal
  have hR (t : ℝ) (ht : 0 < t) : F t = G t :=
    eq_of_positive_laplace_moments hF hG hFB hGB hθ ht
      (tendsto_transition_realTime_right X θ hf hb t)
      (tendsto_transition_realTime_right Y θ hf hb t)
  have hz : F 0 = G 0 := by
    have hFE := tendsto_transition_realTime_right X θ hf hb 0
    have hGE := tendsto_transition_realTime_right Y θ hf hb 0
    have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
    have hEq : F =ᶠ[𝓝[>] (0 : ℝ)] G := hPos.mono fun t ht => hR t ht
    exact tendsto_nhds_unique_of_eventuallyEq hFE hGE hEq
  intro t
  have ht : F t = G t := t.coe_nonneg.eq_or_lt.elim (fun h => h ▸ hz) (hR (t : ℝ))
  simpa only [F, G, Real.toNNReal_coe] using ht

theorem transition_zero_of_startsAt {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {θ : Configuration} (h : StartsAt X.laws θ) (f : Configuration → ℝ) :
    transition X.laws 0 f θ = f θ := by
  let : ProbabilityTheory.IsMarkovKernel X.laws := X.markov
  unfold transition
  have hEq : (fun ω : Path => onState f (ω.val 0)) =ᵐ[X.laws θ] fun _ => f θ :=
    h.mono fun _ hw => congrArg (onState f) hw
  rw [integral_congr_ae hEq]
  simp

private theorem continuousWithinAt_transition_time {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) {f : Configuration → ℝ} (hf : Continuous f)
    (hb : Bornology.IsBounded (range f)) (t : Time) :
    ContinuousWithinAt (fun s : Time => transition X.laws s f θ) (Ici t) t := by
  have hMap : MapsTo ((↑) : Time → ℝ) (Ici t) (Ici (t : ℝ)) := fun s hs => by
    exact_mod_cast hs
  have hh := (continuousWithinAt_transition_realTime X θ hf hb (t : ℝ)).comp
    continuous_subtype_val.continuousWithinAt hMap
  have he : (fun s : ℝ => transition X.laws s.toNNReal f θ) ∘ ((↑) : Time → ℝ) =
      fun s : Time => transition X.laws s f θ := by
    funext s
    simp only [Function.comp_apply, Real.toNNReal_coe]
  rwa [he] at hh

/-- The two associated versions agree on a supplied continuous unit test at
every time outside a single capacity-zero set. -/
theorem quasiEverywhere_forall_transition_eq_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) {f : Configuration → ℝ}
    (hf : Continuous f) (hB : ∀ θ, f θ ∈ Icc (0 : ℝ) 1) :
    QuasiEverywhere μ (fun θ => ∀ t : Time, transition X.laws t f θ = transition Y.laws t f θ) := by
  have hb : Bornology.IsBounded (range f) := isCompact_Icc.isBounded.subset (range_subset_iff.mpr hB)
  have hLp : MemLp f 2 (μ : Measure Configuration) := MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hB θ).1] using (hB θ).2)
  have hAe := ae_forall_transition_eq_of_same_form hcl X Y hf zero_le_one hB
  have hEach (q : ℚ) : QuasiEverywhere μ
      (fun θ => transition X.laws (rationalTime q) f θ = transition Y.laws (rationalTime q) f θ) := by
    rcases eq_or_lt_of_le (show (0 : Time) ≤ rationalTime q from bot_le) with hq | hq
    · rw [← hq]
      exact (QuasiEverywhere.and hcl X.starts Y.starts).mono fun θ hθ =>
        (transition_zero_of_startsAt X hθ.1 f).trans (transition_zero_of_startsAt Y hθ.2 f).symm
    · exact QuasiContinuous.quasiEverywhere_eq_of_ae_eq hcl
        (X.proper _ hq f hf.measurable hLp) (Y.proper _ hq f hf.measurable hLp)
        (hAe.mono fun θ hθ => hθ (rationalTime q))
  refine (QuasiEverywhere.forall_countable hcl hEach).mono fun θ hθ t => ?_
  obtain ⟨q, hq⟩ := exists_rationalTime_seq t
  exact tendsto_nhds_unique_of_eventuallyEq
    ((continuousWithinAt_transition_time X θ hf hb t).tendsto.comp hq)
    ((continuousWithinAt_transition_time Y θ hf hb t).tendsto.comp hq)
    (Eventually.of_forall fun n => hθ (q n))

/-- At every time, both versions give the same deterministic-time state law
from capacity-quasi-every initial configuration. -/
theorem quasiEverywhere_forall_transitionStateMeasure_eq_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) :
    QuasiEverywhere μ (fun θ => ∀ t : Time, transitionStateMeasure X t θ = transitionStateMeasure Y t θ) := by
  obtain ⟨F, hF, h01, hDet⟩ := exists_countable_continuous_measureDetermining
  refine (QuasiEverywhere.forall_countable hcl (fun n =>
    quasiEverywhere_forall_transition_eq_of_same_form hcl X Y (hF n) (h01 n))).mono fun θ hθ t => ?_
  apply transitionStateMeasure_eq_of_configurationMeasure_eq
  apply hDet
  intro n
  rw [integral_transitionConfigurationMeasure X t θ (hF n).measurable,
    integral_transitionConfigurationMeasure Y t θ (hF n).measurable]
  exact hθ n t

end

end CollisionNoncollision

end
