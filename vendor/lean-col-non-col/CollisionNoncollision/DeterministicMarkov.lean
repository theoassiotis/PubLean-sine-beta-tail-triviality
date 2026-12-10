module

public import CollisionNoncollision.HittingMeasurable
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Deterministic-time consequences of the exact strong Markov interface.
No path-law or semigroup axiom is strengthened in this specialization. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- The original coordinate past σ-fields form an increasing filtration. -/
theorem pathFiltration_mono : Monotone pathFiltration := by
  intro s t hst
  unfold pathFiltration
  apply iSup_le
  intro r
  exact le_iSup_of_le ⟨r.val, r.property.trans hst⟩ le_rfl

/-- A coordinate at a time in the past is measurable in the exact past σ-field. -/
theorem measurable_pathEval_of_le {s t : Time} (hst : s ≤ t) :
    @Measurable Path State (pathFiltration t) inferInstance (fun ω : Path => ω.val s) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup (fun r : Iic t => MeasurableSpace.comap (fun ω : Path => ω.val r.val) inferInstance) ⟨s, hst⟩

/-- Cylinder events in past coordinates are past-measurable. -/
theorem measurableSet_past_coordinate {s t : Time} (hst : s ≤ t)
    {B : Set State} (hB : MeasurableSet B) :
    @MeasurableSet Path (pathFiltration t) {ω : Path | ω.val s ∈ B} :=
  (measurable_pathEval_of_le hst) hB

/-- Every past σ-field is a sub-σ-field of the canonical path coordinate space. -/
theorem pathFiltration_le (t : Time) : pathFiltration t ≤ (inferInstance : MeasurableSpace Path) := by
  apply iSup_le
  intro s
  exact measurable_iff_comap_le.mp (measurable_pathEval s.val)

/-- A deterministic finite time is a stopping time for the original filtration. -/
theorem isPathStoppingTime_const (t : Time) : IsPathStoppingTime (fun _ => (t : WithTop Time)) := by
  intro s
  by_cases hts : t ≤ s
  · simpa only [WithTop.coe_le_coe, hts, ofPred_true] using
      (MeasurableSet.univ : @MeasurableSet Path (pathFiltration s) univ)
  · simpa only [WithTop.coe_le_coe, hts, ofPred_false] using
      (@MeasurableSet.empty Path (pathFiltration s))

/-- A time-`t` past event belongs to the σ-field before the constant stopping time. -/
theorem isBeforeStoppingTime_const {t : Time} {A : Set Path}
    (hA : @MeasurableSet Path (pathFiltration t) A) :
    IsBeforeStoppingTime (fun _ => (t : WithTop Time)) A := by
  intro s
  by_cases hts : t ≤ s
  · have hAs : @MeasurableSet Path (pathFiltration s) A := pathFiltration_mono hts A hA
    simpa only [WithTop.coe_le_coe, hts, ofPred_true, inter_univ] using hAs
  · simpa only [WithTop.coe_le_coe, hts, ofPred_false, inter_empty] using
      (@MeasurableSet.empty Path (pathFiltration s))

/-- The transition of every measurable real test is measurable in the initial state. -/
theorem measurable_transition (P : PathKernel) (t : Time) {f : Configuration → ℝ}
    (hf : Measurable f) : Measurable (transition P t f) :=
  (((hf.sumElim measurable_const).comp (measurable_pathEval t)).stronglyMeasurable.integral_kernel).measurable

                                                                             
                                                                                
theorem integral_future_at_deterministic_time {P : PathKernel} {θ : Configuration}
    (hMarkov : StrongMarkovAt P θ) (t s : Time) {A : Set Path}
    (hA : @MeasurableSet Path (pathFiltration t) A) {f : Configuration → ℝ}
    (hf : Measurable f) (hfb : Bornology.IsBounded (range f)) :
    (∫ ω in A, onState f (ω.val (t + s)) ∂P θ) =
      ∫ ω in A, onState (transition P s f) (ω.val t) ∂P θ := by
  have hh := hMarkov (fun _ => (t : WithTop Time)) A (isPathStoppingTime_const t)
    (isBeforeStoppingTime_const hA) s f hf hfb
  simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe] using hh

/-- Unconditioned deterministic-time identity. -/
theorem integral_future_at_deterministic_time_univ {P : PathKernel} {θ : Configuration}
    (hMarkov : StrongMarkovAt P θ) (t s : Time) {f : Configuration → ℝ}
    (hf : Measurable f) (hfb : Bornology.IsBounded (range f)) :
    (∫ ω, onState f (ω.val (t + s)) ∂P θ) =
      ∫ ω, onState (transition P s f) (ω.val t) ∂P θ := by
  simpa only [Measure.restrict_univ] using integral_future_at_deterministic_time hMarkov t s
    (A := univ) MeasurableSet.univ hf hfb


/-- Cylinder-event specialization, retaining any measurable state event in the past. -/
theorem integral_future_at_past_coordinate {P : PathKernel} {θ : Configuration}
    (hMarkov : StrongMarkovAt P θ) {r t : Time} (hrt : r ≤ t) (s : Time)
    {B : Set State} (hB : MeasurableSet B) {f : Configuration → ℝ}
    (hf : Measurable f) (hfb : Bornology.IsBounded (range f)) :
    (∫ ω in {ω : Path | ω.val r ∈ B}, onState f (ω.val (t + s)) ∂P θ) =
      ∫ ω in {ω : Path | ω.val r ∈ B}, onState (transition P s f) (ω.val t) ∂P θ :=
  integral_future_at_deterministic_time hMarkov t s (measurableSet_past_coordinate hrt hB) hf hfb

                                                                       
                          
theorem onState_indicator (B : Set Configuration) (z : State) :
    onState (B.indicator (1 : Configuration → ℝ)) z =
      (Sum.inl '' B).indicator (1 : State → ℝ) z := by
  cases z with
  | inl x =>
    have hx : (Sum.inl x : State) ∈ Sum.inl '' B ↔ x ∈ B := by
      constructor
      · rintro ⟨y, hy, heq⟩
        exact Sum.inl_injective heq ▸ hy
      · exact mem_image_of_mem Sum.inl
    change (if x ∈ B then (1 : ℝ) else 0) = if (Sum.inl x : State) ∈ Sum.inl '' B then 1 else 0
    rw [hx]
  | inr u => simp [onState, Set.indicator]


/-- The deterministic Markov identity for a measurable living-state event,
written directly as the real value of its joint probability with a past event. -/
theorem probability_future_at_deterministic_time {P : PathKernel} {θ : Configuration}
    (hMarkov : StrongMarkovAt P θ) (t s : Time) {A : Set Path}
    (hA : @MeasurableSet Path (pathFiltration t) A) {B : Set Configuration}
    (hB : MeasurableSet B) :
    (P θ (A ∩ {ω : Path | ω.val (t + s) ∈ Sum.inl '' B})).toReal =
      ∫ ω in A, onState (transition P s (B.indicator (1 : Configuration → ℝ))) (ω.val t) ∂P θ := by
  have hbounded : Bornology.IsBounded (range (B.indicator (1 : Configuration → ℝ))) := by
    apply ((Set.finite_singleton (1 : ℝ)).insert 0).isBounded.subset
    rintro y ⟨x, rfl⟩
    by_cases hx : x ∈ B <;> simp [hx]
  have hEq := integral_future_at_deterministic_time hMarkov t s hA (f := B.indicator (1 : Configuration → ℝ))
    (measurable_const.indicator hB) hbounded
  have hImage : MeasurableSet (Sum.inl '' B : Set State) := by
    apply measurableSet_sum_iff.mpr
    constructor
    · simpa only [preimage_image_eq _ Sum.inl_injective] using hB
    · simp
  let E := {ω : Path | ω.val (t + s) ∈ Sum.inl '' B}
  have hE : MeasurableSet E := (measurable_pathEval (t + s)) hImage
  have hfun : (fun ω : Path => onState (B.indicator (1 : Configuration → ℝ)) (ω.val (t + s))) =
      E.indicator (1 : Path → ℝ) := by
    funext ω
    rw [onState_indicator]
    by_cases hω : ω.val (t + s) ∈ Sum.inl '' B
    · rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ E from hω)]
      rfl
    · rw [indicator_of_notMem hω, indicator_of_notMem (show ω ∉ E from hω)]

  rw [hfun, integral_indicator_one hE] at hEq
  change (((P θ).restrict A) E).toReal = _ at hEq
  rw [Measure.restrict_apply hE, inter_comm E A] at hEq
  exact hEq


/-- Chapman–Kolmogorov identity for bounded measurable real tests, at each
initial configuration satisfying the original strong Markov property. -/
theorem transition_add_eq {P : PathKernel} {θ : Configuration}
    (hMarkov : StrongMarkovAt P θ) (t s : Time) {f : Configuration → ℝ}
    (hf : Measurable f) (hfb : Bornology.IsBounded (range f)) :
    transition P (t + s) f θ = transition P t (transition P s f) θ :=
  integral_future_at_deterministic_time_univ hMarkov t s hf hfb

end
end CollisionNoncollision
