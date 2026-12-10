module

public import CollisionNoncollision.AssociatedConservativity
public import CollisionNoncollision.NestExceptional
public import CollisionNoncollision.TransitionMeasures

/-! Capacity-exceptional initial states for deterministic-time null-set
avoidance and conservative paths. Countable observation times are explicit;
no all-times avoidance of a spatial null set is inferred. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

private theorem measurable_path_transition (P : PathKernel) (t : Time) {f : Configuration → ℝ}
    (hf : Measurable f) : Measurable (transition P t f) :=
  (((hf.sumElim measurable_const).comp (measurable_pathEval t)).stronglyMeasurable.integral_kernel).measurable

private theorem indicator_one_mem_Icc (B : Set Configuration) (θ : Configuration) :
    B.indicator (fun _ => (1 : ℝ)) θ ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hθ : θ ∈ B <;> simp [hθ]

/-- At every positive deterministic time, the survival version is one
outside an exceptional set of the original outer capacity. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_transition_one_eq_one {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) (t : Time) (ht : 0 < t) :
    QuasiEverywhere μ (fun θ => transition X.laws t (fun _ => 1) θ = 1) :=
  QuasiContinuous.quasiEverywhere_eq_of_ae_eq hcl
    (X.proper t ht (fun _ => 1) measurable_const (memLp_const (1 : ℝ)))
    (quasiContinuous_of_continuous continuous_const)
    ((X.ae_forall_transition_one_eq_one hcl).mono fun _ hθ => hθ t)

/-- A single capacity-full set of starts has survival one at every time. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_forall_transition_one_eq_one {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) :
    QuasiEverywhere μ (fun θ => ∀ t : Time, transition X.laws t (fun _ => 1) θ = 1) := by
  have : IsMarkovKernel X.laws := X.markov
  have hnat (n : ℕ) := X.quasiEverywhere_transition_one_eq_one hcl
    ((n : Time) + 1) (by positivity)
  refine (QuasiEverywhere.forall_countable hcl hnat).mono fun θ hθ t => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge t
  apply le_antisymm (transition_one_mem_Icc X.laws t θ).2
  calc
    1 = transition X.laws ((n : Time) + 1) (fun _ => 1) θ := (hθ n).symm
    _ ≤ transition X.laws t (fun _ => 1) θ :=
      antitone_transition_one X.laws θ (hn.trans (le_add_of_nonneg_right zero_le_one))

/-- Quasi-every initial state gives probability one to paths which never
reach the cemetery. The quantifier is over all times on each such path. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_ae_path_forall_ne_cemetery {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂X.laws θ, ∀ t : Time, ω.val t ≠ cemetery) := by
  have : IsMarkovKernel X.laws := X.markov
  exact (X.quasiEverywhere_forall_transition_one_eq_one hcl).mono fun θ hθ =>
    ae_path_forall_ne_cemetery_of_transition_one X.laws θ hθ

/-- Positive-time transition of a measurable initial-law null-set indicator
vanishes capacity-quasi-everywhere by stationarity and q.c. uniqueness. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_transition_indicator_null {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) (t : Time) (ht : 0 < t)
    {B : Set Configuration} (hB : MeasurableSet B) (hμB : (μ : Measure Configuration) B = 0) :
    QuasiEverywhere μ (fun θ => transition X.laws t (B.indicator (fun _ => 1)) θ = 0) := by
  let f := B.indicator (fun _ => (1 : ℝ))
  have hm : Measurable f := measurable_const.indicator hB
  have h01 (θ : Configuration) : f θ ∈ Icc (0 : ℝ) 1 := indicator_one_mem_Icc B θ
  have hLp : MemLp f 2 (μ : Measure Configuration) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 θ).1]
      exact (h01 θ).2)
  have hb : Bornology.IsBounded (range f) :=
    isCompact_Icc.isBounded.subset (range_subset_iff.mpr h01)
  have hT (θ : Configuration) : transition X.laws t f θ ∈ Icc (0 : ℝ) 1 :=
    transition_mem_Icc X θ hm zero_le_one h01 t
  have hInt : Integrable (transition X.laws t f) (μ : Measure Configuration) := by
    apply Integrable.of_bound (measurable_path_transition X.laws t hm).aestronglyMeasurable 1
    exact ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hT θ).1]
      exact (hT θ).2
  have hzero : (∫ θ, transition X.laws t f θ ∂(μ : Measure Configuration)) = 0 := by
    rw [X.integral_transition_eq hcl t hm hb]
    change (∫ θ, B.indicator (fun _ => (1 : ℝ)) θ ∂(μ : Measure Configuration)) = 0
    rw [integral_indicator_const (1 : ℝ) hB]
    simp [Measure.real, hμB]
  have hAe : transition X.laws t f =ᵐ[(μ : Measure Configuration)] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg (fun θ => (hT θ).1) hInt).mp hzero
  exact QuasiContinuous.quasiEverywhere_eq_of_ae_eq hcl
    (X.proper t ht f hm hLp) (quasiContinuous_of_continuous continuous_const) hAe

/-- The path marginal at a positive deterministic time assigns zero mass
to every measurable initial-law null set, for capacity-q.e. starts. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_pathEval_null {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) (t : Time) (ht : 0 < t)
    {B : Set Configuration} (hB : MeasurableSet B) (hμB : (μ : Measure Configuration) B = 0) :
    QuasiEverywhere μ (fun θ => X.laws θ {ω : Path | ω.val t ∈ Sum.inl '' B} = 0) := by
  have : IsMarkovKernel X.laws := X.markov
  have himage : MeasurableSet (Sum.inl '' B : Set State) :=
    measurableEmbedding_inl_configuration.measurableSet_image.mpr hB
  refine (X.quasiEverywhere_transition_indicator_null hcl t ht hB hμB).mono fun θ hθ => ?_
  have hm : Measurable (B.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hB
  rw [← integral_transitionConfigurationMeasure X t θ hm,
    integral_indicator_const (1 : ℝ) hB] at hθ
  have hz : transitionConfigurationMeasure X t θ B = 0 := by
    have hh : (transitionConfigurationMeasure X t θ B).toReal = 0 := by
      simpa [Measure.real] using hθ
    exact ((ENNReal.toReal_eq_zero_iff _).mp hh).resolve_right (measure_ne_top _ _)
  rw [transitionConfigurationMeasure, measurableEmbedding_inl_configuration.comap_apply,
    transitionStateMeasure, Measure.map_apply (measurable_pathEval t) himage] at hz
  exact hz

/-- Almost-sure avoidance formulation of the positive deterministic-time
null-set marginal statement. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_ae_pathEval_not_mem_null {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) (t : Time) (ht : 0 < t)
    {B : Set Configuration} (hB : MeasurableSet B) (hμB : (μ : Measure Configuration) B = 0) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂X.laws θ, ω.val t ∉ Sum.inl '' B) := by
  refine (X.quasiEverywhere_pathEval_null hcl t ht hB hμB).mono fun θ hθ => ?_
  apply ae_iff.mpr
  simpa only [not_not] using hθ

/-- A measurable μ-null set is avoided simultaneously at any supplied
countable family of strictly positive deterministic times, q.e. at the start. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_ae_countable_pathEval_not_mem_null
    {μ : Law} (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ)
    {ι : Type*} [Countable ι] (times : ι → Time) (htimes : ∀ i, 0 < times i)
    {B : Set Configuration} (hB : MeasurableSet B) (hμB : (μ : Measure Configuration) B = 0) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂X.laws θ, ∀ i, ω.val (times i) ∉ Sum.inl '' B) := by
  refine (QuasiEverywhere.forall_countable hcl (fun i =>
    X.quasiEverywhere_ae_pathEval_not_mem_null hcl (times i) (htimes i) hB hμB)).mono fun θ hθ => ?_
  exact ae_all_iff.mpr hθ

                                                                          
                                                                                
theorem ProperlyAssociatedDiffusion.quasiEverywhere_ae_pathEval_not_mem_capacity_null {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ) (t : Time)
    {B : Set Configuration} (hB : MeasurableSet B) (hcap : capacity μ B = 0) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂X.laws θ, ω.val t ∉ Sum.inl '' B) := by
  rcases eq_or_lt_of_le (show (0 : Time) ≤ t from bot_le) with ht | ht
  · subst t
    have hnot : QuasiEverywhere μ (fun θ => θ ∉ B) := by
      simpa [QuasiEverywhere] using hcap
    refine (QuasiEverywhere.and hcl X.starts hnot).mono fun θ hθ => ?_
    filter_upwards [hθ.1] with ω hω
    rw [hω]
    rintro ⟨γ, hγ, he⟩
    exact hθ.2 ((Sum.inl_injective he) ▸ hγ)
  · have hμB : (μ : Measure Configuration) B = 0 :=
      le_antisymm ((measure_le_capacity μ B).trans_eq hcap) bot_le
    exact X.quasiEverywhere_ae_pathEval_not_mem_null hcl t ht hB hμB

/-- One capacity-full set of starts avoids a measurable capacity-null set
at all members of any specified countable family of observation times.
The assertion concerns those times, not every time of the path. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_ae_countable_pathEval_not_mem_capacity_null
    {μ : Law} (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ)
    {ι : Type*} [Countable ι] (times : ι → Time)
    {B : Set Configuration} (hB : MeasurableSet B) (hcap : capacity μ B = 0) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂X.laws θ, ∀ i, ω.val (times i) ∉ Sum.inl '' B) := by
  refine (QuasiEverywhere.forall_countable hcl (fun i =>
    X.quasiEverywhere_ae_pathEval_not_mem_capacity_null hcl (times i) hB hcap)).mono fun θ hθ => ?_
  exact ae_all_iff.mpr hθ

/-- In particular the entire rational observation skeleton, with time zero
included through truncation of nonpositive rationals, avoids a capacity-null set. -/
theorem ProperlyAssociatedDiffusion.quasiEverywhere_ae_rational_pathEval_not_mem_capacity_null
    {μ : Law} (X : ProperlyAssociatedDiffusion μ) (hcl : Closable μ)
    {B : Set Configuration} (hB : MeasurableSet B) (hcap : capacity μ B = 0) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂X.laws θ,
      ∀ q : ℚ, ω.val (q : ℝ).toNNReal ∉ Sum.inl '' B) :=
  X.quasiEverywhere_ae_countable_pathEval_not_mem_capacity_null hcl
    (fun q : ℚ => (q : ℝ).toNNReal) hB hcap

end
end CollisionNoncollision
