module

public import CollisionNoncollision.HittingMeasurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic

                                                                           
                                                                          
                                                                             

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- Right-continuous real functions are Borel measurable. The proof uses
ceilings on finer rational grids, always approaching from the right. -/
theorem measurable_of_continuousWithinAt_Ici {F : ℝ → ℝ}
    (hF : ∀ t, ContinuousWithinAt F (Ici t) t) : Measurable F := by
  let q (n : ℕ) (t : ℝ) : ℝ := (⌈((n : ℝ) + 1) * t⌉ : ℤ) / ((n : ℝ) + 1)
  have hmeas (n : ℕ) : Measurable (fun t => F (q n t)) := by
    exact (measurable_of_countable (fun k : ℤ => F ((k : ℝ) / ((n : ℝ) + 1)))).comp
      (Int.measurable_ceil.comp (measurable_const.mul measurable_id))
  have hlo (n : ℕ) (t : ℝ) : t ≤ q n t := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    simpa only [mul_comm] using Int.le_ceil (((n : ℝ) + 1) * t)
  have hhi (n : ℕ) (t : ℝ) : q n t ≤ t + 1 / ((n : ℝ) + 1) := by
    calc
      _ ≤ (((n : ℝ) + 1) * t + 1) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (Int.ceil_lt_add_one (((n : ℝ) + 1) * t)).le (by positivity)
      _ = _ := by field_simp
  apply measurable_of_tendsto_metrizable hmeas
  apply tendsto_pi_nhds.mpr
  intro t
  have hu : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hq : Tendsto (fun n => q n t) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n => hlo n t) (fun n => hhi n t)
  exact Filter.Tendsto.comp (hF t) (tendsto_nhdsWithin_iff.mpr
    ⟨hq, Eventually.of_forall fun n => (show q n t ∈ Ici t from hlo n t)⟩)

theorem continuous_onState {f : Configuration → ℝ} (hf : Continuous f) : Continuous (onState f) :=
  hf.sumElim continuous_const

private theorem path_realTime_rightContinuous (ω : Path) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => ω.val s.toNNReal) (Ici t) t := by
  have ht : Tendsto Real.toNNReal (𝓝[Ici t] t) (𝓝[Ici t.toNNReal] t.toNNReal) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_real_toNNReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.toNNReal_mono hs
  exact Filter.Tendsto.comp (ω.property.1 t.toNNReal) ht

/-- Every deterministic initial configuration has a right-continuous
real-time response to a bounded continuous observable. -/
theorem continuousWithinAt_transition_realTime_of_markovKernel (P : PathKernel) [IsMarkovKernel P]
    (θ : Configuration) {f : Configuration → ℝ} (hf : Continuous f)
    (hfb : Bornology.IsBounded (range f)) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => transition P s.toNNReal f θ) (Ici t) t := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hfb
  have hC0 : 0 ≤ C := (norm_nonneg (f θ)).trans (hC _ (mem_range_self θ))
  have hstate (s : State) : ‖onState f s‖ ≤ C := by
    cases s with
    | inl γ => exact hC _ (mem_range_self γ)
    | inr u => simpa [onState] using hC0
  change Tendsto (fun s : ℝ => ∫ ω, onState f (ω.val s.toNNReal) ∂P θ)
    (𝓝[Ici t] t) (𝓝 (∫ ω, onState f (ω.val t.toNNReal) ∂P θ))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun s =>
      ((hf.measurable.sumElim measurable_const).comp (measurable_pathEval s.toNNReal)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun ω => hstate _
  · exact integrable_const C
  · exact Eventually.of_forall fun ω =>
      (continuous_onState hf).continuousAt.tendsto.comp (path_realTime_rightContinuous ω t)

theorem continuousWithinAt_transition_realTime {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) {f : Configuration → ℝ} (hf : Continuous f)
    (hfb : Bornology.IsBounded (range f)) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => transition X.laws s.toNNReal f θ) (Ici t) t := by
  let : IsMarkovKernel X.laws := X.markov
  exact continuousWithinAt_transition_realTime_of_markovKernel X.laws θ hf hfb t

theorem tendsto_transition_realTime_right {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) {f : Configuration → ℝ} (hf : Continuous f)
    (hfb : Bornology.IsBounded (range f)) (t : ℝ) :
    Tendsto (fun s : ℝ => transition X.laws s.toNNReal f θ) (𝓝[>] t)
      (𝓝 (transition X.laws t.toNNReal f θ)) :=
  (continuousWithinAt_transition_realTime X θ hf hfb t).mono Ioi_subset_Ici_self

theorem measurable_transition_realTime {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) {f : Configuration → ℝ} (hf : Continuous f)
    (hfb : Bornology.IsBounded (range f)) :
    Measurable (fun t : ℝ => transition X.laws t.toNNReal f θ) :=
  measurable_of_continuousWithinAt_Ici (continuousWithinAt_transition_realTime X θ hf hfb)

/-- A nonnegative bounded test keeps the same bound under each path law,
with the cemetery assigned value zero. -/
theorem transition_mem_Icc {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    (θ : Configuration) {f : Configuration → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hfb : ∀ γ, f γ ∈ Icc (0 : ℝ) C) (t : Time) :
    transition X.laws t f θ ∈ Icc (0 : ℝ) C := by
  let : IsMarkovKernel X.laws := X.markov
  have hs (s : State) : onState f s ∈ Icc (0 : ℝ) C := by
    cases s with
    | inl γ => exact hfb γ
    | inr u => exact ⟨le_rfl, hC⟩
  have hm : Measurable (fun ω : Path => onState f (ω.val t)) :=
    (hf.sumElim measurable_const).comp (measurable_pathEval t)
  have hi : Integrable (fun ω : Path => onState f (ω.val t)) (X.laws θ) := by
    apply Integrable.of_bound hm.aestronglyMeasurable C
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hs _).1]
      exact (hs _).2
  refine ⟨integral_nonneg fun ω => (hs _).1, ?_⟩
  calc
    transition X.laws t f θ ≤ ∫ _ : Path, C ∂X.laws θ :=
      integral_mono hi (integrable_const C) (fun ω => (hs _).2)
    _ = C := by simp

end
end CollisionNoncollision

end
