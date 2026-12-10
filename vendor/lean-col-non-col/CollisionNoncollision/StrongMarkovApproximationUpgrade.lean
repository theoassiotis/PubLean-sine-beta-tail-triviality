module

public import CollisionNoncollision.StrongMarkovApproximationTransition
public import CollisionNoncollision.ContinuousTestDetermining
public import CollisionNoncollision.TransitionMeasures
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Exact strong Markov upgrade from rational deterministic restart and the
trajectory continuity of a countable continuous determining family. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ProbabilityTheory
noncomputable section

/-- The actual one-time transition on living states, with the cemetery fixed. -/
def pathStateTransitionKernel (P : PathKernel) (s : Time) : Kernel State State where
  toFun := Sum.elim (fun θ => (P.map (fun ω : Path => ω.val s)) θ) (fun _ => Measure.dirac cemetery)
  measurable' := ((P.map (fun ω : Path => ω.val s)).measurable).sumElim measurable_const

instance (P : PathKernel) [IsMarkovKernel P] (s : Time) : IsMarkovKernel (pathStateTransitionKernel P s) where
  isProbabilityMeasure z := by
    cases z with
    | inl θ =>
      change IsProbabilityMeasure ((P.map (fun ω : Path => ω.val s)) θ)
      rw [Kernel.map_apply _ (measurable_pathEval s)]
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pathEval s).aemeasurable).mpr inferInstance
    | inr u => change IsProbabilityMeasure (Measure.dirac cemetery); infer_instance

theorem integral_pathStateTransitionKernel (P : PathKernel) (s : Time)
    {f : Configuration → ℝ} (hf : Measurable f) (z : State) :
    (∫ y, onState f y ∂pathStateTransitionKernel P s z) = onState (transition P s f) z := by
  cases z with
  | inl θ =>
    change (∫ y, onState f y ∂(P.map (fun ω : Path => ω.val s)) θ) = transition P s f θ
    rw [Kernel.map_apply _ (measurable_pathEval s)]
    exact integral_map (measurable_pathEval s).aemeasurable (hf.sumElim measurable_const).aestronglyMeasurable
  | inr u =>
    change (∫ y, onState f y ∂Measure.dirac cemetery) = 0
    have hm : StronglyMeasurable (onState f) := (hf.sumElim measurable_const).stronglyMeasurable
    exact (integral_dirac' (onState f) cemetery hm).trans rfl

def stoppedStateMeasure (ν : Measure Path) (τ : Path → WithTop Time) (A : Set Path) (s : Time) : Measure State :=
  (ν.restrict (pathFinitePast τ A)).map (fun ω => ω.val ((τ ω).untopD 0 + s))

instance {ν : Measure Path} [IsFiniteMeasure ν] (τ : Path → WithTop Time) (A : Set Path) (s : Time) :
    IsFiniteMeasure (stoppedStateMeasure ν τ A s) := by unfold stoppedStateMeasure; infer_instance

def stoppedRestartStateMeasure (P : PathKernel) (θ : Configuration) (τ : Path → WithTop Time)
    (A : Set Path) (s : Time) : Measure State :=
  (pathStateTransitionKernel P s ∘ₖ Kernel.const Unit (stoppedStateMeasure (P θ) τ A 0)) ()

instance (P : PathKernel) [IsMarkovKernel P] (θ : Configuration) (τ : Path → WithTop Time)
    (A : Set Path) (s : Time) : IsFiniteMeasure (stoppedRestartStateMeasure P θ τ A s) := by
  unfold stoppedRestartStateMeasure
  infer_instance

theorem integral_stoppedStateMeasure {ν : Measure Path} {τ : Path → WithTop Time}
    (hτ : IsPathStoppingTime τ) (A : Set Path) (s : Time)
    {f : Configuration → ℝ} (hf : Measurable f) :
    (∫ z, onState f z ∂stoppedStateMeasure ν τ A s) =
      ∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂ν :=
  integral_map (measurable_stopped_pathEval hτ s).aemeasurable (hf.sumElim measurable_const).aestronglyMeasurable

theorem integral_stoppedRestartStateMeasure (P : PathKernel) [IsMarkovKernel P] (θ : Configuration)
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) (A : Set Path) (s : Time)
    {f : Configuration → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfb : ∀ γ, ‖f γ‖ ≤ C) :
    (∫ z, onState f z ∂stoppedRestartStateMeasure P θ τ A s) =
      ∫ ω in pathFinitePast τ A, onState (transition P s f) (ω.val ((τ ω).untopD 0)) ∂P θ := by
  have hI : Integrable (onState f) (stoppedRestartStateMeasure P θ τ A s) :=
    Integrable.of_bound (hf.sumElim measurable_const).aestronglyMeasurable C
      (Eventually.of_forall fun z => norm_onState_le_of_bound hC hfb z)
  rw [stoppedRestartStateMeasure, Kernel.integral_comp hI, Kernel.const_apply]
  simp_rw [integral_pathStateTransitionKernel P s hf]
  have hT := measurable_transition_of_markovKernel P s hf
  have hh := integral_stoppedStateMeasure (ν := P θ) hτ A 0 hT
  simpa only [add_zero] using hh

/-- Equality on any finite-measure determining continuous unit family extends
an actual stopped identity to every bounded measurable real test. -/
theorem integral_stopped_of_determining_tests (P : PathKernel) [IsMarkovKernel P] (θ : Configuration)
    (F : ℕ → Configuration → ℝ) (hF : ∀ i, Continuous (F i))
    (hF01 : ∀ i γ, F i γ ∈ Icc (0 : ℝ) 1)
    (hDetermines : ∀ (ν ρ : Measure Configuration) [IsFiniteMeasure ν] [IsFiniteMeasure ρ],
      (∀ i, (∫ γ, F i γ ∂ν) = ∫ γ, F i γ ∂ρ) → ν = ρ)
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (s : Time)
    (hTests : ∀ i, (∫ ω in pathFinitePast τ A, onState (F i) (ω.val ((τ ω).untopD 0 + s)) ∂P θ) =
      ∫ ω in pathFinitePast τ A, onState (transition P s (F i)) (ω.val ((τ ω).untopD 0)) ∂P θ)
    {f : Configuration → ℝ} (hf : Measurable f) (hfb : Bornology.IsBounded (range f)) :
    (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂P θ) =
      ∫ ω in pathFinitePast τ A, onState (transition P s f) (ω.val ((τ ω).untopD 0)) ∂P θ := by
  let ν := stoppedStateMeasure (P θ) τ A s
  let ρ := stoppedRestartStateMeasure P θ τ A s
  let ι : Configuration → State := Sum.inl
  have hι : MeasurableEmbedding ι := measurableEmbedding_inl_configuration
  let : IsFiniteMeasure (ν.comap ι) := ⟨by rw [hι.comap_apply ν univ]; exact measure_lt_top _ _⟩
  let : IsFiniteMeasure (ρ.comap ι) := ⟨by rw [hι.comap_apply ρ univ]; exact measure_lt_top _ _⟩
  have hLive : ν.comap ι = ρ.comap ι := by
    apply hDetermines
    intro i
    have hiC (γ : Configuration) : ‖F i γ‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF01 i γ).1]
      exact (hF01 i γ).2
    rw [← integral_onState_eq_integral_comap ν (hF i).measurable,
      ← integral_onState_eq_integral_comap ρ (hF i).measurable,
      integral_stoppedStateMeasure hτ A s (hF i).measurable,
      integral_stoppedRestartStateMeasure P θ hτ A s (hF i).measurable zero_le_one hiC]
    exact hTests i
  obtain ⟨C, hCb⟩ := isBounded_iff_forall_norm_le.mp hfb
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hfC (γ : Configuration) : ‖f γ‖ ≤ max C 0 := (hCb _ (mem_range_self γ)).trans (le_max_left _ _)
  calc
    _ = ∫ z, onState f z ∂ν := (integral_stoppedStateMeasure hτ A s hf).symm
    _ = ∫ γ, f γ ∂ν.comap ι := integral_onState_eq_integral_comap ν hf
    _ = ∫ γ, f γ ∂ρ.comap ι := by rw [hLive]
    _ = ∫ z, onState f z ∂ρ := (integral_onState_eq_integral_comap ρ hf).symm
    _ = _ := integral_stoppedRestartStateMeasure P θ hτ A s hf hC hfC

                                                                             
                                                                                 
theorem strongMarkovAt_of_rational_deterministicMarkov (P : PathKernel) [IsMarkovKernel P]
    {θ : Configuration} (F : ℕ → Configuration → ℝ) (hF : ∀ i, Continuous (F i))
    (hF01 : ∀ i γ, F i γ ∈ Icc (0 : ℝ) 1)
    (hDetermines : ∀ (ν ρ : Measure Configuration) [IsFiniteMeasure ν] [IsFiniteMeasure ρ],
      (∀ i, (∫ γ, F i γ ∂ν) = ∫ γ, F i γ ∂ρ) → ν = ρ)
    (hDet : RationalDeterministicMarkovAt P θ)
    (hPath : ∀ᵐ ω ∂P θ, ∀ q : ℚ≥0, ∀ i : ℕ,
      Continuous (fun t : Time => onState (transition P (rationalNNReal q) (F i)) (ω.val t))) :
    StrongMarkovAt P θ := by
  intro τ A hτ hA s f hf hfb
  change (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂P θ) =
    ∫ ω in pathFinitePast τ A, onState (transition P s f) (ω.val ((τ ω).untopD 0)) ∂P θ
  apply integral_stopped_of_determining_tests P θ F hF hF01 hDetermines hτ s _ hf hfb
  intro i
  apply integral_stopped_all_durations_of_rational P (hF i) (hF01 i) hτ hA _ s
  intro q
  exact integral_stopped_rational_of_response_continuous P hDet (hF i) (hF01 i) q
    (hPath.mono fun ω hω => hω q i) hτ hA

end
end CollisionNoncollision
