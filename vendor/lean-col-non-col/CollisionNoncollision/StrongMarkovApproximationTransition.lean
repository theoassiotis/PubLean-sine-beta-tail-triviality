module

public import CollisionNoncollision.StrongMarkovApproximationGrid
public import CollisionNoncollision.CanonicalRationalMarkov

/-! Stopping identities for the continuous determining tests, at every duration. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal Topology
noncomputable section

theorem dyadicGridNNReal_eq_rationalNNReal (n k : ℕ) :
    dyadicGridNNReal n k = rationalNNReal (dyadicGridTime n k) := by
  apply NNReal.coe_injective
  rw [dyadicGridNNReal_coe]
  simp only [rationalNNReal, NNReal.toReal, dyadicGridTime, NNRat.coe_div, NNRat.coe_pow,
    NNRat.coe_natCast, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  norm_num

theorem norm_transition_le_of_bound (P : PathKernel) [IsMarkovKernel P] (t : Time)
    {f : Configuration → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ γ, ‖f γ‖ ≤ C) (θ : Configuration) : ‖transition P t f θ‖ ≤ C := by
  have hM : Measurable (fun ω : Path => onState f (ω.val t)) :=
    (hf.sumElim measurable_const).comp (measurable_pathEval t)
  have hI : Integrable (fun ω : Path => onState f (ω.val t)) (P θ) :=
    Integrable.of_bound hM.aestronglyMeasurable C
      (Eventually.of_forall fun ω => norm_onState_le_of_bound hC hfb _)
  calc
    _ ≤ ∫ ω, ‖onState f (ω.val t)‖ ∂P θ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Path, C ∂P θ := integral_mono hI.norm (integrable_const C)
      (fun ω => norm_onState_le_of_bound hC hfb _)
    _ = C := by simp

                                                                              
                                                                             
theorem continuousWithinAt_transition_time_of_markov (P : PathKernel) [IsMarkovKernel P]
    {f : Configuration → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hfb : ∀ γ, ‖f γ‖ ≤ C) (θ : Configuration) (t : Time) :
    ContinuousWithinAt (fun s : Time => transition P s f θ) (Ici t) t := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun s =>
      ((hf.measurable.sumElim measurable_const).comp (measurable_pathEval s)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun ω => norm_onState_le_of_bound hC hfb _
  · exact integrable_const C
  · exact Eventually.of_forall fun ω => Filter.Tendsto.comp (continuous_onState hf).continuousAt.tendsto (ω.property.1 t)

/-- The actual rational-duration stopping identity for a unit continuous test. -/
theorem integral_stopped_rational_of_response_continuous (P : PathKernel) [IsMarkovKernel P]
    {θ : Configuration} (hDet : RationalDeterministicMarkovAt P θ)
    {f : Configuration → ℝ} (hf : Continuous f) (hf01 : ∀ γ, f γ ∈ Icc (0 : ℝ) 1)
    (q : ℚ≥0)
    (hPath : ∀ᵐ ω ∂P θ, Continuous (fun t : Time => onState (transition P (rationalNNReal q) f) (ω.val t)))
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) :
    (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + rationalNNReal q)) ∂P θ) =
      ∫ ω in pathFinitePast τ A, onState (transition P (rationalNNReal q) f) (ω.val ((τ ω).untopD 0)) ∂P θ := by
  have hfC (γ : Configuration) : ‖f γ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 γ).1]
    exact (hf01 γ).2
  have hg := measurable_transition_of_markovKernel P (rationalNNReal q) hf.measurable
  apply integral_stopped_of_grid_identities hτ hA hf hg zero_le_one hfC
    (norm_transition_le_of_bound P (rationalNNReal q) hf.measurable zero_le_one hfC) (rationalNNReal q)
  · exact (ae_restrict_of_ae hPath).mono fun ω hω => hω.continuousWithinAt
  · intro n k B hB
    rw [dyadicGridNNReal_eq_rationalNNReal] at hB ⊢
    exact hDet (dyadicGridTime n k) q B hB f hf.measurable hf01

/-- Right continuity in duration upgrades all rational-duration stopped
identities to every nonnegative real duration. -/
theorem integral_stopped_all_durations_of_rational (P : PathKernel) [IsMarkovKernel P]
    {θ : Configuration} {f : Configuration → ℝ} (hf : Continuous f)
    (hf01 : ∀ γ, f γ ∈ Icc (0 : ℝ) 1)
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (_hA : IsBeforeStoppingTime τ A)
    (hRat : ∀ q : ℚ≥0,
      (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + rationalNNReal q)) ∂P θ) =
        ∫ ω in pathFinitePast τ A, onState (transition P (rationalNNReal q) f) (ω.val ((τ ω).untopD 0)) ∂P θ)
    (s : Time) :
    (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂P θ) =
      ∫ ω in pathFinitePast τ A, onState (transition P s f) (ω.val ((τ ω).untopD 0)) ∂P θ := by
  obtain ⟨q, hqGt, hqLim⟩ := exists_rationalNNReal_seq s
  have hq : Tendsto (fun n => rationalNNReal (q n)) atTop (𝓝[Ici s] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqLim, Eventually.of_forall fun n => (hqGt n).le⟩
  have hfC (γ : Configuration) : ‖f γ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf01 γ).1]
    exact (hf01 γ).2
  have hLeft := tendsto_integral_of_dominated_convergence
    (μ := (P θ).restrict (pathFinitePast τ A)) (bound := fun _ => (1 : ℝ))
    (F := fun n ω => onState f (ω.val ((τ ω).untopD 0 + rationalNNReal (q n))))
    (f := fun ω => onState f (ω.val ((τ ω).untopD 0 + s)))
    (fun n => ((hf.measurable.sumElim measurable_const).comp
      (measurable_stopped_pathEval hτ (rationalNNReal (q n)))).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun ω => norm_onState_le_of_bound zero_le_one hfC _)
    (Eventually.of_forall fun ω => by
      have hAdd : Tendsto (fun n => (τ ω).untopD 0 + rationalNNReal (q n)) atTop
          (𝓝[Ici ((τ ω).untopD 0 + s)] ((τ ω).untopD 0 + s)) := by
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨hqLim.const_add _, Eventually.of_forall fun n => add_le_add_right (hqGt n).le _⟩
      exact Filter.Tendsto.comp (continuous_onState hf).continuousAt.tendsto
        (Filter.Tendsto.comp (ω.property.1 _) hAdd))
  have hStop := measurable_stopped_pathEval hτ 0
  simp only [add_zero] at hStop
  have hRight := tendsto_integral_of_dominated_convergence
    (μ := (P θ).restrict (pathFinitePast τ A)) (bound := fun _ => (1 : ℝ))
    (F := fun n ω => onState (transition P (rationalNNReal (q n)) f) (ω.val ((τ ω).untopD 0)))
    (f := fun ω => onState (transition P s f) (ω.val ((τ ω).untopD 0)))
    (fun n => (((measurable_transition_of_markovKernel P _ hf.measurable).sumElim measurable_const).comp hStop).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall fun ω => norm_onState_le_of_bound zero_le_one
      (norm_transition_le_of_bound P _ hf.measurable zero_le_one hfC) _)
    (Eventually.of_forall fun ω => by
      cases he : ω.val ((τ ω).untopD 0) with
      | inl γ =>
        simpa only [he, onState, Sum.elim_inl, Function.comp_def] using
          Filter.Tendsto.comp (continuousWithinAt_transition_time_of_markov P hf zero_le_one hfC γ s) hq
      | inr u => simp only [onState, Sum.elim_inr]; exact tendsto_const_nhds)
  simp_rw [hRat] at hLeft
  exact tendsto_nhds_unique hLeft hRight

end
end CollisionNoncollision
