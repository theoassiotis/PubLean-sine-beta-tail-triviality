module

public import CollisionNoncollision.StrongMarkovApproximation

/-! Dominated integral passage from dyadic approximants to actual path stopping times. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology
noncomputable section

def pathFinitePast (τ : Path → WithTop Time) (A : Set Path) : Set Path :=
  A ∩ {ω | τ ω < ⊤}

theorem pathFinitePast_eq_iUnion (τ : Path → WithTop Time) (A : Set Path) :
    pathFinitePast τ A = ⋃ m : ℕ, A ∩ {ω | τ ω ≤ ((m : Time) : WithTop Time)} := by
  ext ω
  constructor
  · rintro ⟨hA, ht⟩
    change τ ω < ⊤ at ht
    obtain ⟨t, hτ⟩ := WithTop.ne_top_iff_exists.mp ht.ne
    obtain ⟨m, hm⟩ := exists_nat_ge t
    refine mem_iUnion.mpr ⟨m, hA, ?_⟩
    change τ ω ≤ ((m : Time) : WithTop Time)
    rw [← hτ]
    exact WithTop.coe_le_coe.mpr hm
  · intro h
    obtain ⟨m, hA, ht⟩ := mem_iUnion.mp h
    refine ⟨hA, ?_⟩
    change τ ω < ⊤
    change τ ω ≤ ((m : Time) : WithTop Time) at ht
    exact ht.trans_lt (WithTop.coe_lt_top _)

theorem IsBeforeStoppingTime.measurableSet_finitePast {τ : Path → WithTop Time} {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) : MeasurableSet (pathFinitePast τ A) := by
  rw [pathFinitePast_eq_iUnion]
  exact MeasurableSet.iUnion fun m => pathFiltration_le (m : Time) _ (hA (m : Time))

theorem measurable_stopped_pathEval {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) (s : Time) :
    Measurable (fun ω : Path => ω.val ((τ ω).untopD 0 + s)) :=
  measurable_pathEval_joint.comp (((hτ.measurable.untopD 0).add_const s).prodMk measurable_id)

theorem norm_onState_le_of_bound {f : Configuration → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ θ, ‖f θ‖ ≤ C) (z : State) : ‖onState f z‖ ≤ C := by
  cases z with
  | inl θ => exact hf θ
  | inr u => simpa only [onState, Sum.elim_inr, norm_zero] using hC

/-- Left-hand stopped observables converge using only actual path right continuity. -/
theorem tendsto_setIntegral_dyadic_future {ν : Measure Path} [IsFiniteMeasure ν]
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) {f : Configuration → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ θ, ‖f θ‖ ≤ C) (s : Time) :
    Tendsto (fun n => ∫ ω in pathFinitePast τ A,
      onState f (ω.val ((dyadicStopApprox n τ ω).untopD 0 + s)) ∂ν) atTop
      (𝓝 (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    exact ((hf.measurable.sumElim measurable_const).comp
      (measurable_stopped_pathEval (hτ.dyadicApprox n) s)).aestronglyMeasurable
  · exact integrable_const C
  · intro n
    exact Eventually.of_forall fun ω => norm_onState_le_of_bound hC hfC _
  · filter_upwards [ae_restrict_mem hA.measurableSet_finitePast] with ω hω
    exact (continuous_onState hf).continuousAt.tendsto.comp
      (tendsto_pathEval_dyadicStopApprox ω hω.2 s)

/-- Right-hand response observables converge under their precise trajectory
right-continuity premise at the actual stopping time. -/
theorem tendsto_setIntegral_dyadic_response {ν : Measure Path} [IsFiniteMeasure ν]
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) {g : Configuration → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hgC : ∀ θ, ‖g θ‖ ≤ C)
    (hpath : ∀ᵐ ω ∂ν.restrict (pathFinitePast τ A),
      ContinuousWithinAt (fun t : Time => onState g (ω.val t))
        (Ici ((τ ω).untopD 0)) ((τ ω).untopD 0)) :
    Tendsto (fun n => ∫ ω in pathFinitePast τ A,
      onState g (ω.val ((dyadicStopApprox n τ ω).untopD 0)) ∂ν) atTop
      (𝓝 (∫ ω in pathFinitePast τ A, onState g (ω.val ((τ ω).untopD 0)) ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    have hm := measurable_stopped_pathEval (hτ.dyadicApprox n) 0
    simp only [add_zero] at hm
    exact ((hg.sumElim measurable_const).comp hm).aestronglyMeasurable
  · exact integrable_const C
  · intro n
    exact Eventually.of_forall fun ω => norm_onState_le_of_bound hC hgC _
  · filter_upwards [hpath, ae_restrict_mem hA.measurableSet_finitePast] with ω hc hω
    have hseq := tendsto_dyadicStopApprox_untopD (τ := τ) ω hω.2
    exact Filter.Tendsto.comp (g := fun t : Time => onState g (ω.val t)) hc hseq

                                                                           
                                                                                      
theorem integral_stopped_of_dyadic_identities {ν : Measure Path} [IsFiniteMeasure ν]
    {τ : Path → WithTop Time} (hτ : IsPathStoppingTime τ) {A : Set Path}
    (hA : IsBeforeStoppingTime τ A) {f g : Configuration → ℝ} (hf : Continuous f) (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ θ, ‖f θ‖ ≤ C) (hgC : ∀ θ, ‖g θ‖ ≤ C) (s : Time)
    (hpath : ∀ᵐ ω ∂ν.restrict (pathFinitePast τ A),
      ContinuousWithinAt (fun t : Time => onState g (ω.val t))
        (Ici ((τ ω).untopD 0)) ((τ ω).untopD 0))
    (hApprox : ∀ n : ℕ, (∫ ω in pathFinitePast τ A,
      onState f (ω.val ((dyadicStopApprox n τ ω).untopD 0 + s)) ∂ν) =
        ∫ ω in pathFinitePast τ A, onState g (ω.val ((dyadicStopApprox n τ ω).untopD 0)) ∂ν) :
    (∫ ω in pathFinitePast τ A, onState f (ω.val ((τ ω).untopD 0 + s)) ∂ν) =
      ∫ ω in pathFinitePast τ A, onState g (ω.val ((τ ω).untopD 0)) ∂ν := by
  have hL := tendsto_setIntegral_dyadic_future (ν := ν) hτ hA hf hC hfC s
  have hR := tendsto_setIntegral_dyadic_response (ν := ν) hτ hA hg hC hgC hpath
  simp_rw [hApprox] at hL
  exact tendsto_nhds_unique hL hR

end
end CollisionNoncollision
