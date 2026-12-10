module

public import CollisionNoncollision.AssociatedVersionUniqueness
public import CollisionNoncollision.DeterministicMarkov
public import CollisionNoncollision.PathCylinderLaw
public import CollisionNoncollision.PathExceptionalAvoidance

                                                                     
                                        

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

private theorem rationalTime_mono : Monotone rationalTime :=
  fun _ _ h => Real.toNNReal_mono (by exact_mod_cast h)

private theorem measurableSet_livingCylinder_in_past {t : Time} (l : List ℚ)
    {B : ℚ → Set Configuration} (hB : ∀ q, MeasurableSet (B q))
    (ht : ∀ q ∈ l, rationalTime q ≤ t) :
    @MeasurableSet Path (pathFiltration t) (rationalLivingCylinder l B) := by
  have hEq : rationalLivingCylinder l B = ⋂ q : {j // j ∈ l},
      (fun ω => rationalPathCoordinates ω q.val) ⁻¹' (Sum.inl '' B q.val) := by
    ext ω
    simp [rationalLivingCylinder]
  rw [hEq]
  let : MeasurableSpace Path := pathFiltration t
  exact .iInter fun q => measurableSet_past_coordinate (ht q.val q.property)
    (measurableEmbedding_inl_configuration.measurableSet_image' (hB q.val))

private theorem rationalLivingCylinder_inter_coordinate (p : ℚ) (l : List ℚ)
    (D : ℚ → Set Configuration) (B : Set Configuration) :
    rationalLivingCylinder (p :: l) (fun q => if q = p then D q ∩ B else D q) =
      rationalLivingCylinder (p :: l) D ∩
        {ω | rationalPathCoordinates ω p ∈ Sum.inl '' B} := by
  ext ω
  constructor
  · intro h
    have hp : rationalPathCoordinates ω p ∈ Sum.inl '' (D p ∩ B) := by
      simpa using h p (List.mem_cons_self ..)
    obtain ⟨γ, hγ, heγ⟩ := hp
    refine ⟨fun q hq => ?_, ⟨γ, hγ.2, heγ⟩⟩
    by_cases he : q = p
    · subst q
      exact ⟨γ, hγ.1, heγ⟩
    · simpa only [ite_eq_right he] using h q hq
  · rintro ⟨hD, hB⟩ q hq
    by_cases he : q = p
    · subst q
      obtain ⟨γ, hγ, heγ⟩ := hD p hq
      obtain ⟨δ, hδ, heδ⟩ := hB
      have he : δ = γ := Sum.inl_injective (heδ.trans heγ.symm)
      subst δ
      have hm : rationalPathCoordinates ω p ∈ Sum.inl '' (D p ∩ B) := ⟨γ, ⟨hγ, hδ⟩, heγ⟩
      simpa using hm
    · simpa only [ite_eq_right he] using hD q hq

private theorem stateMeasure_eq_of_living_values {ν ρ : Measure State}
    (hν : ∀ᵐ z ∂ν, z ∈ range (Sum.inl : Configuration → State))
    (hρ : ∀ᵐ z ∂ρ, z ∈ range (Sum.inl : Configuration → State))
    (he : ∀ B : Set Configuration, MeasurableSet B → ν (Sum.inl '' B) = ρ (Sum.inl '' B)) : ν = ρ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hν, ← Measure.restrict_eq_self_of_ae_mem hρ]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, ← image_preimage_eq_inter_range]
  exact he _ (measurable_inl hA)

private theorem integral_onState_eq_of_transitionStateMeasure_eq {μ : Law}
    {X Y : ProperlyAssociatedDiffusion μ} {t : Time} {θ : Configuration}
    (h : transitionStateMeasure X t θ = transitionStateMeasure Y t θ)
    {f : Configuration → ℝ} (hf : Measurable f) : transition X.laws t f θ = transition Y.laws t f θ := by
  have hg : Measurable (onState f) := hf.sumElim measurable_const
  have hMap (Z : ProperlyAssociatedDiffusion μ) :
      (∫ s, onState f s ∂transitionStateMeasure Z t θ) = transition Z.laws t f θ :=
    integral_map (measurable_pathEval t).aemeasurable hg.aestronglyMeasurable
  rw [← hMap X, ← hMap Y, h]

private theorem rationalLivingCylinders_eq {μ : Law}
    (X Y : ProperlyAssociatedDiffusion μ) (θ : Configuration) (N : Set Configuration)
    (hEq : ∀ γ ∉ N, ∀ t, transitionStateMeasure X t γ = transitionStateMeasure Y t γ)
    (hθ : θ ∉ N) (hX : StrongMarkovAt X.laws θ) (hY : StrongMarkovAt Y.laws θ)
    (hAliveX : ∀ᵐ ω ∂X.laws θ, ∀ t, ω.val t ≠ cemetery)
    (hAliveY : ∀ᵐ ω ∂Y.laws θ, ∀ t, ω.val t ≠ cemetery)
    (hAvoidX : ∀ᵐ ω ∂X.laws θ, ∀ q : ℚ, rationalPathCoordinates ω q ∉ Sum.inl '' N) :
    ∀ (l : List ℚ), l.Pairwise (fun p q => q ≤ p) →
      ∀ (D : ℚ → Set Configuration), (∀ q, MeasurableSet (D q)) →
        X.laws θ (rationalLivingCylinder l D) = Y.laws θ (rationalLivingCylinder l D) := by
  let : IsMarkovKernel X.laws := X.markov
  let : IsMarkovKernel Y.laws := Y.markov
  intro l
  induction l with
  | nil => intro _ D _; rw [rationalLivingCylinder_nil]; simp
  | cons q l ih =>
    intro hsort D hD
    cases l with
    | nil =>
      have h := congrArg (fun m : Measure State => m (Sum.inl '' D q)) (hEq θ hθ (rationalTime q))
      rw [rationalLivingCylinder_cons, rationalLivingCylinder_nil, inter_univ]
      simpa only [rationalPathCoordinates, transitionStateMeasure, Measure.map_apply (measurable_pathEval (rationalTime q))
        (measurableEmbedding_inl_configuration.measurableSet_image' (hD q))] using h
    | cons p l =>
      let t := rationalTime p
      let s := rationalTime q - t
      have hs : t + s = rationalTime q :=
        add_tsub_cancel_of_le (rationalTime_mono ((List.pairwise_cons.mp hsort).1 p (List.mem_cons_self ..)))
      let A := rationalLivingCylinder (p :: l) D
      have hPast : @MeasurableSet Path (pathFiltration t) A :=
        measurableSet_livingCylinder_in_past (p :: l) hD (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact le_rfl
          · exact rationalTime_mono ((List.pairwise_cons.mp hsort.tail).1 r hr))
      let pastMeasure (Z : ProperlyAssociatedDiffusion μ) :=
        ((Z.laws θ).restrict A).map (fun ω => ω.val t)
      have hLiving (Z : ProperlyAssociatedDiffusion μ) (hLive : ∀ᵐ ω ∂Z.laws θ, ∀ t, ω.val t ≠ cemetery) :
          ∀ᵐ z ∂pastMeasure Z, z ∈ range (Sum.inl : Configuration → State) := by
        apply (ae_map_iff (measurable_pathEval t).aemeasurable
          measurableEmbedding_inl_configuration.measurableSet_range).mpr
        filter_upwards [ae_mono Measure.restrict_le_self hLive] with ω hw
        cases he : ω.val t with
        | inl γ => exact mem_range_self γ
        | inr u => cases u; exact (hw t he).elim
      have hPastApply (Z : ProperlyAssociatedDiffusion μ) (B : Set Configuration) (hB : MeasurableSet B) :
          pastMeasure Z (Sum.inl '' B) =
            Z.laws θ (rationalLivingCylinder (p :: l) (fun r => if r = p then D r ∩ B else D r)) := by
        rw [rationalLivingCylinder_inter_coordinate]
        have he := measurableEmbedding_inl_configuration.measurableSet_image' hB
        rw [Measure.map_apply (measurable_pathEval t) he,
          Measure.restrict_apply ((measurable_pathEval t) he), inter_comm]
        rfl
      have hM : pastMeasure X = pastMeasure Y := by
        apply stateMeasure_eq_of_living_values (hLiving X hAliveX) (hLiving Y hAliveY)
        intro B hB
        rw [hPastApply X B hB, hPastApply Y B hB]
        apply ih hsort.tail
        intro r
        by_cases hr : r = p <;> simp [hr, hD, hB]
      let f : Configuration → ℝ := (D q).indicator 1
      have hf : Measurable f := measurable_const.indicator (hD q)
      let obs (Z : ProperlyAssociatedDiffusion μ) := onState (transition Z.laws s f)
      have hObs (Z : ProperlyAssociatedDiffusion μ) : Measurable (obs Z) :=
        (measurable_transition Z.laws s hf).sumElim measurable_const
      have hI (Z : ProperlyAssociatedDiffusion μ) (hZ : StrongMarkovAt Z.laws θ) :
          (Z.laws θ (rationalLivingCylinder (q :: p :: l) D)).toReal =
            ∫ z, obs Z z ∂pastMeasure Z := by
        have hScr := probability_future_at_deterministic_time hZ t s hPast (hD q)
        rw [hs] at hScr
        rw [rationalLivingCylinder_cons, inter_comm]
        refine hScr.trans ?_
        exact (integral_map (measurable_pathEval t).aemeasurable (hObs Z).aestronglyMeasurable).symm
      have hInt : (∫ z, obs X z ∂pastMeasure X) = ∫ z, obs Y z ∂pastMeasure X := by
        rw [integral_map (measurable_pathEval t).aemeasurable (hObs X).aestronglyMeasurable,
          integral_map (measurable_pathEval t).aemeasurable (hObs Y).aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [ae_mono Measure.restrict_le_self hAvoidX] with ω hw
        cases hz : ω.val t with
        | inl γ =>
          have hg : γ ∉ N := fun h => hw p ⟨γ, h, hz.symm⟩
          exact integral_onState_eq_of_transitionStateMeasure_eq (hEq γ hg s) hf
        | inr _ => rfl
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [hI X hX, hI Y hY, ← hM]
      exact hInt

                                                                      
                                                           
theorem quasiEverywhere_pathLaw_eq_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) :
    QuasiEverywhere μ (fun θ => X.laws θ = Y.laws θ) := by
  let bad := {θ | ¬ ∀ t : Time, transitionStateMeasure X t θ = transitionStateMeasure Y t θ}
  have hBad : capacity μ bad = 0 :=
    quasiEverywhere_forall_transitionStateMeasure_eq_of_same_form hcl X Y
  obtain ⟨F, hF, hSub⟩ := (formExceptional_iff_capacity_eq_zero hcl bad).mpr hBad
  let N := (⋃ n, F n)ᶜ
  have hN : MeasurableSet N := (MeasurableSet.iUnion fun n => (hF.2.1 n).measurableSet).compl
  have hNc : capacity μ N = 0 := hF.capacity_compl_iUnion_eq_zero
  have hEq : ∀ γ ∉ N, ∀ t, transitionStateMeasure X t γ = transitionStateMeasure Y t γ := by
    intro γ hγ
    by_contra hn
    exact hγ (hSub hn)
  have hAlive := QuasiEverywhere.and hcl
    (X.quasiEverywhere_ae_path_forall_ne_cemetery hcl) (Y.quasiEverywhere_ae_path_forall_ne_cemetery hcl)
  have hAvoid := X.quasiEverywhere_ae_rational_pathEval_not_mem_capacity_null hcl hN hNc
  have hOutside : QuasiEverywhere μ (fun θ => θ ∉ N) := by
    simpa [QuasiEverywhere] using hNc
  have hMarkov := QuasiEverywhere.and hcl X.strongMarkov Y.strongMarkov
  refine (QuasiEverywhere.and hcl (QuasiEverywhere.and hcl hOutside hMarkov)
    (QuasiEverywhere.and hcl hAlive hAvoid)).mono ?_
  rintro θ ⟨⟨hθ, hMX, hMY⟩, ⟨hAliveX, hAliveY⟩, hAvoidX⟩
  let : IsMarkovKernel X.laws := X.markov
  let : IsMarkovKernel Y.laws := Y.markov
  exact pathLaw_eq_of_rationalLivingCylinders
    (hAliveX.mono fun _ hω q => hω (rationalTime q))
    (hAliveY.mono fun _ hω q => hω (rationalTime q))
    (rationalLivingCylinders_eq X Y θ N hEq hθ hMX hMY hAliveX hAliveY hAvoidX)

theorem quasiEverywhere_hitProbability_eq_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) (A : Set Configuration) :
    QuasiEverywhere μ (fun θ => hitProbability X A θ = hitProbability Y A θ) :=
  (quasiEverywhere_pathLaw_eq_of_same_form hcl X Y).mono
    fun _ hθ => congrArg (fun m : Measure Path => m (hits A)) hθ

theorem mixedHitProbability_eq_of_same_form {μ : Law} (hcl : Closable μ)
    (X Y : ProperlyAssociatedDiffusion μ) (A : Set Configuration) :
    mixedHitProbability X A = mixedHitProbability Y A := by
  unfold mixedHitProbability
  rw [Measure.bind_congr_right (ae_of_quasiEverywhere
    (quasiEverywhere_pathLaw_eq_of_same_form hcl X Y))]

end

end CollisionNoncollision

end
