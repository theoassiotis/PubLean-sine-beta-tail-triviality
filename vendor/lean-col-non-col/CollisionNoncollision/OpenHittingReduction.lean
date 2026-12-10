module

public import CollisionNoncollision.AssociatedConservativity
public import CollisionNoncollision.ClosedTargetApproximation
public import CollisionNoncollision.EquilibriumMass
public import CollisionNoncollision.ExceptionalCapacity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Reduction of mixed collision hitting to open-target equilibrium
estimates for the properly associated diffusion. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The two finite-horizon inequalities supplied by the open-target
discounted equilibrium identity. They are explicit external inputs here. -/
structure OpenHittingBounds {μ : Law} (X : ProperlyAssociatedDiffusion μ) : Prop where
  upper : ∀ O : Set Configuration, IsOpen O → ∀ T : Time,
    ((μ : Measure Configuration).bind X.laws) (hitsByTime O T) ≤
      ENNReal.ofReal (Real.exp (T : ℝ)) * capacity μ O
  lower : ∀ O : Set Configuration, IsOpen O → ∀ T : Time,
    capacity μ O ≤ ((μ : Measure Configuration).bind X.laws) (hitsByTime O T) +
      ENNReal.ofReal (Real.exp (-(T : ℝ)))

/-- An arbitrary capacity-zero set has mixed hitting probability zero once
the open-set upper bound is available. -/
theorem mixedHitProbability_eq_zero_of_capacity_eq_zero_of_open_bounds {μ : Law}
    (X : ProperlyAssociatedDiffusion μ) (hOpen : OpenHittingBounds X)
    {A : Set Configuration} (hA : capacity μ A = 0) : mixedHitProbability X A = 0 := by
  let P := (μ : Measure Configuration).bind X.laws
  have hT (T : Time) : P (hitsByTime A T) ≤
      ENNReal.ofReal (Real.exp (T : ℝ)) * capacity μ A := by
    unfold capacity
    have hE0 : ENNReal.ofReal (Real.exp (T : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    simp_rw [ENNReal.mul_iInf_of_ne hE0 ENNReal.ofReal_ne_top]
    apply le_iInf
    intro O
    apply le_iInf
    intro hO
    have h := (measure_mono (hitsByTime_mono hO.2 T)).trans (hOpen.upper O hO.1 T)
    simpa only [← openCapacity_eq_capacity_of_isOpen μ hO.1] using h
  unfold mixedHitProbability
  rw [hits_eq_iUnion_hitsByTime_nat]
  exact measure_iUnion_null fun n => le_antisymm (by simpa only [hA, mul_zero] using hT n) bot_le

/-- The open-set lower bound controls the capacity of a closed target
through actual hits by a finite horizon. -/
theorem capacity_le_mixedHitByTime_add_exp_of_isClosed_of_open_bounds {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) (hOpen : OpenHittingBounds X)
    {K : Set Configuration} (hK : IsClosed K) (T : Time) :
    capacity μ K ≤ ((μ : Measure Configuration).bind X.laws) (hitsByTime K T) +
      ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
  let : IsMarkovKernel X.laws := X.markov
  let P := (μ : Measure Configuration).bind X.laws
  have : IsProbabilityMeasure P := isProbabilityMeasure_bind X.laws.aemeasurable
    (Eventually.of_forall fun _ => inferInstance)
  let S (n : ℕ) := hitsByTime (closedTargetNeighborhood K n) T
  have hmS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_hitsByTime_of_isOpen (isOpen_closedTargetNeighborhood K n) T
  have hAnti : Antitone S := fun i j hij =>
    hitsByTime_mono (antitone_closedTargetNeighborhood K hij) T
  have hAe : (⋂ n, S n) =ᵐ[P] hitsByTime K T := by
    filter_upwards [X.ae_mixed_path_forall_ne_cemetery hcl] with ω hw
    simp only [S, mem_iInter]
    exact propext (hitsByTime_closed_iff_forall_neighborhood hK ω T (fun t _ => hw t)).symm
  have hLim := tendsto_measure_iInter_atTop (μ := P) (s := S)
    (fun n => (hmS n).nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
  rw [measure_congr hAe] at hLim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ((hLim.add (tendsto_const_nhds
    (x := ENNReal.ofReal (Real.exp (-(T : ℝ))))))) (Eventually.of_forall fun n => ?_)
  exact (capacity_mono μ (subset_closedTargetNeighborhood K n)).trans
    (hOpen.lower _ (isOpen_closedTargetNeighborhood K n) T)

theorem capacity_le_mixedHitProbability_of_isClosed_of_open_bounds {μ : Law}
    (hcl : Closable μ) (X : ProperlyAssociatedDiffusion μ) (hOpen : OpenHittingBounds X)
    {K : Set Configuration} (hK : IsClosed K) : capacity μ K ≤ mixedHitProbability X K := by
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_apply] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  have hLim : Tendsto (fun n : ℕ => mixedHitProbability X K +
      ENNReal.ofReal (Real.exp (-(n : ℝ)))) atTop (𝓝 (mixedHitProbability X K)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := mixedHitProbability X K)).add he
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
  apply Eventually.of_forall
  intro n
  refine (capacity_le_mixedHitByTime_add_exp_of_isClosed_of_open_bounds hcl X hOpen hK n).trans ?_
  exact add_le_add (measure_mono (hitsByTime_subset_hits K n)) (by simp)

/-- Positive collision capacity forces positive mixed collision hitting
once the open-target equilibrium bounds are supplied. -/
theorem mixedHitProbability_collision_pos_of_open_bounds {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) (hOpen : OpenHittingBounds X)
    (hpos : 0 < capacity μ collision) : 0 < mixedHitProbability X collision := by
  let K (n : ℕ) := {θ : Configuration | ∃ x ∈ Icc (-(n : ℝ)) n, 2 ≤ θ.measure {x}}
  have hK : collision = ⋃ n, K n := collision_eq_iUnion_closed
  obtain ⟨n, hn⟩ : ∃ n, 0 < capacity μ (K n) := by
    by_contra h
    apply hpos.ne'
    rw [hK]
    exact capacity_iUnion_eq_zero hcl K (fun n => le_antisymm (le_of_not_gt (fun hn => h ⟨n, hn⟩)) bot_le)
  have hClosed : IsClosed (K n) := isClosed_collision_in_compact isCompact_Icc
  have hSub : K n ⊆ collision := hK ▸ subset_iUnion K n
  refine (hn.trans_le (capacity_le_mixedHitProbability_of_isClosed_of_open_bounds hcl X hOpen hClosed)).trans_le ?_
  exact measure_mono (fun ω hω => by
    obtain ⟨t, θ, hθ, he⟩ := (mem_hits_iff (K n) ω).mp hω
    exact (mem_hits_iff collision ω).mpr ⟨t, θ, hSub hθ, he⟩)

end

end CollisionNoncollision

end
