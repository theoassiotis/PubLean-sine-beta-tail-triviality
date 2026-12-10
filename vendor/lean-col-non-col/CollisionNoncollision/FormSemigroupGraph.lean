module

public import CollisionNoncollision.SemigroupEnergy

/-! Energy contraction of the constructed semigroup in the exact closed graph. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

/-- A normalized variational resolvent contracts the energy coordinate. -/
theorem normalizedResolventSequence_graph_norm_le (μ : Law) (n : ℕ)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    ∃ w : EnergyHilbert μ,
      (normalizedResolventSequence μ n f, w) ∈ closedEnergyHilbertGraph μ ∧ ‖w‖ ≤ ‖v‖ := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let u := normalizedResolventSequence μ n f
  obtain ⟨z, hz, he⟩ := formResolvent_variational μ ha f
  let w := a • z
  have hw : (u, w) ∈ closedEnergyHilbertGraph μ :=
    (closedEnergyHilbertGraph μ).smul_mem a hz
  have hEq (q : ConfigurationL2 μ) (r : EnergyHilbert μ)
      (hqr : (q, r) ∈ closedEnergyHilbertGraph μ) :
      a * ⟪u, q⟫ + ⟪w, r⟫ = a * ⟪f, q⟫ := by
    have h := he q r hqr
    change a * ⟪a • formResolvent μ ha f, q⟫ + ⟪a • z, r⟫ = _
    rw [real_inner_smul_left, real_inner_smul_left (F := EnergyHilbert μ)]
    linear_combination a * h
  have h := hEq (f - u) (v - w) ((closedEnergyHilbertGraph μ).sub_mem hv hw)
  have hCross : 0 ≤ ⟪w, v - w⟫ := by
    have hid : ⟪w, v - w⟫ = a * ⟪f - u, f - u⟫ := by
      rw [inner_sub_left]
      linear_combination h
    rw [hid]
    exact mul_nonneg ha.le (real_inner_self_nonneg (x := f - u))
  have hBound : ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hCross
    exact (by linarith : ‖w‖ ^ 2 ≤ ⟪w, v⟫).trans (real_inner_le_norm (F := EnergyHilbert μ) w v)
  refine ⟨w, hw, ?_⟩
  nlinarith only [hBound, norm_nonneg w, norm_nonneg v]

theorem normalizedResolventSequence_pow_graph_norm_le (μ : Law) (n k : ℕ)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    ∃ w : EnergyHilbert μ,
      (((normalizedResolventSequence μ n) ^ k) f, w) ∈ closedEnergyHilbertGraph μ ∧
        ‖w‖ ≤ ‖v‖ := by
  induction k with
  | zero => exact ⟨v, by simpa using hv, le_rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, hn⟩ := ih
    obtain ⟨z, hz, hb⟩ := normalizedResolventSequence_graph_norm_le μ n hw
    exact ⟨z, by simpa only [pow_succ', mul_apply_eq_comp] using hz, hb.trans hn⟩

/-- Positive Poisson sums preserve the closed graph energy bound. -/
theorem yosidaSemigroup_graph_norm_le (μ : Law) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    ∃ w : EnergyHilbert μ, (yosidaSemigroup μ n t f, w) ∈ closedEnergyHilbertGraph μ ∧
      ‖w‖ ≤ ‖v‖ := by
  let c := t * ((n : ℝ) + 1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  choose w hw hn using fun k => normalizedResolventSequence_pow_graph_norm_le μ n k hv
  let z (k : ℕ) := poissonWeight c k • w k
  have hBound (k : ℕ) : ‖z k‖ ≤ poissonWeight c k * ‖v‖ := by
    rw [show z k = poissonWeight c k • w k from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (poissonWeight_nonneg hc k)]
    exact mul_le_mul_of_nonneg_left (hn k) (poissonWeight_nonneg hc k)
  have hSum := (hasSum_poissonWeight c).mul_right ‖v‖
  rw [one_mul] at hSum
  have hz : Summable z := Summable.of_norm_bounded hSum.summable hBound
  refine ⟨∑' k, z k, ?_, hz.hasSum.norm_le_of_bounded hSum hBound⟩
  have hPair := (hasSum_yosidaSemigroup_apply μ n t f).prodMk hz.hasSum
  apply (isClosed_closedEnergyHilbertGraph μ).mem_of_tendsto hPair
  filter_upwards [] with I
  exact (closedEnergyHilbertGraph μ).sum_mem fun k _ =>
    (closedEnergyHilbertGraph μ).smul_mem (poissonWeight c k) (hw k)

/-- The constructed semigroup contracts the actual closed graph energy,
including at time zero. No additional graph or regularity premise is used. -/
theorem formSemigroup_graph_norm_le (μ : Law) (t : ℝ≥0)
    {f : ConfigurationL2 μ} {v : EnergyHilbert μ}
    (hv : (f, v) ∈ closedEnergyHilbertGraph μ) :
    ∃ w : EnergyHilbert μ, (formSemigroup μ t f, w) ∈ closedEnergyHilbertGraph μ ∧
      ‖w‖ ≤ ‖v‖ := by
  have hClosed := isClosed_exists_graph_norm_le (closedEnergyHilbertGraph μ)
    (isClosed_closedEnergyHilbertGraph μ) ‖v‖
  exact hClosed.mem_of_tendsto (tendsto_yosidaSemigroup_apply μ t f)
    (Eventually.of_forall fun n => yosidaSemigroup_graph_norm_le μ n t.coe_nonneg hv)

end

end CollisionNoncollision

end
