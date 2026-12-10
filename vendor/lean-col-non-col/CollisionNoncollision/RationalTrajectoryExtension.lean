module

public import CollisionNoncollision.RationalFormTransition
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Metrizable.Uniformity
public import CollisionNoncollision.HittingMeasurable

/-! A measurable extension from compact-contained, uniformly continuous
rational observations to actual continuous trajectories. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal NNReal Topology

noncomputable section

theorem exists_rationalNNReal_seq (t : ℝ≥0) :
    ∃ r : ℕ → ℚ≥0, (∀ n, t < rationalNNReal (r n)) ∧
      Tendsto (fun n => rationalNNReal (r n)) atTop (𝓝 t) := by
  obtain ⟨q, _, hq, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  have hqn (n : ℕ) : 0 ≤ q n := by
    exact_mod_cast t.coe_nonneg.trans (hq n).le
  let r (n : ℕ) : ℚ≥0 := ⟨q n, hqn n⟩
  have he (n : ℕ) : rationalNNReal (r n) = (q n : ℝ).toNNReal := by
    apply Subtype.ext
    change (q n : ℝ) = ↑((q n : ℝ).toNNReal)
    exact (Real.coe_toNNReal _ (by exact_mod_cast hqn n)).symm
  refine ⟨r, fun n => ?_, ?_⟩
  · exact hq n
  · simp_rw [he]
    change Tendsto (Real.toNNReal ∘ (fun n => (q n : ℝ))) atTop (𝓝 t)
    simpa only [Real.toNNReal_coe] using ((continuous_real_toNNReal.tendsto (t : ℝ)).comp ht)

def rationalTimeApproximation (t : ℝ≥0) : ℕ → ℚ≥0 :=
  (exists_rationalNNReal_seq t).choose

theorem tendsto_rationalTimeApproximation (t : ℝ≥0) :
    Tendsto (fun n => rationalNNReal (rationalTimeApproximation t n)) atTop (𝓝 t) :=
  (exists_rationalNNReal_seq t).choose_spec.2

theorem lt_rationalTimeApproximation (t : ℝ≥0) (n : ℕ) :
    t < rationalNNReal (rationalTimeApproximation t n) :=
  (exists_rationalNNReal_seq t).choose_spec.1 n

def rationalMesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rationalMesh_pos (n : ℕ) : 0 < rationalMesh n := by unfold rationalMesh; positivity

theorem exists_rationalMesh_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, rationalMesh n < ε :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    : Tendsto rationalMesh atTop (𝓝 0)).eventually (eventually_lt_nhds hε)).exists

section MetricState

variable {E : Type*} [MetricSpace E]

/-- Countably testable compact containment and continuity on each bounded
time interval of the original rational skeleton. -/
def IsContinuousRationalTrajectory (F : ℕ → Set E) (ω : ℚ≥0 → E) : Prop :=
  (∀ m : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0, rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k) ∧
    ∀ m i : ℕ, ∃ j : ℕ, ∀ p q : ℚ≥0,
      rationalNNReal p ≤ (m : ℝ≥0) → rationalNNReal q ≤ (m : ℝ≥0) →
        dist (rationalNNReal p) (rationalNNReal q) < rationalMesh j →
          dist (ω p) (ω q) < rationalMesh i

theorem measurableSet_isContinuousRationalTrajectory [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ℕ → Set E} (hF : ∀ n, MeasurableSet (F n)) :
    MeasurableSet {ω | IsContinuousRationalTrajectory F ω} := by
  have hMass (m k : ℕ) (q : ℚ≥0) : MeasurableSet
      {ω : ℚ≥0 → E | rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k} := by
    by_cases h : rationalNNReal q ≤ (m : ℝ≥0)
    · simp only [h, true_implies]
      exact (measurable_pi_apply q) (hF k)
    · simp [h]
  have hOsc (m i j : ℕ) (p q : ℚ≥0) : MeasurableSet {ω : ℚ≥0 → E |
      rationalNNReal p ≤ (m : ℝ≥0) → rationalNNReal q ≤ (m : ℝ≥0) →
        dist (rationalNNReal p) (rationalNNReal q) < rationalMesh j →
          dist (ω p) (ω q) < rationalMesh i} := by
    by_cases hp : rationalNNReal p ≤ (m : ℝ≥0) <;>
      by_cases hq : rationalNNReal q ≤ (m : ℝ≥0) <;>
        by_cases h : dist (rationalNNReal p) (rationalNNReal q) < rationalMesh j <;>
          simp only [hp, hq, h, true_implies, false_implies, ofPred_true, MeasurableSet.univ]
    exact measurableSet_lt ((measurable_pi_apply p).dist (measurable_pi_apply q)) measurable_const
  have h₁ : MeasurableSet {ω : ℚ≥0 → E |
      ∀ m : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0, rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k} := by
    convert (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun k : ℕ =>
      MeasurableSet.iInter fun q : ℚ≥0 => hMass m k q) using 1
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  have h₂ : MeasurableSet {ω : ℚ≥0 → E |
      ∀ m i : ℕ, ∃ j : ℕ, ∀ p q : ℚ≥0,
        rationalNNReal p ≤ (m : ℝ≥0) → rationalNNReal q ≤ (m : ℝ≥0) →
        dist (rationalNNReal p) (rationalNNReal q) < rationalMesh j →
          dist (ω p) (ω q) < rationalMesh i} := by
    convert (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iInter fun i : ℕ =>
      MeasurableSet.iUnion fun j : ℕ => MeasurableSet.iInter fun p : ℚ≥0 =>
        MeasurableSet.iInter fun q : ℚ≥0 => hOsc m i j p q) using 1
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  exact h₁.inter h₂

variable [Nonempty E]

/-- Continuous reconstruction is a limit of fixed, countable coordinate
observations. The arbitrary value on nonconvergent input is immaterial. -/
def rationalTrajectoryExtend (ω : ℚ≥0 → E) (t : ℝ≥0) : E :=
  limUnder atTop (fun n => ω (rationalTimeApproximation t n))

private theorem eventually_rationalTimeApproximation_le {t : ℝ≥0} {m : ℕ} (ht : t < (m : ℝ≥0)) :
    ∀ᶠ n in atTop, rationalNNReal (rationalTimeApproximation t n) ≤ (m : ℝ≥0) :=
  ((tendsto_rationalTimeApproximation t).eventually (eventually_lt_nhds ht)).mono fun _ h => h.le

theorem tendsto_rationalTrajectoryExtend {F : ℕ → Set E} (hF : ∀ n, IsCompact (F n))
    {ω : ℚ≥0 → E} (hω : IsContinuousRationalTrajectory F ω) (t : ℝ≥0) :
    Tendsto (fun n => ω (rationalTimeApproximation t n)) atTop (𝓝 (rationalTrajectoryExtend ω t)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := hω.1 m
  let r := rationalTimeApproximation t
  have hM : ∀ᶠ n in atTop, rationalNNReal (r n) ≤ (m : ℝ≥0) := eventually_rationalTimeApproximation_le hm
  have hc : CauchySeq (fun n => ω (r n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨i, hi⟩ := exists_rationalMesh_lt hε
    obtain ⟨j, hj⟩ := hω.2 m i
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_rationalTimeApproximation t).cauchySeq
      (rationalMesh j) (rationalMesh_pos j)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hM
    refine ⟨max N M, fun a ha b hb => ?_⟩
    exact (hj (r a) (r b) (hM a ((le_max_right _ _).trans ha))
      (hM b ((le_max_right _ _).trans hb))
      (hN a ((le_max_left _ _).trans ha) b ((le_max_left _ _).trans hb))).trans hi
  have hIn : Filter.map (fun n => ω (r n)) atTop ≤ 𝓟 (F k) :=
    tendsto_principal.mpr (hM.mono fun n hn => hk (r n) hn)
  obtain ⟨x, _, hx⟩ := (hF k).isComplete _ hc hIn
  simpa only [r, rationalTrajectoryExtend] using
    (tendsto_nhds_limUnder (g := fun n => ω (r n)) ⟨x, hx⟩)

theorem rationalTrajectoryExtend_eq {F : ℕ → Set E} (hF : ∀ n, IsCompact (F n))
    {ω : ℚ≥0 → E} (hω : IsContinuousRationalTrajectory F ω) (q : ℚ≥0) :
    rationalTrajectoryExtend ω (rationalNNReal q) = ω q := by
  let t := rationalNNReal q
  obtain ⟨m, hm⟩ := exists_nat_gt t
  have h : Tendsto (fun n => ω (rationalTimeApproximation t n)) atTop (𝓝 (ω q)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i, hi⟩ := exists_rationalMesh_lt hε
    obtain ⟨j, hj⟩ := hω.2 m i
    filter_upwards [eventually_rationalTimeApproximation_le hm,
      Metric.tendsto_nhds.mp (tendsto_rationalTimeApproximation t) _ (rationalMesh_pos j)] with n hn hdist
    exact (hj _ q hn hm.le hdist).trans hi
  exact tendsto_nhds_unique (tendsto_rationalTrajectoryExtend hF hω t) h

theorem continuous_rationalTrajectoryExtend {F : ℕ → Set E} (hF : ∀ n, IsCompact (F n))
    {ω : ℚ≥0 → E} (hω : IsContinuousRationalTrajectory F ω) :
    Continuous (rationalTrajectoryExtend ω) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt t
  obtain ⟨i, hi⟩ := exists_rationalMesh_lt hε
  obtain ⟨j, hj⟩ := hω.2 m i
  have hmR : (t : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let δ := min (rationalMesh j) ((m : ℝ) - (t : ℝ))
  have hδ : 0 < δ := lt_min (rationalMesh_pos j) (sub_pos.mpr hmR)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hd : dist s t < rationalMesh j := hs.trans_le (min_le_left _ _)
  have hsm : s < (m : ℝ≥0) := by
    have hs' : dist s t < (m : ℝ) - (t : ℝ) := hs.trans_le (min_le_right _ _)
    change |(s : ℝ) - (t : ℝ)| < (m : ℝ) - (t : ℝ) at hs'
    exact_mod_cast (show (s : ℝ) < (m : ℝ) by linarith [(abs_lt.mp hs').2])
  have hLim := (tendsto_rationalTrajectoryExtend hF hω s).dist (tendsto_rationalTrajectoryExtend hF hω t)
  apply (le_of_tendsto hLim ?_).trans_lt hi
  have hdLim := (tendsto_rationalTimeApproximation s).dist (tendsto_rationalTimeApproximation t)
  filter_upwards [eventually_rationalTimeApproximation_le hsm, eventually_rationalTimeApproximation_le hm,
    hdLim.eventually (eventually_lt_nhds hd)] with n hs ht hd
  exact (hj _ _ hs ht hd).le

end MetricState

end

end CollisionNoncollision

end
