module

public import CollisionNoncollision.CompactObservationLimits
public import CollisionNoncollision.DyadicJumpDetection
public import CollisionNoncollision.RationalTrajectoryExtension

/-! Recovering one-sided vague limits of compact-contained rational
trajectories from the limits of a countable separating family. -/

@[expose] public section

namespace CollisionNoncollision

open Filter Set
open scoped NNReal Topology

noncomputable section

def rationalRealClock (q : ℚ≥0) : ℝ := (q : ℝ)

@[simp] theorem coe_rationalNNReal_eq_clock (q : ℚ≥0) :
    (rationalNNReal q : ℝ) = rationalRealClock q := rfl

def rationalRight (t : ℝ) : Filter ℚ≥0 := comap rationalRealClock (𝓝[>] t)

def rationalLeft (t : ℝ) : Filter ℚ≥0 := comap rationalRealClock (𝓝[<] t)

def HasRationalStateLimits {E : Type*} [TopologicalSpace E] (ω : ℚ≥0 → E) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∃ x : E, Tendsto ω (rationalRight t) (𝓝 x)) ∧
    ∀ t : ℝ, 0 < t → ∃ x : E, Tendsto ω (rationalLeft t) (𝓝 x)

def RationalTraceAgrees {E : Type*} [TopologicalSpace E] (ω : ℚ≥0 → E) : Prop :=
  ∀ q : ℚ≥0, Tendsto ω (rationalRight (rationalRealClock q)) (𝓝 (ω q))

def RationalHasNoJumps {E : Type*} [TopologicalSpace E] (ω : ℚ≥0 → E) : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ x y : E, Tendsto ω (rationalLeft t) (𝓝 x) →
    Tendsto ω (rationalRight t) (𝓝 y) → x = y

theorem rationalRight_neBot {t : ℝ} (ht : 0 ≤ t) : NeBot (rationalRight t) := by
  have hEq : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  have hT : Tendsto (fun n => rationalRealClock (rationalTimeApproximation t.toNNReal n))
      atTop (𝓝[>] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (NNReal.continuous_coe.tendsto t.toNNReal).comp (tendsto_rationalTimeApproximation t.toNNReal)
      simpa only [Function.comp_def, coe_rationalNNReal_eq_clock, hEq] using h
    · exact Eventually.of_forall fun n => by
        change t < rationalRealClock (rationalTimeApproximation t.toNNReal n)
        calc
          t = ((t.toNNReal : ℝ≥0) : ℝ) := hEq.symm
          _ < rationalRealClock (rationalTimeApproximation t.toNNReal n) :=
            lt_rationalTimeApproximation t.toNNReal n
  exact (tendsto_comap_iff.mpr hT).neBot

theorem rationalLeft_neBot {t : ℝ} (ht : 0 < t) : NeBot (rationalLeft t) :=
  (tendsto_comap_iff.mpr (tendsto_dyadicJumpLeft ht)).neBot

private theorem eventually_mem_of_contains_rational_interval {E : Type*} {ω : ℚ≥0 → E}
    {F : ℕ → Set E} (hω : ∀ m : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0,
      rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k)
    {t : ℝ} {l : Filter ℚ≥0} (hT : Tendsto rationalRealClock l (𝓝 t)) :
    ∃ k, ∀ᶠ q in l, ω q ∈ F k := by
  obtain ⟨m, hm⟩ := exists_nat_gt t
  obtain ⟨k, hk⟩ := hω m
  refine ⟨k, (hT.eventually (eventually_lt_nhds hm)).mono fun q hq => hk q ?_⟩
  exact_mod_cast (show (rationalNNReal q : ℝ) ≤ (m : ℝ) from hq.le)

theorem hasRationalStateLimits_of_compact_probes {E : Type*} [TopologicalSpace E]
    {F : ℕ → Set E} (hF : ∀ k, IsCompact (F k)) (e : ℕ → E → ℝ)
    (he : ∀ k n, ContinuousOn (e n) (F k))
    (hsep : ∀ k, ∀ x ∈ F k, ∀ y ∈ F k, x ≠ y → ∃ n, e n x ≠ e n y)
    {ω : ℚ≥0 → E}
    (hω : ∀ m : ℕ, ∃ k : ℕ, ∀ q : ℚ≥0, rationalNNReal q ≤ (m : ℝ≥0) → ω q ∈ F k)
    (hR : ∀ n (t : ℝ), 0 ≤ t → ∃ a : ℝ, Tendsto (e n ∘ ω) (rationalRight t) (𝓝 a))
    (hL : ∀ n (t : ℝ), 0 < t → ∃ a : ℝ, Tendsto (e n ∘ ω) (rationalLeft t) (𝓝 a)) :
    HasRationalStateLimits ω := by
  constructor
  · intro t ht
    let : NeBot (comap rationalRealClock (𝓝[>] t)) := rationalRight_neBot ht
    obtain ⟨k, hk⟩ := eventually_mem_of_contains_rational_interval hω
      (tendsto_comap.mono_right (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t))
    obtain ⟨x, _, hx⟩ := exists_tendsto_of_compact_of_probe_limits (hF k) hk e (he k) (hsep k)
      (fun n => hR n t ht)
    exact ⟨x, hx⟩
  · intro t ht
    let : NeBot (comap rationalRealClock (𝓝[<] t)) := rationalLeft_neBot ht
    obtain ⟨k, hk⟩ := eventually_mem_of_contains_rational_interval hω
      (tendsto_comap.mono_right (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t))
    obtain ⟨x, _, hx⟩ := exists_tendsto_of_compact_of_probe_limits (hF k) hk e (he k) (hsep k)
      (fun n => hL n t ht)
    exact ⟨x, hx⟩

end

end CollisionNoncollision

end
