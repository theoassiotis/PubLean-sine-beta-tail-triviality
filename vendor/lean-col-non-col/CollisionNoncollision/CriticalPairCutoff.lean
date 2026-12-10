module

public import CollisionNoncollision.CutoffCapacity
public import CollisionNoncollision.PairContinuity
public import CollisionNoncollision.PairMassDecay
public import CollisionNoncollision.PairSmooth

/-! Concrete choices for the spatial and outer cutoffs in (2.3)–(2.5),
and the conditional variational conclusion of Proposition 2.3. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported ContDiff ENNReal Topology

noncomputable section

/-- The spatial cutoff equals one on the smaller closed window and vanishes
outside the larger open window. -/
def spatialWindowCutoff (m r x : ℝ) : ℝ :=
  Real.smoothTransition ((x + r) / (r - m)) * Real.smoothTransition ((r - x) / (r - m))

theorem contDiff_spatialWindowCutoff (m r : ℝ) : ContDiff ℝ ∞ (spatialWindowCutoff m r) := by
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem spatialWindowCutoff_mem_Icc (m r x : ℝ) : spatialWindowCutoff m r x ∈ Icc 0 1 := by
  unfold spatialWindowCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one |>.trans_eq (one_mul 1)⟩

theorem spatialWindowCutoff_zero {m r x : ℝ} (hmr : m < r) (hx : x ∉ window r) :
    spatialWindowCutoff m r x = 0 := by
  rw [window, mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hx | hx
  · simp [spatialWindowCutoff,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show x + r ≤ 0 by linarith) (sub_nonneg.mpr hmr.le))]
  · simp [spatialWindowCutoff,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hx) (sub_nonneg.mpr hmr.le))]

theorem spatialWindowCutoff_one {m r x : ℝ} (hmr : m < r) (hx : x ∈ Icc (-m) m) :
    spatialWindowCutoff m r x = 1 := by
  have hleft : 1 ≤ (x + r) / (r - m) := (le_div_iff₀ (sub_pos.mpr hmr)).mpr (by linarith [hx.1])
  have hright : 1 ≤ (r - x) / (r - m) := (le_div_iff₀ (sub_pos.mpr hmr)).mpr (by linarith [hx.2])
  simp [spatialWindowCutoff, Real.smoothTransition.one_of_one_le hleft,
    Real.smoothTransition.one_of_one_le hright]

theorem hasCompactSupport_spatialWindowCutoff {m r : ℝ} (hmr : m < r) :
    HasCompactSupport (spatialWindowCutoff m r) := by
  have hs : Function.support (spatialWindowCutoff m r) ⊆ window r := by
    intro x hx
    by_contra hn
    exact hx (spatialWindowCutoff_zero hmr hn)
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (hs.trans Ioo_subset_Icc_self) isClosed_Icc)

/-- The outer smooth plateau in (2.3). -/
def outerPairCutoff (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

theorem contDiff_outerPairCutoff : ContDiff ℝ ∞ outerPairCutoff := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem outerPairCutoff_mem_Icc (s : ℝ) : outerPairCutoff s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem outerPairCutoff_zero {s : ℝ} (hs : s ≤ 1 / 2) : outerPairCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem outerPairCutoff_one {s : ℝ} (hs : 1 ≤ s) : outerPairCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

def localizedCollision (m : ℝ) : Set Configuration :=
  {θ | ∃ x ∈ window m, 2 ≤ θ.measure {x}}

theorem collision_eq_iUnion_localizedCollision :
    collision = ⋃ n : ℕ, localizedCollision ((n : ℝ) + 1) := by
  ext θ
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hmem : x ∈ window ((n : ℝ) + 1) := abs_lt.mp (by linarith)
    exact mem_iUnion.mpr ⟨n, x, hmem, hx⟩
  · intro h
    obtain ⟨_, x, _, hx⟩ := mem_iUnion.mp h
    exact ⟨x, hx⟩

def criticalPairCutoff (m r ε : ℝ) : Configuration → ℝ :=
  pairCutoff (spatialWindowCutoff m r) (logarithmicCutoff ε) outerPairCutoff

theorem criticalPairCutoff_localSmooth {m r ε : ℝ} (hr : 0 < r) (hmr : m < r)
    (hε : 0 < ε) (hε1 : ε < 1) : IsLocalSmooth (criticalPairCutoff m r ε) :=
  pairCutoff_localSmooth hr (fun _ hx => spatialWindowCutoff_zero hmr hx)
    (contDiff_spatialWindowCutoff m r) (logarithmicCutoff_contDiff hε hε1) contDiff_outerPairCutoff
    (fun x => (spatialWindowCutoff_mem_Icc m r x).1)
    (fun t => (logarithmicCutoff_mem_Icc ε t).1) outerPairCutoff_mem_Icc

theorem criticalPairCutoff_eq_one {m r ε : ℝ} (hmr : m < r)
    {θ : Configuration} (hθ : θ ∈ localizedCollision m) : criticalPairCutoff m r ε θ = 1 := by
  obtain ⟨x, hx, hxx⟩ := hθ
  exact pairCutoff_eq_one_at_collision (fun _ ht => spatialWindowCutoff_zero hmr ht)
    (spatialWindowCutoff_one hmr ⟨hx.1.le, hx.2.le⟩) (logarithmicCutoff_zero ε)
    (fun _ ht => outerPairCutoff_one ht) hxx

/-- Vague continuity of the actual local cutoff used to make the open
capacity neighborhood in (2.14). -/
theorem continuous_criticalPairCutoff {m r ε : ℝ} (hmr : m < r) (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous (criticalPairCutoff m r ε) := by
  let χ : ℝ →C_c ℝ := ⟨⟨spatialWindowCutoff m r, (contDiff_spatialWindowCutoff m r).continuous⟩,
    hasCompactSupport_spatialWindowCutoff hmr⟩
  let H (p : ℝ × ℝ) := logarithmicCutoff ε (p.1 - p.2)
  have hH : Continuous H := (logarithmicCutoff_contDiff hε hε1).continuous.comp
    (continuous_fst.sub continuous_snd)
  let F : (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup H hH 1 (fun p => by
    have hp := logarithmicCutoff_mem_Icc ε (p.1 - p.2)
    simpa only [H, Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2)
  have hχ : ∀ x, 0 ≤ χ x := fun x => (spatialWindowCutoff_mem_Icc m r x).1
  have hstat := continuous_compactFactorialIntegral χ hχ F
  have he : (fun θ => (pairStatistic (spatialWindowCutoff m r) (logarithmicCutoff ε) θ).toReal) =
      fun θ => ∫ z, χ (z 0) * χ (z 1) * F (z 0, z 1) ∂factorialMeasure θ 2 := by
    funext θ
    have hd : Continuous (fun z : Tuple 2 => χ (z 0) * χ (z 1) * F (z 0, z 1)) :=
      ((χ.continuous.comp (continuous_apply 0)).mul (χ.continuous.comp (continuous_apply 1))).mul
        (F.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
    rw [integral_eq_lintegral_of_nonneg_ae _ hd.measurable.aestronglyMeasurable]
    · rfl
    · exact Eventually.of_forall fun z =>
        mul_nonneg (mul_nonneg (hχ _) (hχ _)) (logarithmicCutoff_mem_Icc ε (z 0 - z 1)).1
  have hs : Continuous (fun θ => (pairStatistic (spatialWindowCutoff m r) (logarithmicCutoff ε) θ).toReal) :=
    he.symm ▸ hstat
  exact contDiff_outerPairCutoff.continuous.comp hs

theorem criticalPairCutoff_l2_tendsto_zero {μ : Law} (hμ : Assumption11 μ) {m r : ℝ}
    (hr : 0 < r) (hmr : m < r) :
    Tendsto (fun ε => l2DistanceSq μ (criticalPairCutoff m r ε) 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨_, ρ, _, hρ, _, hb⟩ := hμ
  obtain ⟨C, _, _, hρlin, _⟩ := hb (-r) r (by linarith)
  refine pairCutoff_l2_tendsto_zero hρ hr.le zero_le_one (le_max_right C 0)
    (fun _ hx => spatialWindowCutoff_zero hmr hx) (contDiff_spatialWindowCutoff m r).continuous.measurable
    (spatialWindowCutoff_mem_Icc m r) contDiff_outerPairCutoff.continuous.measurable
    outerPairCutoff_mem_Icc (fun _ ht => outerPairCutoff_zero ht.2) ?_
  intro x hx y hy hxy
  exact (hρlin x hx y hy hxy).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))

theorem criticalPairCutoff_mem_Icc (m r ε : ℝ) (θ : Configuration) :
    criticalPairCutoff m r ε θ ∈ Icc (0 : ℝ) 1 :=
  outerPairCutoff_mem_Icc ((pairStatistic (spatialWindowCutoff m r) (logarithmicCutoff ε) θ).toReal)

theorem isCore_criticalPairCutoff {μ : Law} {m r ε : ℝ} (hr : 0 < r) (hmr : m < r)
    (hε : 0 < ε) (hε1 : ε < 1) (hE : preEnergy μ (criticalPairCutoff m r ε) < ⊤) :
    IsCore μ (criticalPairCutoff m r ε) := by
  refine ⟨criticalPairCutoff_localSmooth hr hmr hε hε1, ?_, hE⟩
  apply MemLp.of_bound (continuous_criticalPairCutoff hmr hε hε1).aestronglyMeasurable 1
  exact Eventually.of_forall fun θ => by
    have hθ := criticalPairCutoff_mem_Icc m r ε θ
    simpa only [Real.norm_eq_abs, abs_of_nonneg hθ.1] using hθ.2

/-- Proposition 2.3's variational conclusion for the concrete cutoffs, with
the global pre-energy limit (2.15) still an explicit premise. -/
theorem localizedCollision_capacity_zero_of_criticalPairEnergy {μ : Law} (hμ : Assumption11 μ)
    {m r : ℝ} (hr : 0 < r) (hmr : m < r)
    (hE : Tendsto (fun ε => preEnergy μ (criticalPairCutoff m r ε)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    capacity μ (localizedCollision m) = 0 := by
  have hsum : Tendsto (fun ε => preEnergy μ (criticalPairCutoff m r ε) +
      l2DistanceSq μ (criticalPairCutoff m r ε) 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add] using hE.add (criticalPairCutoff_l2_tendsto_zero hμ hr hmr)
  have hlim : Tendsto (fun ε => 4 * (preEnergy μ (criticalPairCutoff m r ε) +
      l2DistanceSq μ (criticalPairCutoff m r ε) 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ≥0∞ => 4 * z) := ENNReal.continuous_const_mul (by norm_num)
    simpa only [Function.comp_def, mul_zero] using (hc.tendsto 0).comp hsum
  have hfinite := hE.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < ⊤ from bot_lt_top))
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), capacity μ (localizedCollision m) ≤
      4 * (preEnergy μ (criticalPairCutoff m r ε) + l2DistanceSq μ (criticalPairCutoff m r ε) 0) := by
    filter_upwards [hfinite, self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hf hε hε1
    have hc := continuous_criticalPairCutoff hmr hε hε1
    exact capacity_le_four_of_continuous_core
      (isCore_criticalPairCutoff hr hmr hε hε1 hf) hc
      (fun _ hθ => criticalPairCutoff_eq_one hmr hθ)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound) bot_le

end

end CollisionNoncollision

end
