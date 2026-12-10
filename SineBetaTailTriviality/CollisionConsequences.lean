module

public import SineBetaTailTriviality.ProofInputs
public import SineBetaTailTriviality.SemigroupErgodicity
public import SineBetaDLR.VagueRootContinuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable local instance collisionVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology
noncomputable local instance collisionPathTopology : TopologicalSpace ConfigurationPath :=
  inferInstanceAs (TopologicalSpace C(ℝ≥0, Configuration))
noncomputable local instance : BorelSpace ConfigurationPath := ⟨rfl⟩

/-- A continuous configuration path visits the target at some nonnegative time. -/
def pathHits (A : Set Configuration) : Set ConfigurationPath := {w | ∃ t, w.at t ∈ A}

theorem collisionTime_lt_iff (w : ConfigurationPath) (r : ℝ≥0∞) :
    collisionTime w < r ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) < r ∧ w.at t ∈ collisionSet := by
  simp only [collisionTime, iInf_lt_iff]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, ht, t.property⟩, fun ⟨t, ht, hHit⟩ => ⟨⟨t, hHit⟩, ht⟩⟩

/-- A finite collision time means that the path hits the multiplicity set. -/
theorem collisionTime_lt_top_iff (w : ConfigurationPath) :
    collisionTime w < ⊤ ↔ w ∈ pathHits collisionSet := by
  simp [collisionTime_lt_iff, pathHits]

/-- An infinite collision time means avoidance at every time, including zero. -/
theorem collisionTime_eq_top_iff (w : ConfigurationPath) :
    collisionTime w = ⊤ ↔ ∀ t : ℝ≥0, w.at t ∉ collisionSet := by
  rw [← not_lt_top_iff, collisionTime_lt_top_iff]
  exact not_exists

theorem collisionTime_eq_zero_of_initial_collision (w : ConfigurationPath)
    (h : w.at 0 ∈ collisionSet) : collisionTime w = 0 := by
  apply le_antisymm _ bot_le
  unfold collisionTime
  exact (iInf_le (fun t : {t : ℝ≥0 // w.at t ∈ collisionSet} => (t.val : ℝ≥0∞)) ⟨0, h⟩).trans_eq
    ENNReal.coe_zero

theorem PaperDiffusion.ae_collisionTime_eq_zero_of_initial_collision {P : PointProcess}
    (X : PaperDiffusion P) (γ : Configuration) (hγ : γ ∉ X.exceptional) (h : γ ∈ collisionSet) :
    ∀ᵐ w ∂X.law γ, collisionTime w = 0 := by
  filter_upwards [X.starts γ hγ] with w hw
  exact collisionTime_eq_zero_of_initial_collision w (hw ▸ h)

private noncomputable def probeRadius (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem probeRadius_pos (n : ℕ) : 0 < probeRadius n := by
  unfold probeRadius
  positivity

private theorem probeRadius_antitone : Antitone probeRadius := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

private theorem tendsto_probeRadius : Tendsto probeRadius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem iInter_probe_closedBall (x : ℝ) :
    (⋂ n : ℕ, Metric.closedBall x (probeRadius n)) = {x} := by
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    apply dist_eq_zero.mp
    exact le_antisymm (ge_of_tendsto tendsto_probeRadius
      (Eventually.of_forall fun n => Metric.mem_closedBall.mp (mem_iInter.mp hy n))) dist_nonneg
  · rintro (rfl : y = x)
    exact mem_iInter.mpr fun n => Metric.mem_closedBall_self (probeRadius_pos n).le

private noncomputable def atomProbe (n : ℕ) (y : ℝ) : ℝ :=
  (thickenedIndicator (probeRadius_pos n) ({0} : Set ℝ) y : ℝ)

private theorem continuous_atomProbe (n : ℕ) : Continuous (atomProbe n) :=
  NNReal.continuous_coe.comp (thickenedIndicator (probeRadius_pos n) ({0} : Set ℝ)).continuous

private theorem atomProbe_compactSupport (n : ℕ) : HasCompactSupport (atomProbe n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (probeRadius n))
  intro y hy
  by_contra h
  apply hy
  simp only [atomProbe, NNReal.coe_eq_zero]
  apply thickenedIndicator_zero (probeRadius_pos n)
  rw [Metric.thickening_singleton]
  exact fun h' => h (Metric.ball_subset_closedBall h')

private theorem atomProbe_nonneg (n : ℕ) (y : ℝ) : 0 ≤ atomProbe n y := NNReal.coe_nonneg _

private theorem atomProbe_le_one (n : ℕ) (y : ℝ) : atomProbe n y ≤ 1 := by
  exact_mod_cast thickenedIndicator_le_one (probeRadius_pos n) ({0} : Set ℝ) y

private theorem atomProbe_zero_eq_one (n : ℕ) : atomProbe n 0 = 1 := by
  change ((thickenedIndicator (probeRadius_pos n) ({0} : Set ℝ) 0 : ℝ≥0) : ℝ) = 1
  rw [thickenedIndicator_one (probeRadius_pos n) ({0} : Set ℝ) (mem_singleton 0)]
  norm_cast

private theorem atomProbe_bounds (γ : Configuration) (x : ℝ) (n : ℕ) :
    γ.measure.real {x} ≤ (∫ y, atomProbe n (y - x) ∂γ.measure) ∧
      (∫ y, atomProbe n (y - x) ∂γ.measure) ≤ γ.measure.real (Metric.closedBall x (probeRadius n)) := by
  let g := fun y : ℝ => atomProbe n (y - x)
  let B := Metric.closedBall x (probeRadius n)
  have hNonneg : 0 ≤ᵐ[γ.measure] ({x} : Set ℝ).indicator (1 : ℝ → ℝ) :=
    ae_of_all _ (fun y => by by_cases hy : y = x <;> simp [hy])
  have hInt : Integrable g γ.measure :=
    ((continuous_atomProbe n).comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      ((atomProbe_compactSupport n).comp_homeomorph (Homeomorph.subRight x))
  have hLower : ({x} : Set ℝ).indicator (1 : ℝ → ℝ) ≤ᵐ[γ.measure] g := by
    apply ae_of_all _
    intro y
    by_cases hy : y = x
    · simp [hy, g, atomProbe_zero_eq_one]
    · simpa [hy] using atomProbe_nonneg n (y - x)
  have hUpper (y : ℝ) : g y ≤ B.indicator (1 : ℝ → ℝ) y := by
    by_cases hy : y ∈ B
    · simpa [hy] using atomProbe_le_one n (y - x)
    · have hy' : y - x ∉ Metric.thickening (probeRadius n) ({0} : Set ℝ) := by
        rw [Metric.thickening_singleton, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact fun hdist => hy (by simpa [B, Metric.mem_closedBall, Real.dist_eq] using hdist.le)
      have hg : g y = 0 := by
        change ((thickenedIndicator (probeRadius_pos n) ({0} : Set ℝ) (y - x) : ℝ≥0) : ℝ) = 0
        rw [thickenedIndicator_zero (probeRadius_pos n) ({0} : Set ℝ) hy']
        norm_cast
      simp only [hg, indicator_of_notMem hy, le_refl]
  have hBMeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBInt : Integrable (B.indicator (1 : ℝ → ℝ)) γ.measure :=
    (integrableOn_const (γ.measure_ne_top_of_bounded hBMeas Metric.isBounded_closedBall)).integrable_indicator hBMeas
  constructor
  · rw [← integral_indicator_one (measurableSet_singleton x)]
    exact integral_mono_of_nonneg hNonneg hInt hLower
  · rw [← integral_indicator_one hBMeas]
    exact integral_mono hInt hBInt hUpper

/-- Occupancy of a moving site by at least two particles is closed in the vague topology. -/
theorem isClosed_collisionSite : IsClosed {p : Configuration × ℝ | 2 ≤ p.1.measure {p.2}} := by
  have hEq : {p : Configuration × ℝ | 2 ≤ p.1.measure {p.2}} =
      ⋂ n : ℕ, {p : Configuration × ℝ | (2 : ℝ) ≤ ∫ y, atomProbe n (y - p.2) ∂p.1.measure} := by
    ext ⟨γ, x⟩
    simp only [mem_iInter, mem_ofPred_eq]
    change 2 ≤ γ.measure {x} ↔ ∀ n : ℕ, (2 : ℝ) ≤ ∫ y, atomProbe n (y - x) ∂γ.measure
    have hSing := γ.measure_ne_top_of_bounded (measurableSet_singleton x) Bornology.isBounded_singleton
    have hBalls (n : ℕ) : γ.measure (Metric.closedBall x (probeRadius n)) ≠ ⊤ :=
      γ.measure_ne_top_of_bounded Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall
    constructor
    · intro h n
      exact (by simpa [measureReal_def] using ENNReal.toReal_mono hSing h :
        (2 : ℝ) ≤ γ.measure.real {x}).trans (atomProbe_bounds γ x n).1
    · intro h
      have hMeasure (n : ℕ) : (2 : ℝ≥0∞) ≤ γ.measure (Metric.closedBall x (probeRadius n)) :=
        (ENNReal.toReal_le_toReal (by norm_num) (hBalls n)).mp
          (by simpa [measureReal_def] using (h n).trans (atomProbe_bounds γ x n).2)
      have hAnti : Antitone (fun n => Metric.closedBall x (probeRadius n)) :=
        fun _ _ hn => Metric.closedBall_subset_closedBall (probeRadius_antitone hn)
      rw [← iInter_probe_closedBall x,
        hAnti.measure_iInter (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
          ⟨0, hBalls 0⟩]
      exact le_iInf hMeasure
  rw [hEq]
  exact isClosed_iInter fun n => isClosed_le continuous_const
    (Configuration.continuous_integral_shifted_test (continuous_atomProbe n) (atomProbe_compactSupport n))

/-- Collision sites restricted to a compact spatial set give a closed set of configurations. -/
theorem isClosed_collisionSetWithin {K : Set ℝ} (hK : IsCompact K) :
    IsClosed {γ : Configuration | ∃ x ∈ K, 2 ≤ γ.measure {x}} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let s := {p : Configuration × K | (2 : ℝ≥0∞) ≤ p.1.measure {p.2.val}}
  have hs : IsClosed s := isClosed_collisionSite.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hImage : Prod.fst '' s = {γ : Configuration | ∃ x ∈ K, 2 ≤ γ.measure {x}} := by
    ext γ
    constructor
    · rintro ⟨⟨_, x⟩, hx, rfl⟩
      exact ⟨x.val, x.property, hx⟩
    · rintro ⟨x, hx, hmass⟩
      exact ⟨(γ, ⟨x, hx⟩), hmass, rfl⟩
  rw [← hImage]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem collisionSet_eq_iUnion : collisionSet =
    ⋃ n : ℕ, {γ : Configuration | ∃ x ∈ Icc (-(n : ℝ)) n, 2 ≤ γ.measure {x}} := by
  ext γ
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, x, abs_le.mp hn, hx⟩
  · intro h
    obtain ⟨_, x, _, hx⟩ := mem_iUnion.mp h
    exact ⟨x, hx⟩

theorem measurableSet_collisionSet : MeasurableSet collisionSet := by
  rw [collisionSet_eq_iUnion]
  exact MeasurableSet.iUnion fun _ => (isClosed_collisionSetWithin isCompact_Icc).measurableSet

theorem continuous_configurationPath_at :
    Continuous (fun p : ConfigurationPath × ℝ≥0 => p.1.at p.2) := by
  change Continuous (fun p : C(ℝ≥0, Configuration) × ℝ≥0 => p.1 p.2)
  exact continuous_eval

theorem measurable_configurationPath_at (t : ℝ≥0) :
    Measurable (fun w : ConfigurationPath => w.at t) :=
  (continuous_configurationPath_at.comp (continuous_id.prodMk continuous_const)).measurable

/-- Hitting a closed set during a compact time interval is a closed path event. -/
theorem isClosed_pathHitsWithin {A : Set Configuration} (hA : IsClosed A) (r : ℝ≥0) :
    IsClosed {w : ConfigurationPath | ∃ t ∈ Icc 0 r, w.at t ∈ A} := by
  let J := Icc (0 : ℝ≥0) r
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let s := {p : ConfigurationPath × J | p.1.at p.2.val ∈ A}
  have hs : IsClosed s := hA.preimage
    (continuous_configurationPath_at.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hImage : Prod.fst '' s = {w : ConfigurationPath | ∃ t ∈ Icc 0 r, w.at t ∈ A} := by
    ext w
    constructor
    · rintro ⟨⟨_, t⟩, ht, rfl⟩
      exact ⟨t.val, t.property, ht⟩
    · rintro ⟨t, ht, hHit⟩
      exact ⟨(w, ⟨t, ht⟩), hHit, rfl⟩
  rw [← hImage]
  exact isClosedMap_fst_of_compactSpace _ hs

/-- The finite hitting event of a countable union of closed sets is Borel. -/
theorem measurableSet_pathHits_iUnion_closed {A : ℕ → Set Configuration} (hA : ∀ n, IsClosed (A n)) :
    MeasurableSet (pathHits (⋃ n, A n)) := by
  have hUnion : pathHits (⋃ n, A n) =
      ⋃ (m : ℕ) (n : ℕ), {w : ConfigurationPath | ∃ t ∈ Icc 0 (m : ℝ≥0), w.at t ∈ A n} := by
    ext w
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      obtain ⟨m, hm⟩ := exists_nat_ge t
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨n, t, ⟨zero_le, hm⟩, hn⟩⟩
    · intro hw
      obtain ⟨m, hm⟩ := mem_iUnion.mp hw
      obtain ⟨n, t, _, ht⟩ := mem_iUnion.mp hm
      exact ⟨t, mem_iUnion.mpr ⟨n, ht⟩⟩
  rw [hUnion]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n =>
    (isClosed_pathHitsWithin (hA n) m).measurableSet

theorem measurableSet_pathHits_collisionSet : MeasurableSet (pathHits collisionSet) := by
  rw [collisionSet_eq_iUnion]
  exact measurableSet_pathHits_iUnion_closed fun _ => isClosed_collisionSetWithin isCompact_Icc

/-- The first collision time is Borel, using closed events on compact time intervals
with rational upper bounds to describe each strict sublevel. -/
theorem measurable_collisionTime : Measurable collisionTime := by
  apply measurable_of_Iio
  intro r
  let A (n : ℕ) := {γ : Configuration | ∃ x ∈ Icc (-(n : ℝ)) n, 2 ≤ γ.measure {x}}
  have hEq : collisionTime ⁻¹' Iio r =
      ⋃ q : ℚ, ⋃ (_ : (Real.toNNReal (q : ℝ) : ℝ≥0∞) < r),
        ⋃ n : ℕ, {w : ConfigurationPath | ∃ t ∈ Icc 0 (Real.toNNReal (q : ℝ)), w.at t ∈ A n} := by
    ext w
    constructor
    · intro hw
      obtain ⟨t, ht, hHit⟩ := (collisionTime_lt_iff w r).mp hw
      obtain ⟨q, _, htq, hqr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp ht
      rw [collisionSet_eq_iUnion] at hHit
      obtain ⟨n, hn⟩ := mem_iUnion.mp hHit
      exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqr, mem_iUnion.mpr
        ⟨n, t, ⟨zero_le, ENNReal.coe_le_coe.mp htq.le⟩, hn⟩⟩⟩
    · intro hw
      obtain ⟨q, hq⟩ := mem_iUnion.mp hw
      obtain ⟨hqr, h⟩ := mem_iUnion.mp hq
      obtain ⟨n, t, ht, hn⟩ := mem_iUnion.mp h
      refine (collisionTime_lt_iff w r).mpr ⟨t, (ENNReal.coe_le_coe.mpr ht.2).trans_lt hqr, ?_⟩
      rw [collisionSet_eq_iUnion]
      exact mem_iUnion.mpr ⟨n, hn⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun n =>
    (isClosed_pathHitsWithin (isClosed_collisionSetWithin (K := Icc (-(n : ℝ)) n) isCompact_Icc)
      (Real.toNNReal (q : ℝ))).measurableSet

theorem measurableSet_collisionTime_lt_top :
    MeasurableSet {w : ConfigurationPath | collisionTime w < ⊤} :=
  measurable_collisionTime measurableSet_Iio

theorem measurableSet_collisionTime_eq_top :
    MeasurableSet {w : ConfigurationPath | collisionTime w = ⊤} :=
  measurable_collisionTime (measurableSet_singleton ⊤)

/-- The polarity theorem needed for a properly associated diffusion, with the
exceptional set explicitly excluded in the quasi-everywhere conclusion. -/
def CapacityPolarityFor {P : PointProcess} (X : PaperDiffusion P) : Prop :=
  ∀ A : Set Configuration, MeasurableSet A → MeasurableSet (pathHits A) → capacity P A = 0 →
    QuasiEverywhere P (fun γ => γ ∉ X.exceptional ∧ X.law γ (pathHits A) = 0)

/-- Positive-capacity hitting for the irreducible recurrent form. The constant-one
zero-energy premise is the recurrence criterion needed on a finite invariant measure. -/
def PositiveCapacityHittingFor {P : PointProcess} (X : PaperDiffusion P) : Prop :=
  FormIrreducible P → ClosedEnergyGraph P (Lp.const 2 (P : Measure Configuration) 1) 0 →
    ∀ A : Set Configuration, MeasurableSet A → MeasurableSet (pathHits A) → 0 < capacity P A →
      QuasiEverywhere P (fun γ => γ ∉ X.exceptional ∧ X.law γ (pathHits A) = 1)

/-- Monotonicity of the outer capacity defining the local meaning of quasi-everywhere. -/
theorem capacity_mono (P : PointProcess) {A B : Set Configuration} (hAB : A ⊆ B) :
    capacity P A ≤ capacity P B := by
  unfold capacity
  refine le_iInf fun O => le_iInf fun hO => le_iInf fun hBO => ?_
  exact iInf_le_of_le O (iInf_le_of_le hO (iInf_le _ (hAB.trans hBO)))

theorem QuasiEverywhere.imp {P : PointProcess} {p q : Configuration → Prop}
    (hp : QuasiEverywhere P p) (hpq : ∀ γ, p γ → q γ) : QuasiEverywhere P q := by
  have hSub : {γ | ¬ q γ} ⊆ {γ | ¬ p γ} := fun γ hq h => hq (hpq γ h)
  unfold QuasiEverywhere at hp ⊢
  exact le_antisymm ((capacity_mono P hSub).trans_eq hp) bot_le

/-- Corollary 1.4, conditional on the capacity dichotomy and the general
capacity theorems for the constructed diffusion. -/
theorem corollary_1_4_of_capacity_and_hitting
    (hExists : AssociatedDiffusionExists) (hCapacity : SineCollisionCapacity)
    (hIrreducible : ∀ (β : ℝ) (hβ : 0 < β), β < 1 → FormIrreducible (sineBetaLaw β hβ))
    (hHitting : ∀ (β : ℝ) (hβ : 0 < β) (X : PaperDiffusion (sineBetaLaw β hβ)),
      PositiveCapacityHittingFor X)
    (hPolarity : ∀ (β : ℝ) (hβ : 0 < β) (X : PaperDiffusion (sineBetaLaw β hβ)), CapacityPolarityFor X) :
    corollary_1_4 := by
  intro β hβ
  refine ⟨hExists β hβ, ?_⟩
  intro X
  constructor
  · intro hSubcritical
    have hPositive : 0 < capacity (sineBetaLaw β hβ) collisionSet :=
      pos_iff_ne_zero.mpr fun hZero => (not_le.mpr hSubcritical) ((hCapacity β hβ).mp hZero)
    have h := hHitting β hβ X (hIrreducible β hβ hSubcritical)
      (closedEnergyGraph_const (sineBetaLaw β hβ) 1) collisionSet measurableSet_collisionSet
      measurableSet_pathHits_collisionSet hPositive
    have hEvent : {w : ConfigurationPath | collisionTime w < ⊤} = pathHits collisionSet :=
      Set.ext collisionTime_lt_top_iff
    simpa only [hEvent] using h
  · intro hSupercritical
    have h := hPolarity β hβ X collisionSet measurableSet_collisionSet
      measurableSet_pathHits_collisionSet ((hCapacity β hβ).mpr hSupercritical)
    apply h.imp
    intro γ hγ
    refine ⟨hγ.1, ?_⟩
    let : IsMarkovKernel X.law := X.probability
    have hEvent : {w : ConfigurationPath | collisionTime w = ⊤} = (pathHits collisionSet)ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_compl_iff, ← collisionTime_lt_top_iff, not_lt_top_iff]
    rw [hEvent, measure_compl measurableSet_pathHits_collisionSet (measure_ne_top _ _),
      measure_univ, hγ.2, tsub_zero]

end SineBetaTailTriviality

end
