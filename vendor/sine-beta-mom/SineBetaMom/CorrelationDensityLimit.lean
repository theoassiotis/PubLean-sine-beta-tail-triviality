module

public import SineBetaMom.CorrelationLimit
public import SineBetaMom.FiniteFactorial
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace SineBetaMom

/-- Ordered, distinct tuples of points in a realization of the sine process. -/
def phaseOrderedDistinctTuples {m : ℕ} (S : PhaseModel) (ω : S.Sample) : Set (Angles m) :=
  {x | Function.Injective x ∧ ∀ i, x i ∈ phasePoints S ω}

noncomputable def phaseFactorialTest {m : ℕ} {S : PhaseModel}
    (κ : Kernel S.Sample (Angles m)) (f : C_c(Angles m, ℝ≥0)) (ω : S.Sample) : ℝ :=
  (∫⁻ x, (f x : ℝ≥0∞) ∂κ ω).toReal

/-- The finite ordered test statistic, in the coordinate scale used in §2. -/
noncomputable def finiteCorrelationTest {m N : ℕ} (f : C_c(Angles m, ℝ≥0))
    (θ : Angles N) : ℝ :=
  finiteFactorialSum θ (fun x => (f x : ℝ))

/-- The Sineβ local limit for ordered factorial tests in Proposition 2.15.
The weak convergence is written against bounded continuous scalar tests.
The kernel realizes counting on ordered tuples of distinct points. -/
structure SineBetaFactorialLocalLimit (β : ℝ) (m : ℕ) (S : PhaseModel) where
  kernel : Kernel S.Sample (Angles m)
  realizes : ∀ᵐ ω ∂S.law,
    kernel ω = (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω)
  testConvergence : ∀ (f : C_c(Angles m, ℝ≥0)) (g : BoundedContinuousFunction ℝ ℝ),
    Tendsto (fun N : ℕ => ∫ θ, g (finiteCorrelationTest (N := N) f θ) ∂circularLaw β N)
      atTop (𝓝 (∫ ω, g (phaseFactorialTest kernel f ω) ∂S.law))

/-- The square moment bound used to pass from weak convergence to expectation
convergence in Proposition 2.15. -/
def FiniteCorrelationTestSquareBound (β : ℝ) (m : ℕ) : Prop :=
  ∀ f : C_c(Angles m, ℝ≥0), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    Integrable (fun θ => finiteCorrelationTest (N := N) f θ ^ (2 : ℕ)) (circularLaw β N) ∧
      (∫ θ, finiteCorrelationTest (N := N) f θ ^ (2 : ℕ) ∂circularLaw β N) ≤ C

/-- The finite factorial measure identity tested against nonnegative continuous
functions of compact support. -/
def FiniteCorrelationTestIdentity (β : ℝ) (m : ℕ) : Prop :=
  ∀ N : ℕ, m < N → ∀ f : C_c(Angles m, ℝ≥0),
    (∫ θ, finiteCorrelationTest (N := N) f θ ∂circularLaw β N) =
      ∫ x, (f x : ℝ) * finiteScaledCorrelation β N m x

/-- Counting measure agrees with extended cardinality for every set. -/
theorem measure_count_eq_encard {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (A : Set X) : (Measure.count : Measure X) A = A.encard.toENNReal := by
  by_cases h : A.Finite
  · rw [Measure.count_apply_finite A h]
    simp [h.encard_eq_coe_toFinset_card]
  · rw [Measure.count_apply_infinite h, Set.Infinite.encard_eq h]
    rfl

private theorem phaseTuple_rectangle {m : ℕ} {S : PhaseModel} (ω : S.Sample)
    (A : Fin m → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hDisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ((Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω))
        (Set.pi Set.univ A) = ∏ i, pointCount S (A i) ω := by
  have hSet :
      Set.pi Set.univ A ∩ phaseOrderedDistinctTuples S ω =
        Set.pi Set.univ (fun i => phasePoints S ω ∩ A i) := by
    ext x
    constructor
    · intro hx
      exact mem_univ_pi.mpr (fun i => ⟨hx.2.2 i, mem_univ_pi.mp hx.1 i⟩)
    · intro hx
      refine ⟨mem_univ_pi.mpr (fun i => (mem_univ_pi.mp hx i).2), ?_⟩
      refine ⟨?_, fun i => (mem_univ_pi.mp hx i).1⟩
      intro i j heq
      by_contra hne
      have hi := (mem_univ_pi.mp hx i).2
      have hj := (mem_univ_pi.mp hx j).2
      rw [← heq] at hj
      exact Set.disjoint_left.mp (hDisj hne) hi hj
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hA), hSet, measure_count_eq_encard,
    Set.encard_pi_eq_prod_encard]
  change ENat.toENNRealRingHom (∏ i, (phasePoints S ω ∩ A i).encard) = _
  rw [map_prod]
  rfl

private theorem kernel_bind_rectangle {β : ℝ} {m : ℕ} {S : PhaseModel}
    (C : SineBetaFactorialLocalLimit β m S) (A : Fin m → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hDisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (S.law.bind C.kernel) (Set.pi Set.univ A) = ∫⁻ ω, ∏ i, pointCount S (A i) ω ∂S.law := by
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) C.kernel.measurable.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [C.realizes] with ω hω
  rw [hω, phaseTuple_rectangle ω A hA hDisj]

private theorem kernel_ae_finiteOnCompacts {β : ℝ} {m : ℕ} {S : PhaseModel}
    (C : SineBetaFactorialLocalLimit β m S) (hS : IsPhaseModel S β 0) :
    ∀ᵐ ω ∂S.law, IsFiniteMeasureOnCompacts (C.kernel ω) := by
  obtain ⟨_, _, _, _, _, _, _, hLoc⟩ := hS
  filter_upwards [C.realizes, hLoc] with ω hω hLocω
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Angles m)).mp hK.isBounded
  have hSub : K ∩ phaseOrderedDistinctTuples S ω ⊆
      Set.pi Set.univ (fun _ : Fin m => phasePoints S ω ∩ Icc (-R) R) := by
    intro x hx
    apply mem_univ_pi.mpr
    intro i
    refine ⟨hx.2.2 i, ?_⟩
    have hNorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx.1
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hNorm)
  have hFin := (Set.Finite.pi (fun _ : Fin m => hLocω.2 R)).subset hSub
  rw [hω, Measure.restrict_apply hK.measurableSet, Measure.count_apply_finite _ hFin]
  exact ENNReal.natCast_lt_top _

private theorem measurable_phaseFactorialTest {m : ℕ} {S : PhaseModel}
    (κ : Kernel S.Sample (Angles m)) (f : C_c(Angles m, ℝ≥0)) :
    Measurable (phaseFactorialTest κ f) :=
  (show Measurable (fun x => (f x : ℝ≥0∞)) from
    ENNReal.continuous_coe.measurable.comp f.continuous.measurable).lintegral_kernel.ennreal_toReal

private theorem continuous_finiteCorrelationTest {m N : ℕ} (f : C_c(Angles m, ℝ≥0)) :
    Continuous (finiteCorrelationTest (N := N) f) :=
  continuous_finiteFactorialSum (NNReal.continuous_coe.comp f.continuous)

/-- The bounded-continuous-test local-limit input yields weak convergence
of the factorial statistic laws in Mathlib. -/
theorem SineBetaFactorialLocalLimit.tendstoInDistribution {β : ℝ} {m : ℕ} {S : PhaseModel}
    [∀ N, IsProbabilityMeasure (circularLaw β N)] [IsProbabilityMeasure S.law]
    (L : SineBetaFactorialLocalLimit β m S) (f : C_c(Angles m, ℝ≥0)) :
    TendstoInDistribution (fun N => finiteCorrelationTest (N := N) f) atTop
      (phaseFactorialTest L.kernel f) (circularLaw β) S.law :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ => (continuous_finiteCorrelationTest f).measurable.aemeasurable)
    (measurable_phaseFactorialTest L.kernel f).aemeasurable).mpr (L.testConvergence f)

private noncomputable def clippedSquare (n : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (x ^ (2 : ℕ)) (n : ℝ), (continuous_id.pow 2).min continuous_const⟩
    (n : ℝ) (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have hf (t : ℝ) : 0 ≤ min (t ^ (2 : ℕ)) (n : ℝ) := le_min (sq_nonneg t) (Nat.cast_nonneg n)
      dsimp
      constructor <;> linarith [hf x, hf y, min_le_right (x ^ (2 : ℕ)) (n : ℝ),
        min_le_right (y ^ (2 : ℕ)) (n : ℝ)])

private theorem integrable_clippedSquare_comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (n : ℕ) :
    Integrable (fun ω => clippedSquare n (X ω)) μ := by
  refine Integrable.of_bound ((clippedSquare n).continuous.measurable.comp hX).aestronglyMeasurable
    (n : ℝ) (Eventually.of_forall fun ω => ?_)
  change ‖min (X ω ^ (2 : ℕ)) (n : ℝ)‖ ≤ n
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg n))]
  exact min_le_right _ _

private theorem sqMoment_of_bounded_weak_tests {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ N, MeasurableSpace (Ω N)] [MeasurableSpace Ω'] {μ : (N : ℕ) → Measure (Ω N)}
    {ν : Measure Ω'} [∀ N, IsFiniteMeasure (μ N)] [IsFiniteMeasure ν]
    {X : (N : ℕ) → Ω N → ℝ} {Y : Ω' → ℝ}
    (hX : ∀ N, Measurable (X N)) (hY : Measurable Y)
    (hLaw : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, g (X N ω) ∂μ N) atTop (𝓝 (∫ ω, g (Y ω) ∂ν)))
    {D : ℝ} (hD : 0 ≤ D)
    (hBounds : ∀ᶠ N in atTop, Integrable (fun ω => X N ω ^ (2 : ℕ)) (μ N) ∧
      (∫ ω, X N ω ^ (2 : ℕ) ∂μ N) ≤ D) :
    Integrable (fun ω => Y ω ^ (2 : ℕ)) ν ∧ (∫ ω, Y ω ^ (2 : ℕ) ∂ν) ≤ D := by
  have hg_nonneg (n : ℕ) (x : ℝ) : 0 ≤ clippedSquare n x := le_min (sq_nonneg x) (Nat.cast_nonneg n)
  have hg_le (n : ℕ) (x : ℝ) : clippedSquare n x ≤ x ^ (2 : ℕ) := min_le_left _ _
  have limitClip (n : ℕ) : (∫ ω, clippedSquare n (Y ω) ∂ν) ≤ D := by
    apply le_of_tendsto (hLaw (clippedSquare n))
    filter_upwards [hBounds] with N hN
    have hint := integrable_clippedSquare_comp (μ := μ N) (hX N) n
    exact (integral_mono hint hN.1 (fun ω => hg_le n (X N ω))).trans hN.2
  have H (ω : Ω') : ENNReal.ofReal (Y ω ^ (2 : ℕ)) =
      ⨆ n : ℕ, ENNReal.ofReal (clippedSquare n (Y ω)) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (hg_le n _))
    obtain ⟨n, hn⟩ := exists_nat_ge (Y ω ^ (2 : ℕ))
    exact le_iSup_of_le n (by change _ ≤ ENNReal.ofReal (min (Y ω ^ (2 : ℕ)) n); rw [min_eq_left hn])
  have hMeas (n : ℕ) :
      Measurable (fun ω => ENNReal.ofReal (clippedSquare n (Y ω))) :=
    ((clippedSquare n).continuous.measurable.comp hY).ennreal_ofReal
  have hMon : Monotone (fun n : ℕ => fun ω => ENNReal.ofReal (clippedSquare n (Y ω))) := by
    intro n k hnk ω
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnk))
  have hLin : (∫⁻ ω, ENNReal.ofReal (Y ω ^ (2 : ℕ)) ∂ν) ≤ ENNReal.ofReal D := by
    simp_rw [H]
    rw [lintegral_iSup hMeas hMon]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_clippedSquare_comp hY n) (Eventually.of_forall (fun ω => hg_nonneg n (Y ω)))]
    exact ENNReal.ofReal_le_ofReal (limitClip n)
  have hInt := (lintegral_ofReal_ne_top_iff_integrable (hY.pow_const (2 : ℕ)).aestronglyMeasurable
    (Eventually.of_forall (fun ω => sq_nonneg (Y ω)))).mp ((hLin.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hInt, (ENNReal.ofReal_le_ofReal_iff hD).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun ω => sq_nonneg (Y ω)))]
  exact hLin

private theorem tendsto_phaseFactorialTestIntegral {β : ℝ} {m : ℕ} {S : PhaseModel}
    (C : SineBetaFactorialLocalLimit β m S) (hβ : 0 < β) (hS : IsPhaseModel S β 0)
    (hSq : FiniteCorrelationTestSquareBound β m) (f : C_c(Angles m, ℝ≥0)) :
    Integrable (phaseFactorialTest C.kernel f) S.law ∧
      Tendsto (fun N : ℕ => ∫ θ, finiteCorrelationTest (N := N) f θ ∂circularLaw β N)
        atTop (𝓝 (∫ ω, phaseFactorialTest C.kernel f ω ∂S.law)) := by
  have := hS.1
  have hProb (N : ℕ) := circularLaw_isProbabilityMeasure hβ.le N
  let X (N : ℕ) := finiteCorrelationTest (N := N) f
  let Y := phaseFactorialTest C.kernel f
  have hY : Measurable Y := measurable_phaseFactorialTest C.kernel f
  have hX (N : ℕ) : Measurable (X N) := (continuous_finiteCorrelationTest f).measurable
  have hY₀ (ω : S.Sample) : 0 ≤ Y ω := ENNReal.toReal_nonneg
  have hX₀ (N : ℕ) (θ : Angles N) : 0 ≤ X N θ := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  obtain ⟨D, hD, hBounds⟩ := hSq f
  have hLaw := C.testConvergence f
  obtain ⟨hYSq, hDY⟩ := sqMoment_of_bounded_weak_tests hX hY hLaw hD hBounds
  have hYY := integrable_rpow_of_higherMoment hY.aemeasurable hY₀
    (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)
    (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hYSq)
  refine ⟨by simpa only [Real.rpow_one] using hYY, ?_⟩
  have H := tendsto_integral_rpow_of_bounded_higherMoment (fun N => (hX N).aemeasurable)
    hY.aemeasurable hX₀ hY₀ hLaw (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    (hBounds.mono fun N hN => by simpa only [← Real.rpow_natCast, Nat.cast_ofNat, X] using hN.1)
    (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hYSq)
    (hBounds.mono fun N hN => by simpa only [← Real.rpow_natCast, Nat.cast_ofNat, X] using hN.2)
    (by simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hDY)
  simpa only [Real.rpow_one] using H

private noncomputable def nnrealCompactTestToReal {m : ℕ} (f : C_c(Angles m, ℝ≥0)) :
    C_c(Angles m, ℝ) :=
  ⟨⟨fun x => f x, NNReal.continuous_coe.comp f.continuous⟩, by
    have hSupport : Function.support (fun x => (f x : ℝ)) = Function.support f := by
      ext x
      simp [Function.mem_support]
    change IsCompact (closure (Function.support (fun x => (f x : ℝ))))
    rw [hSupport]
    exact f.hasCompactSupport⟩
private theorem integrable_nnreal_compactTest {m : ℕ} (f : C_c(Angles m, ℝ≥0))
    (μ : Measure (Angles m)) [IsLocallyFiniteMeasure μ] :
    Integrable (fun x => (f x : ℝ)) μ :=
  (nnrealCompactTestToReal f).integrable

private theorem integral_meanFactorialMeasure {β : ℝ} {m : ℕ} {S : PhaseModel}
    (C : SineBetaFactorialLocalLimit β m S) (hS : IsPhaseModel S β 0)
    (f : C_c(Angles m, ℝ≥0)) (hInt : Integrable (phaseFactorialTest C.kernel f) S.law) :
    Integrable (fun x => (f x : ℝ)) (S.law.bind C.kernel) ∧
      (∫ x, (f x : ℝ) ∂(S.law.bind C.kernel)) =
        ∫ ω, phaseFactorialTest C.kernel f ω ∂S.law := by
  have hf : Measurable (fun x => (f x : ℝ)) := NNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hfn (x : Angles m) : 0 ≤ (f x : ℝ) := NNReal.coe_nonneg _
  have hEq :
      (∫⁻ x, ENNReal.ofReal (f x : ℝ) ∂(S.law.bind C.kernel)) =
        ENNReal.ofReal (∫ ω, phaseFactorialTest C.kernel f ω ∂S.law) := by
    rw [Measure.lintegral_bind C.kernel.measurable.aemeasurable hf.ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    apply lintegral_congr_ae
    filter_upwards [kernel_ae_finiteOnCompacts C hS] with ω hω
    have := hω
    have H := ofReal_integral_eq_lintegral_ofReal (integrable_nnreal_compactTest f (C.kernel ω))
      (Eventually.of_forall hfn)
    have hFin : (∫⁻ x, (f x : ℝ≥0∞) ∂C.kernel ω) ≠ ⊤ := by
      rw [← (by simpa only [ENNReal.ofReal_coe_nnreal] using H :
        ENNReal.ofReal (∫ x, (f x : ℝ) ∂C.kernel ω) = ∫⁻ x, (f x : ℝ≥0∞) ∂C.kernel ω)]
      exact ENNReal.ofReal_ne_top
    simp only [ENNReal.ofReal_coe_nnreal, phaseFactorialTest, ENNReal.ofReal_toReal hFin]
  have hJ : Integrable (fun x => (f x : ℝ)) (S.law.bind C.kernel) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (Eventually.of_forall hfn)).mp
      (hEq.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hJ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall hfn)] at hEq
  have hnonneg : 0 ≤ ∫ ω, phaseFactorialTest C.kernel f ω ∂S.law :=
    integral_nonneg fun ω => show 0 ≤ phaseFactorialTest C.kernel f ω from ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hfn),
    ENNReal.toReal_ofReal hnonneg] using congrArg ENNReal.toReal hEq

private theorem exists_compactTest_one {m : ℕ} {K : Set (Angles m)} (hK : IsCompact K) :
    ∃ f : C_c(Angles m, ℝ≥0), Set.EqOn f 1 K := by
  obtain ⟨g, hg, hgC, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_univ (Set.subset_univ K)
  let g' : C_c(Angles m, ℝ) := ⟨g, hgC⟩
  refine ⟨g'.nnrealPart, fun x hx => ?_⟩
  change Real.toNNReal (g x) = 1
  rw [show g x = 1 from hg hx]
  norm_num

private theorem meanFactorialMeasure_finiteOnCompacts {β : ℝ} {m : ℕ} {S : PhaseModel}
    (C : SineBetaFactorialLocalLimit β m S) (hβ : 0 < β) (hS : IsPhaseModel S β 0)
    (hSq : FiniteCorrelationTestSquareBound β m) :
    IsFiniteMeasureOnCompacts (S.law.bind C.kernel) := by
  constructor
  intro K hK
  obtain ⟨f, hf⟩ := exists_compactTest_one hK
  have hInt := (integral_meanFactorialMeasure C hS f (tendsto_phaseFactorialTestIntegral C hβ hS hSq f).1).1
  have hReal : (∫⁻ x, ENNReal.ofReal (f x : ℝ) ∂(S.law.bind C.kernel)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ hReal
  rw [← lintegral_indicator_one hK.measurableSet]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f x : ℝ)
    rw [show f x = 1 from hf hx]
    simp
  · rw [indicator_of_notMem hx]
    exact zero_le

private theorem finiteScaledCorrelation_nonneg {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) (x : Angles m) :
    0 ≤ finiteScaledCorrelation β N m x := by
  unfold finiteScaledCorrelation
  apply indicator_nonneg
  intro y _
  unfold finiteCorrelationPeriodic correlationCombinatorialFactor
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (div_nonneg (by positivity) (circularZ_pos hβ N).le)
      (integral_nonneg fun θ => circularWeight_nonneg β _))

private theorem measurable_finiteScaledCorrelation {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) :
    Measurable (finiteScaledCorrelation β N m) := by
  have hMap : Measurable (fun x : Angles m => fun i : Fin m => x i / (N : ℝ)) := by
    exact Measurable.of_eval fun i =>
      (show Measurable (fun x : Angles m => x i) from measurable_pi_apply i).div_const _
  unfold finiteScaledCorrelation
  apply Measurable.indicator
  · exact ((measurable_finiteCorrelationPeriodic hβ N m).comp hMap).const_mul _
  · exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

private theorem tendsto_integral_chartDensity_test {β : ℝ} {m : ℕ} (hβ : 0 < β)
    (hBound : finiteScaledCorrelationUniform) (hm : 0 < m)
    {ρ : Angles m → ℝ} (hρ : ∀ x, Tendsto (fun N : ℕ => finiteScaledCorrelation β N m x) atTop (𝓝 (ρ x)))
    (f : C_c(Angles m, ℝ)) :
    Tendsto (fun N : ℕ => ∫ x, f x * finiteScaledCorrelation β N m x) atTop
      (𝓝 (∫ x, f x * ρ x)) := by
  obtain ⟨D, hD, hB⟩ := hBound β m hβ hm
  apply tendsto_integral_filter_of_dominated_convergence (fun x => D * ‖f x‖)
  · exact Eventually.of_forall fun N =>
      (f.continuous.measurable.mul (measurable_finiteScaledCorrelation hβ.le N m)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop m] with N hN
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (finiteScaledCorrelation_nonneg hβ.le N m x), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hB N hN x) (norm_nonneg _)
  · exact f.integrable.norm.const_mul D
  · exact Eventually.of_forall fun x => (hρ x).const_mul _

private theorem integrable_comp_nnreal_test {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ} {g : Ω → Angles m}
    (hg : Measurable g) (f : C_c(Angles m, ℝ≥0)) : Integrable (fun ω => (f (g ω) : ℝ)) μ := by
  let F := (nnrealCompactTestToReal f).toBoundedContinuousFunction
  have hf : Measurable (fun ω => (f (g ω) : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp f.continuous.measurable).comp hg
  exact Integrable.of_bound hf.aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun ω => BoundedContinuousFunction.norm_coe_le_norm F (g ω))

/-- Integrating the finite factorial statistic against the labelled circular
law is the same as integrating the rescaled density against the test. -/
theorem finiteCorrelationTestIdentity_checked {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} :
    FiniteCorrelationTestIdentity β m := by
  intro N hmN f
  have hN : 0 < N := by omega
  have := circularLaw_isProbabilityMeasure hβ N
  have hf : Measurable (fun x => (f x : ℝ)) := NNReal.continuous_coe.measurable.comp f.continuous.measurable
  have hfi (e : Fin m ↪ Fin N) :
      Integrable (fun θ : Angles N => (f (fun i => (N : ℝ) * θ (e i)) : ℝ)) (circularLaw β N) :=
    integrable_comp_nnreal_test (Measurable.of_eval fun i =>
      (measurable_pi_apply (e i)).const_mul _) f
  unfold finiteCorrelationTest
  rw [integral_finiteFactorialSum hf hfi, finiteFactorialMeasure_eq_withDensity hβ hN hmN.le,
    integral_withDensity_eq_integral_toReal_smul (measurable_finiteScaledCorrelation hβ N m).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (finiteScaledCorrelation_nonneg hβ N m x), smul_eq_mul, mul_comm]

/-- The test convergence in Proposition 2.15, with the finite square bounds
and Sineβ factorial local limit identified explicitly. -/
theorem proposition2_15_of_localLimit {β : ℝ} {m : ℕ} (hm : 0 < m) (hβ : 0 < β)
    {S : PhaseModel} (hS : IsPhaseModel S β 0)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (L : SineBetaFactorialLocalLimit β m S)
    (hsharp : theorem2_11) (hOnePoint : lemma2_6)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ)
    (hSq : FiniteCorrelationTestSquareBound β m) (f : C_c(Angles m, ℝ≥0)) :
    Tendsto (fun N : ℕ => ∫ x, (f x : ℝ) * finiteScaledCorrelation β N m x) atTop
      (𝓝 (∫ x, (f x : ℝ) ∂(S.law.bind L.kernel))) ∧
    (∫ x, (f x : ℝ) ∂(S.law.bind L.kernel)) =
      ∫ x, (f x : ℝ) * correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x := by
  have hTest := tendsto_phaseFactorialTestIntegral L hβ hS hSq f
  have hMean := (integral_meanFactorialMeasure L hS f hTest.1).2
  have hWeak := hTest.2
  rw [← hMean] at hWeak
  have hFromWeak := hWeak.congr' ((eventually_gt_atTop m).mono fun N hN =>
    finiteCorrelationTestIdentity_checked hβ.le N hN f)
  have hFromChart := tendsto_integral_chartDensity_test hβ
    (finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11 hOnePoint hsharp) hm
    (tendsto_finiteScaledCorrelation_of_coupling hm hβ C hsharp hOnePoint hP hzeta)
    (nnrealCompactTestToReal f)
  exact ⟨hFromWeak, tendsto_nhds_unique hFromWeak hFromChart⟩

theorem continuous_correlationFormula_of_factor {m : ℕ} (hm : 0 < m) {β : ℝ}
    (hβ : 0 ≤ β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (D : ℝ)
    (hFactor : Continuous (correlationFactor hm P ζ β)) :
    Continuous (correlationFormula hm P ζ β D) := by
  unfold correlationFormula
  refine (Continuous.const_mul ?_ D).mul hFactor
  apply continuous_pairProduct
  intro i j
  exact (((continuous_apply i).sub (continuous_apply j)).abs).rpow_const (fun _ => Or.inr hβ)

/-- The continuous version of the density is positive exactly at tuples with
distinct coordinates once the expectation factor is strictly positive. -/
theorem correlationFormula_pos_iff_injective {m : ℕ} (hm : 0 < m) {β D : ℝ}
    (hβ : 0 < β) (hD : 0 < D) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (x : Angles m) (hFactor : 0 < correlationFactor hm P ζ β x) :
    0 < correlationFormula hm P ζ β D x ↔ Function.Injective x := by
  classical
  have hZero (i j : Fin m) (hij : i < j) (hx : x i = x j) :
      correlationFormula hm P ζ β D x = 0 := by
    have hV : pairProduct (fun i j => |x i-x j|^β) = 0 := by
      unfold pairProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [hij, ite_true, hx, sub_self, abs_zero, Real.zero_rpow hβ.ne']
    simp only [correlationFormula, hV, mul_zero, zero_mul]
  constructor
  · intro h i j hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h.ne' (hZero i j hij hx)
    · exact h.ne' (hZero j i hji hx.symm)
  · intro hx
    have hV : 0 < pairProduct (fun i j => |x i-x j|^β) :=
      pairProduct_pos fun i j hij => Real.rpow_pos_of_pos
        (abs_pos.mpr (sub_ne_zero.mpr (fun h => hij.ne (hx h)))) _
    exact mul_pos (mul_pos hD hV) hFactor

private theorem correlationFormula_nonneg {m : ℕ} (hm : 0 < m) {β : ℝ}
    (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (x : Angles m) :
    0 ≤ correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x := by
  unfold correlationFormula correlationFactor correlationWeight
  exact mul_nonneg (mul_nonneg (correlationConstantDysonProposal_pos hβ m).le
    (pairProduct_nonneg fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _))
    (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)

private theorem densityMeasure_finiteOnCompacts {m : ℕ} {ρ : Angles m → ℝ} {D : ℝ}
    (hD : ∀ x, ρ x ≤ D) :
    IsFiniteMeasureOnCompacts (volume.withDensity (fun x => ENNReal.ofReal (ρ x))) := by
  constructor
  intro K hK
  rw [withDensity_apply _ hK.measurableSet]
  calc
    _ ≤ ∫⁻ _ in K, ENNReal.ofReal D := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hD x)
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.measure_lt_top (μ := volume))

/-- Equality of the mean ordered factorial measure and the measure given by
the limiting correlation formula. -/
theorem meanFactorialMeasure_eq_withDensity_of_localLimit {β : ℝ} {m : ℕ}
    (hm : 0 < m) (hβ : 0 < β)
    {S : PhaseModel} (hS : IsPhaseModel S β 0)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (L : SineBetaFactorialLocalLimit β m S)
    (hsharp : theorem2_11) (hOnePoint : lemma2_6)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ)
    (hSq : FiniteCorrelationTestSquareBound β m) :
    S.law.bind L.kernel = volume.withDensity
      (fun x => ENNReal.ofReal (correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x)) := by
  let ρ := correlationFormula hm P ζ β (correlationConstantDysonProposal β m)
  let μ := S.law.bind L.kernel
  let ν : Measure (Angles m) := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hReg := correlationFactor_regular_of_coupling hm hβ C hsharp hP hzeta
  have hρ : Continuous ρ := continuous_correlationFormula_of_factor hm hβ.le _ hReg.2.1
  have hρ₀ : ∀ x, 0 ≤ ρ x := correlationFormula_nonneg hm hβ
  obtain ⟨D, _, hρD⟩ := correlationFormula_bounded_of_coupling hm hβ C hsharp hOnePoint hP hzeta
  have : IsFiniteMeasureOnCompacts μ := meanFactorialMeasure_finiteOnCompacts L hβ hS hSq
  have : IsFiniteMeasureOnCompacts ν := densityMeasure_finiteOnCompacts hρD
  change μ = ν
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  dsimp only [ν]
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := (proposition2_15_of_localLimit hm hβ hS C L hsharp hOnePoint hP hzeta hSq f).2
  refine h.trans (integral_congr_ae ?_)
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hρ₀ x), smul_eq_mul, mul_comm]

/-- Proposition 2.15 for all real continuous compactly supported tests. -/
theorem proposition2_15_real_of_localLimit {β : ℝ} {m : ℕ} (hm : 0 < m) (hβ : 0 < β)
    {S : PhaseModel} (hS : IsPhaseModel S β 0)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (L : SineBetaFactorialLocalLimit β m S)
    (hsharp : theorem2_11) (hOnePoint : lemma2_6)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ)
    (hSq : FiniteCorrelationTestSquareBound β m) (f : C_c(Angles m, ℝ)) :
    Tendsto (fun N : ℕ => ∫ x, f x * finiteScaledCorrelation β N m x) atTop
      (𝓝 (∫ x, f x ∂(S.law.bind L.kernel))) ∧
    (∫ x, f x ∂(S.law.bind L.kernel)) =
      ∫ x, f x * correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x := by
  let ρ := correlationFormula hm P ζ β (correlationConstantDysonProposal β m)
  have hReg := correlationFactor_regular_of_coupling hm hβ C hsharp hP hzeta
  have hρ : Continuous ρ := continuous_correlationFormula_of_factor hm hβ.le _ hReg.2.1
  have hEq : (∫ x, f x ∂(S.law.bind L.kernel)) = ∫ x, f x * ρ x := by
    rw [meanFactorialMeasure_eq_withDensity_of_localLimit hm hβ hS C L hsharp hOnePoint hP hzeta hSq,
      integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (correlationFormula_nonneg hm hβ (P := P) (ζ := ζ) x), smul_eq_mul, mul_comm]
  refine ⟨?_, hEq⟩
  rw [hEq]
  exact tendsto_integral_chartDensity_test hβ
    (finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11 hOnePoint hsharp) hm
    (tendsto_finiteScaledCorrelation_of_coupling hm hβ C hsharp hOnePoint hP hzeta) f

/-- The limiting formula gives the correlation density in the disjoint-set
convention of Theorem 1.8. -/
theorem isCorrelationDensity_of_localLimit {β : ℝ} {m : ℕ} (hm : 0 < m) (hβ : 0 < β)
    {S : PhaseModel} (hS : IsPhaseModel S β 0)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (L : SineBetaFactorialLocalLimit β m S)
    (hsharp : theorem2_11) (hOnePoint : lemma2_6)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ)
    (hSq : FiniteCorrelationTestSquareBound β m) :
    IsCorrelationDensity S (correlationFormula hm P ζ β (correlationConstantDysonProposal β m)) := by
  let ρ := correlationFormula hm P ζ β (correlationConstantDysonProposal β m)
  have hReg := correlationFactor_regular_of_coupling hm hβ C hsharp hP hzeta
  have hρ : Continuous ρ := continuous_correlationFormula_of_factor hm hβ.le _ hReg.2.1
  have hρ₀ : ∀ x, 0 ≤ ρ x := correlationFormula_nonneg hm hβ
  refine ⟨hρ.measurable, hρ₀, ?_, ?_⟩
  · intro σ x
    have h := tendsto_finiteScaledCorrelation_of_coupling hm hβ C hsharp hOnePoint hP hzeta (x ∘ σ)
    have H := tendsto_finiteScaledCorrelation_of_coupling hm hβ C hsharp hOnePoint hP hzeta x
    simp_rw [finiteScaledCorrelation_perm] at h
    exact tendsto_nhds_unique h H
  · intro A hA hDisj
    have h := kernel_bind_rectangle L A hA hDisj
    rw [meanFactorialMeasure_eq_withDensity_of_localLimit hm hβ hS C L hsharp hOnePoint hP hzeta hSq,
      withDensity_apply _ (MeasurableSet.univ_pi hA)] at h
    exact h.symm

/-- Theorem 1.8 with explicit coupling and factorial local-limit inputs. -/
theorem theorem1_8_of_localLimit_inputs (hOnePoint : lemma2_6) (hsharp : theorem2_11)
    (hCouple : ∀ β δ : ℝ, 0 < β → 0 < δ → ∀ (P : PhaseModel) (ζ : P.Sample → ℂ → ℂ),
      IsPhaseModel P β δ → IsZeta P ζ → Nonempty (JacobiZetaCoupling β δ P ζ))
    (hLocal : ∀ (β : ℝ) (m : ℕ), 0 < β → 0 < m → ∀ S : PhaseModel, IsPhaseModel S β 0 →
      Nonempty (SineBetaFactorialLocalLimit β m S))
    (hSq : ∀ (β : ℝ) (m : ℕ), 0 < β → 0 < m → FiniteCorrelationTestSquareBound β m) :
    theorem1_8 := by
  intro β m hm hβ S P ζ hS hP hzeta
  have hδ : 0 < (m : ℝ) * β / 2 := by positivity
  obtain ⟨C⟩ := hCouple β ((m : ℝ) * β / 2) hβ hδ P ζ hP hzeta
  obtain ⟨L⟩ := hLocal β m hβ hm S hS
  have hReg := correlationFactor_regular_of_coupling hm hβ C hsharp hP hzeta
  exact ⟨isCorrelationDensity_of_localLimit hm hβ hS C L hsharp hOnePoint hP hzeta (hSq β m hβ hm),
    correlationFormula_bounded_of_coupling hm hβ C hsharp hOnePoint hP hzeta,
    hReg.1, hReg.2.1, hReg.2.2⟩

end SineBetaMom

end
