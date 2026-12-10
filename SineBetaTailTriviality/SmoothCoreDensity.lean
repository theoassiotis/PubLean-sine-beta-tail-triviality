module

public import SineBetaTailTriviality.SmoothCylinderCore
public import SineBetaTailTriviality.CountPolynomialDensity
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal Topology ContDiff

namespace SineBetaTailTriviality
open SineBetaDLR
noncomputable section

                                                                             
def coreL2Set (P : PointProcess) : Set (L2 P) :=
  {f | ∃ F : CoreFunction P, F.memL2.toLp F.toFun = f}

theorem compact_derivative_bound {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ M : ℝ, ∀ t, |deriv ψ t| ≤ M := by
  have hd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hc.deriv.image hd).isBounded
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : t ∈ tsupport (deriv ψ)
  · exact (hC _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
    exact le_max_right _ _

/-- A smooth approximation to the singleton zero, with values in [0,1]. -/
def zeroDetector (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 / ((n : ℝ) + 1)
  rIn_pos := div_pos zero_lt_one (by positivity)
  rIn_lt_rOut := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num)

theorem zeroDetector_at_zero (n : ℕ) : zeroDetector n 0 = 1 := by
  apply (zeroDetector n).one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_self]
  exact (zeroDetector n).rIn_pos.le

theorem zeroDetector_tendsto (t : ℝ) :
    Tendsto (fun n => zeroDetector n t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  by_cases ht : t = 0
  · subst t
    simpa only [zeroDetector_at_zero, ite_true] using tendsto_const_nhds
  · simp only [ht, ite_false]
    have hpos : 0 < |t| := abs_pos.mpr ht
    have hg : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have he : ∀ᶠ n : ℕ in atTop, 2 / |t| ≤ (n : ℝ) + 1 :=
      hg.eventually (eventually_ge_atTop _)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    symm
    apply (zeroDetector n).zero_of_le_dist
    change 2 / ((n : ℝ) + 1) ≤ dist t 0
    rw [Real.dist_eq, sub_zero]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hh := (div_le_iff₀ hpos).mp hn
    nlinarith

theorem zeroDetector_range (n : ℕ) : Bornology.IsBounded (range (zeroDetector n)) :=
  (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).isBounded.subset
    (by rintro _ ⟨t, rfl⟩; exact ⟨(zeroDetector n).nonneg, (zeroDetector n).le_one⟩)

                                                                                     
def zeroStatisticCore {P : PointProcess} (hP : UnitIntensity P)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (n : ℕ) : CoreFunction P :=
  smoothCylinderCore hP φ (zeroDetector n) hφ hc (zeroDetector n).contDiff
    (zeroDetector_range n) (compact_derivative_bound (zeroDetector n).contDiff
      (zeroDetector n).hasCompactSupport).choose
    (compact_derivative_bound (zeroDetector n).contDiff
      (zeroDetector n).hasCompactSupport).choose_spec

/-- Dominated convergence for smooth zero-test cylinders. The only geometric
premise identifies the zero statistic with the desired void event. -/
theorem zeroStatisticCore_tendsto_void {P : PointProcess} (hP : UnitIntensity P)
    (W : BoundedRegion) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hZero : ∀ᵐ γ ∂(P : Measure Configuration),
      (∫ x, φ x ∂γ.measure) = 0 ↔ γ.count W.carrier = 0) :
    Tendsto (fun n => (zeroStatisticCore hP φ hφ hc n).memL2.toLp
      (zeroStatisticCore hP φ hφ hc n).toFun) atTop
      (𝓝 ((voidIndicator_memLp P W).toLp (voidIndicator W))) := by
  let F := fun n => (zeroStatisticCore hP φ hφ hc n).toFun
  let V := voidIndicator W
  have hBound (n : ℕ) (γ : Configuration) : |F n γ - V γ| ≤ 1 := by
    have h1 : 0 ≤ F n γ := (zeroDetector n).nonneg
    have h2 : F n γ ≤ 1 := (zeroDetector n).le_one
    have h3 : 0 ≤ V γ ∧ V γ ≤ 1 := by
      by_cases hz : γ.count W.carrier = 0 <;> simp [V, voidIndicator, hz]
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hSq : Tendsto (fun n => ∫ γ, (F n γ - V γ)^2 ∂(P : Measure Configuration))
      atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence (μ := (P : Measure Configuration))
      (bound := fun _ => (1 : ℝ)) (f := fun _ => (0 : ℝ))
      (fun n => (((zeroStatisticCore hP φ hφ hc n).memL2.aestronglyMeasurable.sub
        (measurable_voidIndicator W).aestronglyMeasurable).pow 2))
      (integrable_const (1 : ℝ)) (fun n => ae_of_all _ fun γ => ?_) ?_
    · simpa using hd
    · change |(F n γ - V γ)^2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (F n γ - V γ), (abs_le.mp (hBound n γ)).1,
        (abs_le.mp (hBound n γ)).2]
    · filter_upwards [hZero] with γ hγ
      have ht := zeroDetector_tendsto (∫ x, φ x ∂γ.measure)
      have he : (if (∫ x, φ x ∂γ.measure) = 0 then (1 : ℝ) else 0) = V γ := by
        simp only [V, voidIndicator, Set.indicator_apply, Set.mem_ofPred_eq]
        simp only [hγ]
      change Tendsto (fun n => (F n γ - V γ)^2) atTop (𝓝 (0 : ℝ))
      have ht' : Tendsto (fun n => F n γ) atTop (𝓝 (V γ)) := by
        simpa only [he, F, zeroStatisticCore, smoothCylinderCore, smoothCylinder] using ht
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
        (ht'.sub (tendsto_const_nhds (x := V γ))).pow 2
  have hNormSq (n : ℕ) :
      ‖(zeroStatisticCore hP φ hφ hc n).memL2.toLp (F n) -
        (voidIndicator_memLp P W).toLp V‖^2 =
        ∫ γ, (F n γ - V γ)^2 ∂(P : Measure Configuration) := by
    rw [← real_inner_self_eq_norm_sq, ← MemLp.toLp_sub, inner_toLp_eq_integral_mul]
    congr 1
    funext γ
    simp only [Pi.sub_apply, pow_two]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simp_rw [← hNormSq] at hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero,
    dist_eq_norm, F, V] using hs

/-- A nonnegative compact smooth test positive exactly on a rational interval's interior. -/
def rationalIntervalBump (I : RationalInterval) :
    ContDiffBump (((I.lower : ℝ) + I.upper) / 2) where
  rIn := ((I.upper : ℝ) - I.lower) / 4
  rOut := ((I.upper : ℝ) - I.lower) / 2
  rIn_pos := by
    have h : (I.lower : ℝ) < I.upper := by exact_mod_cast I.ordered
    linarith
  rIn_lt_rOut := by
    have h : (I.lower : ℝ) < I.upper := by exact_mod_cast I.ordered
    linarith

theorem rationalIntervalBump_support (I : RationalInterval) :
    Function.support (rationalIntervalBump I) = Ioo (I.lower : ℝ) I.upper := by
  rw [(rationalIntervalBump I).support_eq, Real.ball_eq_Ioo]
  congr 1 <;> dsimp [rationalIntervalBump] <;> ring

/-- One compact smooth statistic detects a void in an arbitrary finite union of interiors. -/
def rationalUnionTest {p : ℕ} (I : Fin p → RationalInterval) (x : ℝ) : ℝ :=
  ∑ i, rationalIntervalBump (I i) x

theorem rationalUnionTest_contDiff {p : ℕ} (I : Fin p → RationalInterval) :
    ContDiff ℝ ∞ (rationalUnionTest I) :=
  ContDiff.sum fun i _ => (rationalIntervalBump (I i)).contDiff

theorem rationalUnionTest_compact {p : ℕ} (I : Fin p → RationalInterval) :
    HasCompactSupport (rationalUnionTest I) := by
  have he : rationalUnionTest I = ∑ i, (rationalIntervalBump (I i) : ℝ → ℝ) := by
    ext x
    simp [rationalUnionTest, Finset.sum_apply]
  rw [he]
  exact HasCompactSupport.finset_sum (fun i _ => (rationalIntervalBump (I i)).hasCompactSupport)

theorem rationalUnionTest_nonneg {p : ℕ} (I : Fin p → RationalInterval) (x : ℝ) :
    0 ≤ rationalUnionTest I x := Finset.sum_nonneg fun i _ => (rationalIntervalBump (I i)).nonneg

theorem rationalUnionTest_support {p : ℕ} (I : Fin p → RationalInterval) :
    Function.support (rationalUnionTest I) = ⋃ i, Ioo ((I i).lower : ℝ) (I i).upper := by
  ext x
  change (¬ (∑ i, rationalIntervalBump (I i) x) = 0) ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => rationalIntervalBump (I i) x)
    (fun i _ => (rationalIntervalBump (I i)).nonneg)]
  simp only [Finset.mem_univ, forall_const, not_forall, mem_iUnion]
  apply exists_congr
  intro i
  change x ∈ Function.support (rationalIntervalBump (I i)) ↔ _
  rw [rationalIntervalBump_support]

theorem ae_measure_singleton_zero_of_unitIntensity {P : PointProcess}
    (hP : UnitIntensity P) (a : ℝ) :
    ∀ᵐ γ ∂(P : Measure Configuration), γ.measure {a} = 0 := by
  apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton a))).mp
  simpa using hP {a} (measurableSet_singleton a) Bornology.isBounded_singleton

/-- Unit intensity removes the finitely many left endpoints distinguishing Ico from Ioo. -/
theorem rationalUnionTest_ae_support {P : PointProcess} (hP : UnitIntensity P)
    {p : ℕ} (I : Fin p → RationalInterval) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      Function.support (rationalUnionTest I) =ᵐ[γ.measure] (rationalIntervalUnionRegion I).carrier := by
  have hNull : ∀ᵐ γ ∂(P : Measure Configuration), ∀ i, γ.measure {((I i).lower : ℝ)} = 0 :=
    (ae_all_iff).mpr fun i => ae_measure_singleton_zero_of_unitIntensity hP _
  filter_upwards [hNull] with γ hγ
  have hAvoid : ∀ᵐ x ∂γ.measure, ∀ i, x ≠ ((I i).lower : ℝ) := by
    apply (ae_all_iff).mpr
    intro i
    simpa [ae_iff] using hγ i
  filter_upwards [hAvoid] with x hx
  rw [rationalUnionTest_support]
  apply propext
  change (x ∈ ⋃ i, Ioo ((I i).lower : ℝ) (I i).upper) ↔
    x ∈ ⋃ i, (I i).carrier
  simp only [mem_iUnion, RationalInterval.carrier, mem_Ioo, mem_Ico]
  apply exists_congr
  intro i
  constructor
  · exact fun h => ⟨h.1.le, h.2⟩
  · intro h
    exact ⟨lt_of_le_of_ne h.1 (Ne.symm (hx i)), h.2⟩

/-- A checked geometric zero-test identity, with no moment bound required. -/
theorem rationalUnionTest_ae_integral_zero {P : PointProcess} (hP : UnitIntensity P)
    {p : ℕ} (I : Fin p → RationalInterval) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      (∫ x, rationalUnionTest I x ∂γ.measure) = 0 ↔
        γ.count (rationalIntervalUnionRegion I).carrier = 0 := by
  filter_upwards [rationalUnionTest_ae_support hP I] with γ hγ
  rw [integral_eq_zero_iff_of_nonneg (rationalUnionTest_nonneg I)
    ((rationalUnionTest_contDiff I).continuous.integrable_of_hasCompactSupport
      (rationalUnionTest_compact I))]
  have he : (rationalUnionTest I =ᵐ[γ.measure] 0) ↔
      γ.measure (Function.support (rationalUnionTest I)) = 0 := by
    simp only [Filter.EventuallyEq, ae_iff, Pi.zero_apply, Function.support]
  rw [he, measure_congr hγ,
    γ.measure_eq_count (rationalIntervalUnionRegion I).measurable
      (rationalIntervalUnionRegion I).bounded]
  simp

/-- Every finite rational-union void indicator is an L² limit of exact core representatives. -/
theorem finiteRationalUnion_void_mem_core_closure {P : PointProcess} (hP : UnitIntensity P)
    {p : ℕ} (I : Fin p → RationalInterval) :
    (voidIndicator_memLp P (rationalIntervalUnionRegion I)).toLp
      (voidIndicator (rationalIntervalUnionRegion I)) ∈ closure (coreL2Set P) := by
  have ht := zeroStatisticCore_tendsto_void hP (rationalIntervalUnionRegion I)
    (rationalUnionTest I) (rationalUnionTest_contDiff I) (rationalUnionTest_compact I)
    (rationalUnionTest_ae_integral_zero hP I)
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun n => ⟨zeroStatisticCore hP (rationalUnionTest I)
    (rationalUnionTest_contDiff I) (rationalUnionTest_compact I) n, rfl⟩

                                                                          
                                                                                   
theorem smoothCore_span_dense {P : PointProcess} (hP : UnitIntensity P)
    (hSimple : ∀ᵐ γ ∂(P : Measure Configuration), γ.Simple) :
    Dense (Submodule.span ℝ (coreL2Set P) : Set (L2 P)) := by
  let R := Submodule.span ℝ (coreL2Set P)
  let C := R.topologicalClosure
  have hClosed : IsClosed (C : Set (L2 P)) := R.isClosed_topologicalClosure
  have : CompleteSpace C := hClosed.completeSpace_coe
  have hOrth : Cᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have hfInt : Integrable f (P : Measure Configuration) := (Lp.memLp f).integrable (by norm_num)
    have hBasic : ∀ A ∈ finiteRationalVoidEvents,
        ∫ γ in A, f γ ∂(P : Measure Configuration) = 0 := by
      rintro _ ⟨p, I, rfl⟩
      have hVoid := finiteRationalUnion_void_mem_core_closure hP I
      have hMem : (voidIndicator_memLp P (rationalIntervalUnionRegion I)).toLp
          (voidIndicator (rationalIntervalUnionRegion I)) ∈ C :=
        closure_mono Submodule.subset_span hVoid
      have hInner := (C.mem_orthogonal f).mp hf _ hMem
      have hA : MeasurableSet {γ : Configuration | γ.count (rationalIntervalUnionRegion I).carrier = 0} :=
        (Configuration.measurable_count (rationalIntervalUnionRegion I).measurable) (measurableSet_singleton 0)
      change inner ℝ (indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℝ)) f = 0 at hInner
      rwa [L2.inner_indicatorConstLp_one] at hInner
    have hUniv : ∫ γ, f γ ∂(P : Measure Configuration) = 0 := by
      have h := hBasic univ ⟨0, Fin.elim0, by
        ext γ
        simp [rationalIntervalUnionRegion, Configuration.count]⟩
      simpa using h
    have hAllRaw : ∀ A, @MeasurableSet Configuration rationalVoidSigma A →
        ∫ γ in A, f γ ∂(P : Measure Configuration) = 0 := by
      refine MeasurableSpace.induction_on_inter
        (m := rationalVoidSigma) (C := fun A _ => ∫ γ in A, f γ ∂(P : Measure Configuration) = 0)
        rationalVoidSigma_eq_generate_finiteRationalVoids finiteRationalVoidEvents_isPiSystem
        ?_ ?_ ?_ ?_
      · simp
      · exact hBasic
      · intro A hA hZero
        have h := integral_add_compl (rationalVoidSigma_le _ hA) hfInt
        rw [hZero, zero_add, hUniv] at h
        exact h
      · intro A hDisjoint hA hZero
        rw [integral_iUnion (fun i => rationalVoidSigma_le _ (hA i)) hDisjoint hfInt.integrableOn]
        simp only [hZero, tsum_zero]
    have hAll : ∀ A, MeasurableSet A → (P : Measure Configuration) A < ⊤ →
        ∫ γ in A, f γ ∂(P : Measure Configuration) = 0 := by
      intro A hA _
      obtain ⟨B, hB, hAB⟩ := exists_rationalVoid_version hSimple hA
      rw [setIntegral_congr_set hAB, hAllRaw B hB]
    have hZero := hfInt.ae_eq_zero_of_forall_setIntegral_eq_zero hAll
    apply Lp.ext
    exact hZero.trans (Lp.coeFn_zero _ _ _).symm
  have hTop : C = ⊤ := (C.orthogonal_eq_bot_iff).mp hOrth
  apply dense_iff_closure_eq.mpr
  simpa only [C, R, Submodule.topologicalClosure_coe, Submodule.top_coe] using congrArg
    (fun K : Submodule ℝ (L2 P) => (K : Set (L2 P))) hTop

end
end SineBetaTailTriviality
end
