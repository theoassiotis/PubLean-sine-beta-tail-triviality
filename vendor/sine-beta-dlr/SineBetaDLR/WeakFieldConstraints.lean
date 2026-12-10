module

public import SineBetaDLR.MeasurableDivergence
public import SineBetaDLR.SmearedDivergence
public import SineBetaDLR.EnergyStrip
public import SineBetaDLR.StructuralStatements
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

abbrev JointStripFieldSpace (μ : Measure Configuration) (r : ℝ) :=
  Lp Plane 2 (μ.prod (volume.restrict (strip r)))

                                                                         
                                               
def divergenceTestGradient (φ : Plane → ℝ) (X : Plane) : Plane :=
  (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ φ X)

theorem inner_divergenceTestGradient (φ : Plane → ℝ) (X v : Plane) :
    inner ℝ (divergenceTestGradient φ X) v = fderiv ℝ φ X v :=
  InnerProductSpace.toDual_symm_apply

theorem continuous_divergenceTestGradient {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (divergenceTestGradient φ) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hφ.continuous_fderiv (by norm_num))

theorem hasCompactSupport_divergenceTestGradient {φ : Plane → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (divergenceTestGradient φ) :=
  (hc.fderiv ℝ).comp_left (by simp)

def weightedDivergenceTest (b : Configuration → ℝ) (φ : Plane → ℝ)
    (p : Configuration × Plane) : Plane := b p.1 • divergenceTestGradient φ p.2

theorem memLp_weightedDivergenceTest (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) {b : Configuration → ℝ} (hb : Measurable b) (M : ℝ)
    (hB : ∀ γ, ‖b γ‖ ≤ M) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    MemLp (weightedDivergenceTest b φ) 2 (μ.prod (volume.restrict (strip r))) := by
  have hg : MemLp (divergenceTestGradient φ) 2 (volume : Measure Plane) :=
    (continuous_divergenceTestGradient hφ).memLp_of_hasCompactSupport
      (hasCompactSupport_divergenceTestGradient hc)
  have hg' := (hg.restrict (strip r)).comp_snd μ
  have hb' : MemLp (fun p : Configuration × Plane => b p.1) ∞
      (μ.prod (volume.restrict (strip r))) :=
    memLp_top_of_bound (hb.comp measurable_fst).aestronglyMeasurable M
      (Eventually.of_forall (fun p => hB p.1))
  exact hb'.smul hg'

/-- The weak divergence pairing against a bounded Borel coefficient of the
configuration is a genuine continuous linear functional on the joint strip L². -/
def weakDivergenceFunctional (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
    (hB : ∀ γ, ‖b γ‖ ≤ M) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    JointStripFieldSpace μ r →L[ℝ] ℝ :=
  innerSL ℝ ((memLp_weightedDivergenceTest μ r hb M hB hφ hc).toLp
    (weightedDivergenceTest b φ))

theorem weakDivergenceFunctional_apply (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
    (hB : ∀ γ, ‖b γ‖ ≤ M) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (F : JointStripFieldSpace μ r) :
    weakDivergenceFunctional μ r b hb M hB φ hφ hc F =
      ∫ p, b p.1 * fderiv ℝ φ p.2 (F p) ∂μ.prod (volume.restrict (strip r)) := by
  rw [weakDivergenceFunctional, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_weightedDivergenceTest μ r hb M hB hφ hc).coeFn_toLp] with p hp
  rw [hp]
  simp only [weightedDivergenceTest, real_inner_smul_left, inner_divergenceTestGradient]

theorem weakDivergenceFunctional_apply_toLp (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
    (hB : ∀ γ, ‖b γ‖ ≤ M) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {F : Configuration × Plane → Plane}
    (hF : MemLp F 2 (μ.prod (volume.restrict (strip r)))) :
    weakDivergenceFunctional μ r b hb M hB φ hφ hc (hF.toLp F) =
      ∫ p, b p.1 * fderiv ℝ φ p.2 (F p) ∂μ.prod (volume.restrict (strip r)) := by
  rw [weakDivergenceFunctional_apply]
  exact integral_congr_ae (hF.coeFn_toLp.mono (fun p hp => by dsimp only; rw [hp]))

theorem integrable_weighted_divergence_pairing (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
    (hB : ∀ γ, ‖b γ‖ ≤ M) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {F : Configuration × Plane → Plane}
    (hF : MemLp F 2 (μ.prod (volume.restrict (strip r)))) :
    Integrable (fun p => b p.1 * fderiv ℝ φ p.2 (F p)) (μ.prod (volume.restrict (strip r))) := by
  let hW := memLp_weightedDivergenceTest μ r hb M hB hφ hc
  have hi := L2.integrable_inner (𝕜 := ℝ) (hW.toLp (weightedDivergenceTest b φ)) (hF.toLp F)
  apply hi.congr
  filter_upwards [hW.coeFn_toLp, hF.coeFn_toLp] with p hp hFp
  rw [hp, hFp]
  simp only [weightedDivergenceTest, real_inner_smul_left, inner_divergenceTestGradient]

/-- If the compact test is supported in the strip, the functional is the exact
iterated whole-plane divergence pairing used in the weak constraints. -/
theorem weakDivergenceFunctional_eq_iterated (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
    (hB : ∀ γ, ‖b γ‖ ≤ M) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hS : tsupport φ ⊆ strip r)
    {F : Configuration × Plane → Plane}
    (hF : MemLp F 2 (μ.prod (volume.restrict (strip r)))) :
    weakDivergenceFunctional μ r b hb M hB φ hφ hc (hF.toLp F) =
      ∫ γ, b γ * (∫ X : Plane, fderiv ℝ φ X (F (γ, X)) ∂volume) ∂μ := by
  rw [weakDivergenceFunctional_apply_toLp, integral_prod _
    (integrable_weighted_divergence_pairing μ r b hb M hB φ hφ hc hF)]
  apply integral_congr_ae
  filter_upwards with γ
  rw [integral_const_mul]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun X hX => by
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hX (hS ht))]
    simp)

/-- Localizing to the bounded level sets of the measurable right side avoids
assuming its integrability in advance. Set-integral constraints determine it. -/
theorem ae_eq_of_forall_setIntegral_eq_measurable_right {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {a c : Ω → ℝ} (ha : Integrable a μ)
    (hc : Measurable c)
    (heq : ∀ s : Set Ω, MeasurableSet s → (∫ ω in s, a ω ∂μ) = ∫ ω in s, c ω ∂μ) :
    a =ᵐ[μ] c := by
  let S : ℕ → Set Ω := fun n => {ω | |c ω| ≤ (n : ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    simpa only [Real.norm_eq_abs] using measurableSet_le hc.norm (measurable_const (a := (n : ℝ)))
  have he (n : ℕ) : a =ᵐ[μ.restrict (S n)] c := by
    have hcInt : Integrable c (μ.restrict (S n)) :=
      Integrable.of_bound hc.aestronglyMeasurable.restrict (n : ℝ)
        ((ae_restrict_mem (hS n)).mono (fun ω hω => by simpa only [S, mem_ofPred_eq, Real.norm_eq_abs] using hω))
    apply Integrable.ae_eq_of_forall_setIntegral_eq a c ha.restrict hcInt
    intro t ht _
    simpa only [Measure.restrict_restrict ht] using heq (t ∩ S n) (ht.inter (hS n))
  have hu : (⋃ n, S n) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |c ω|
    exact ⟨n, hn.le⟩
  have hall := (ae_restrict_iUnion_iff S (fun ω => a ω = c ω)).mpr he
  change ∀ᵐ ω ∂μ, a ω = c ω
  simpa only [hu, Measure.restrict_univ] using hall

theorem integrable_field_divergence_test (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hS : tsupport φ ⊆ strip r) {F : Configuration × Plane → Plane}
    (hF : MemLp F 2 (μ.prod (volume.restrict (strip r)))) :
    Integrable (fun γ => ∫ X : Plane, fderiv ℝ φ X (F (γ, X)) ∂volume) μ := by
  have hi := integrable_weighted_divergence_pairing μ r (fun _ => 1)
    measurable_const 1 (fun _ => by norm_num) φ hφ hc hF
  have hi' : Integrable (fun p : Configuration × Plane => fderiv ℝ φ p.2 (F p))
      (μ.prod (volume.restrict (strip r))) := by simpa only [one_mul] using hi
  apply hi'.integral_prod_left.congr
  filter_upwards with γ
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun X hX => by
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hX (hS ht))]
    simp)

/-- Bounded Borel coefficients turn the continuous linear constraints into an
almost-everywhere field equation for any fixed compact smooth test. -/
theorem ae_field_test_eq_of_weak_constraints (μ : Measure Configuration) [IsProbabilityMeasure μ]
    (r : ℝ) (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hS : tsupport φ ⊆ strip r) {F : Configuration × Plane → Plane}
    (hF : MemLp F 2 (μ.prod (volume.restrict (strip r)))) (Q : Configuration → ℝ)
    (hQ : Measurable Q)
    (hConstraint : ∀ (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
      (hB : ∀ γ, ‖b γ‖ ≤ M),
      weakDivergenceFunctional μ r b hb M hB φ hφ hc (hF.toLp F) = ∫ γ, b γ * Q γ ∂μ) :
    (fun γ => ∫ X : Plane, fderiv ℝ φ X (F (γ, X)) ∂volume) =ᵐ[μ] Q := by
  apply ae_eq_of_forall_setIntegral_eq_measurable_right μ
    (integrable_field_divergence_test μ r φ hφ hc hS hF) hQ
  intro s hs
  let b : Configuration → ℝ := s.indicator (fun _ => 1)
  have hb : Measurable b := measurable_const.indicator hs
  have hB : ∀ γ, ‖b γ‖ ≤ (1 : ℝ) := by
    intro γ
    by_cases hγ : γ ∈ s <;> simp [b, hγ]
  have he := hConstraint b hb 1 hB
  rw [weakDivergenceFunctional_eq_iterated μ r b hb 1 hB φ hφ hc hS hF] at he
  have hleft : (fun γ => b γ * (∫ X : Plane, fderiv ℝ φ X (F (γ, X)) ∂volume)) =
      s.indicator (fun γ => ∫ X : Plane, fderiv ℝ φ X (F (γ, X)) ∂volume) := by
    funext γ
    by_cases hγ : γ ∈ s <;> simp [b, hγ]
  have hright : (fun γ => b γ * Q γ) = s.indicator Q := by
    funext γ
    by_cases hγ : γ ∈ s <;> simp [b, hγ]
  rw [hleft, hright, integral_indicator hs, integral_indicator hs] at he
  exact he

def smearedChargeRHS (ε : ℝ) (φ : Plane → ℝ) (γ : Configuration) : ℝ :=
  2 * Real.pi * ((∫ x, smearedChargeTest ε φ x ∂γ.measure) - ∫ x, φ (onAxis x))

theorem measurable_smearedChargeRHS (ε : ℝ) {φ : Plane → ℝ} (hφ : Measurable φ) :
    Measurable (smearedChargeRHS ε φ) :=
  measurable_const.mul ((measurable_counting_integral (measurable_smearedChargeTest ε hφ)).sub_const _)

private theorem continuous_test_axisIntegral (n : ℕ) (ν : Measure ℝ)
    [IsFiniteMeasureOnCompacts ν] :
    Continuous (fun t : SmoothBallTest n => ∫ x, t (onAxis x) ∂ν) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support
    (k := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) isCompact_Icc
  · exact ((continuous_smoothBallTest_value n).comp
      (continuous_fst.prodMk (continuous_onAxis.comp continuous_snd))).continuousOn
  · intro t x _ hx
    have hax : onAxis x ∉ localFieldBall n := by
      simpa [localFieldBall, Metric.mem_closedBall, dist_zero_right, norm_onAxis, abs_le] using hx
    exact image_eq_zero_of_notMem_tsupport (fun ht => hax (t.support_subset ht))

/-- For a common support ball, the smeared particle pairing is continuous in
the same value/derivative test topology as the original distributional pairing.
The auxiliary measure is finite because only a bounded interval of particles
can contribute to a compact test. -/
theorem continuous_test_smearedChargeIntegral (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (γ : Configuration) :
    Continuous (fun t : SmoothBallTest n => ∫ x, smearedChargeTest ε t x ∂γ.measure) := by
  let S : Set ℝ := Icc (-(((n : ℝ) + 1) + ε)) (((n : ℝ) + 1) + ε)
  let κ := γ.measure.restrict S
  let : IsFiniteMeasure κ := isFiniteMeasure_restrict.mpr (by
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact ENNReal.natCast_ne_top _)
  let addAxis : ℝ × Plane → Plane := fun p => p.2 + onAxis p.1
  have hAdd : Measurable addAxis := measurable_snd.add (continuous_onAxis.measurable.comp measurable_fst)
  let ν := (κ.prod (truncationCircleMeasure ε)).map addAxis
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have he (t : SmoothBallTest n) : (∫ X, t X ∂ν) =
      ∫ x, smearedChargeTest ε t x ∂γ.measure := by
    have hi : Integrable t.toFun ν := t.smooth.continuous.integrable_of_hasCompactSupport t.hasCompactSupport
    have hiProd : Integrable (t.toFun ∘ addAxis) (κ.prod (truncationCircleMeasure ε)) :=
      hi.comp_measurable hAdd
    calc
      _ = ∫ p, (t.toFun ∘ addAxis) p ∂κ.prod (truncationCircleMeasure ε) :=
        integral_map hAdd.aemeasurable t.smooth.continuous.aestronglyMeasurable
      _ = ∫ x, (∫ X, (t.toFun ∘ addAxis) (x, X) ∂truncationCircleMeasure ε) ∂κ :=
        integral_prod _ hiProd
      _ = ∫ x, smearedChargeTest ε t x ∂κ := by
        apply integral_congr_ae
        filter_upwards with x
        exact (smearedChargeTest_eq_integral ε t.smooth.continuous.measurable x).symm
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        smearedChargeTest_eq_zero_of_outside hε
          (fun X hX => image_eq_zero_of_notMem_tsupport (fun ht => hX (t.support_subset ht))) hx)
  have ht : Continuous (fun t : SmoothBallTest n => ∫ X, t X ∂ν) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support
      (k := localFieldBall n) (isCompact_closedBall _ _)
      (continuous_smoothBallTest_value n).continuousOn
    intro t X _ hX
    exact image_eq_zero_of_notMem_tsupport (fun hs => hX (t.support_subset hs))
  exact ht.congr he

theorem continuous_test_smearedResidual (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (γ : Configuration) (F : Plane → Plane) (hF : LocallyIntegrable F volume) :
    Continuous (fun t : SmoothBallTest n =>
      (∫ X, fderiv ℝ t.toFun X (F X)) - smearedChargeRHS ε t γ) := by
  have hfield : Continuous (fun t : SmoothBallTest n => ∫ X, fderiv ℝ t.toFun X (F X)) := by
    convert (continuous_test_divergenceResidual n γ F hF).add
      ((continuous_const (y := 2 * Real.pi)).mul ((continuous_test_axisIntegral n γ.measure).sub
        (continuous_test_axisIntegral n volume))) using 1
    funext t
    change (∫ X, fderiv ℝ t.toFun X (F X)) = divergenceResidual γ F t +
      2 * Real.pi * ((∫ x, t (onAxis x) ∂γ.measure) - ∫ x, t (onAxis x))
    unfold divergenceResidual
    ring
  exact hfield.sub ((continuous_const (y := 2 * Real.pi)).mul
    ((continuous_test_smearedChargeIntegral ε hε n γ).sub (continuous_test_axisIntegral n volume)))

theorem smearedDivergenceCompatible_iff_determiningBallTest (ε : ℝ) (hε : 0 < ε)
    (γ : Configuration) (F : Plane → Plane) (hF : LocallyIntegrable F volume) :
    SmearedDivergenceCompatible ε γ F ↔ ∀ n i : ℕ,
      (∫ X : Plane, fderiv ℝ (determiningBallTest n i).toFun X (F X)) =
        smearedChargeRHS ε (determiningBallTest n i) γ := by
  constructor
  · intro h n i
    exact h _ (determiningBallTest n i).smooth (determiningBallTest n i).hasCompactSupport
  · intro h φ hs hc
    obtain ⟨r, _, hr⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    let t : SmoothBallTest n := ⟨φ, hs, hr.trans
      (Metric.closedBall_subset_closedBall (by linarith : r ≤ (n : ℝ) + 1))⟩
    have hall : (fun t : SmoothBallTest n =>
        (∫ X, fderiv ℝ t.toFun X (F X)) - smearedChargeRHS ε t γ) = fun _ => 0 := by
      apply (denseRange_determiningBallTest n).equalizer
        (continuous_test_smearedResidual ε hε n γ F hF) continuous_const
      funext i
      exact sub_eq_zero.mpr (h n i)
    exact sub_eq_zero.mp (congrFun hall t)

/-- All countably determining smooth tests satisfy the smeared equation on
one common full-probability set. The test functions and signs are unchanged. -/
theorem ae_countable_smeared_tests_of_weak_constraints (μ : Measure Configuration)
    [IsProbabilityMeasure μ] (ε : ℝ) (F : Configuration × Plane → Plane)
    (hF : ∀ n : ℕ, MemLp F 2 (μ.prod (volume.restrict (strip ((n : ℝ) + 1)))))
    (hConstraint : ∀ (n i : ℕ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
      (hB : ∀ γ, ‖b γ‖ ≤ M),
      weakDivergenceFunctional μ ((n : ℝ) + 1) b hb M hB (determiningBallTest n i)
        ((determiningBallTest n i).smooth.of_le (by norm_num))
        (determiningBallTest n i).hasCompactSupport ((hF n).toLp F) =
        ∫ γ, b γ * smearedChargeRHS ε (determiningBallTest n i) γ ∂μ) :
    ∀ᵐ γ ∂μ, ∀ n i : ℕ,
      (∫ X : Plane, fderiv ℝ (determiningBallTest n i).toFun X (F (γ, X)) ∂volume) =
        smearedChargeRHS ε (determiningBallTest n i) γ := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro i
  apply ae_field_test_eq_of_weak_constraints μ ((n : ℝ) + 1) (determiningBallTest n i)
    ((determiningBallTest n i).smooth.of_le (by norm_num))
    (determiningBallTest n i).hasCompactSupport
    ((determiningBallTest n i).support_subset.trans (closedBall_subset_strip le_rfl))
    (hF n) (smearedChargeRHS ε (determiningBallTest n i))
    (measurable_smearedChargeRHS ε (determiningBallTest n i).smooth.continuous.measurable)
  exact hConstraint n i

/-- Joint strip L² control on the countable exhaustion gives locally L²
sections on one common full-probability set. -/
theorem ae_locallyLq_two_of_joint_strip_memLp (μ : Measure Configuration)
    [IsProbabilityMeasure μ] (F : Configuration × Plane → Plane) (hMeas : Measurable F)
    (hF : ∀ n : ℕ, MemLp F 2 (μ.prod (volume.restrict (strip ((n : ℝ) + 1))))) :
    ∀ᵐ γ ∂μ, LocallyLq 2 (fun X => F (γ, X)) := by
  have hsec (n : ℕ) : ∀ᵐ γ ∂μ,
      MemLp (fun X => F (γ, X)) 2 (volume.restrict (strip ((n : ℝ) + 1))) := by
    have hi := (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mp (hF n)
    filter_upwards [hi.prod_right_ae] with γ hγ
    exact (memLp_two_iff_integrable_sq_norm
      (hMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hγ
  filter_upwards [ae_all_iff.mpr hsec] with γ hγ
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hm := (hγ n).mono_measure (Measure.restrict_mono_set (μ := (volume : Measure Plane))
    (closedBall_subset_strip (by linarith : r ≤ (n : ℝ) + 1)))
  simpa using hm

/-- The continuous linear identities against bounded Borel configuration
coefficients imply the exact smeared distributional equation almost surely. -/
theorem ae_smearedDivergenceCompatible_of_weak_constraints (μ : Measure Configuration)
    [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) (F : Configuration × Plane → Plane)
    (hMeas : Measurable F)
    (hF : ∀ n : ℕ, MemLp F 2 (μ.prod (volume.restrict (strip ((n : ℝ) + 1)))))
    (hConstraint : ∀ (n i : ℕ) (b : Configuration → ℝ) (hb : Measurable b) (M : ℝ)
      (hB : ∀ γ, ‖b γ‖ ≤ M),
      weakDivergenceFunctional μ ((n : ℝ) + 1) b hb M hB (determiningBallTest n i)
        ((determiningBallTest n i).smooth.of_le (by norm_num))
        (determiningBallTest n i).hasCompactSupport ((hF n).toLp F) =
        ∫ γ, b γ * smearedChargeRHS ε (determiningBallTest n i) γ ∂μ) :
    ∀ᵐ γ ∂μ, SmearedDivergenceCompatible ε γ (fun X => F (γ, X)) := by
  filter_upwards [ae_locallyLq_two_of_joint_strip_memLp μ F hMeas hF,
    ae_countable_smeared_tests_of_weak_constraints μ ε F hF hConstraint] with γ hγL hγT
  exact (smearedDivergenceCompatible_iff_determiningBallTest ε hε γ _
    (hγL.locallyIntegrable (by norm_num))).mpr hγT

/-- Unit intensity supplies the first moment of every bounded Borel count. -/
theorem integrable_count_of_unitIntensity {P : PointProcess} (hI : UnitIntensity P)
    {S : Set ℝ} (hS : MeasurableSet S) (hBound : Bornology.IsBounded S) :
    Integrable (fun γ : Configuration => (γ.count S : ℝ)) (P : Measure Configuration) := by
  refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count hS)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he : (∫⁻ γ : Configuration, ENNReal.ofReal ‖(γ.count S : ℝ)‖
      ∂(P : Measure Configuration)) = volume S := by
    calc
      _ = ∫⁻ γ : Configuration, γ.measure S ∂(P : Measure Configuration) := by
        apply lintegral_congr
        intro γ
        rw [γ.measure_eq_count hS hBound]
        simp
      _ = _ := hI S hS hBound
  rw [he]
  exact hBound.measure_lt_top

/-- The smeared charge in a compact continuous test is integrable under a
unit-intensity process. Smoothness is not needed for this first-moment bound. -/
theorem integrable_smearedChargeRHS {P : PointProcess} (hI : UnitIntensity P)
    {ε : ℝ} (hε : 0 < ε) {φ : Plane → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (smearedChargeRHS ε φ) (P : Measure Configuration) := by
  obtain ⟨R, _, hR⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport φ) from hc).bddAbove_image hφ.norm.continuousOn
  let M := max 0 C
  have hM : ∀ X, ‖φ X‖ ≤ M := by
    intro X
    by_cases hX : X ∈ tsupport φ
    · exact (hC (mem_image_of_mem _ hX)).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hX, norm_zero]
      exact le_max_left _ _
  let S : Set ℝ := Icc (-(R + ε)) (R + ε)
  have hs : MeasurableSet S := measurableSet_Icc
  have hsb : Bornology.IsBounded S := Metric.isBounded_Icc _ _
  have hcount := integrable_count_of_unitIntensity hI hs hsb
  have hbound (γ : Configuration) : ‖∫ x, smearedChargeTest ε φ x ∂γ.measure‖ ≤
      M * (γ.count S : ℝ) := by
    let ν := γ.measure.restrict S
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
      rw [γ.measure_eq_count hs hsb]
      exact ENNReal.natCast_ne_top _)
    have he : (∫ x, smearedChargeTest ε φ x ∂ν) = ∫ x, smearedChargeTest ε φ x ∂γ.measure :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        smearedChargeTest_eq_zero_of_outside hε
          (fun X hX => image_eq_zero_of_notMem_tsupport (fun ht => hX (hR ht))) hx)
    have hn := norm_integral_le_of_norm_le_const (μ := ν)
      (Eventually.of_forall (fun x => norm_smearedChargeTest_le ε hφ.measurable hM x))
    have hmass : ν.real univ = (γ.count S : ℝ) := by
      rw [Measure.real_def, show ν univ = γ.measure S from Measure.restrict_apply_univ S,
        γ.measure_eq_count hs hsb]
      simp
    rw [he, hmass] at hn
    simpa only [mul_comm] using hn
  have hm : Measurable (fun γ : Configuration => ∫ x, smearedChargeTest ε φ x ∂γ.measure) :=
    measurable_counting_integral (measurable_smearedChargeTest ε hφ.measurable)
  have hi := (hcount.const_mul M).mono' hm.aestronglyMeasurable (Eventually.of_forall hbound)
  exact (hi.sub (integrable_const (∫ x, φ (onAxis x)))).const_mul (2 * Real.pi)

end
end SineBetaDLR
end
