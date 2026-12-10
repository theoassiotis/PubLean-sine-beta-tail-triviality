module

public import SineBetaDLR.AnnularField
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

local instance periodicFieldAnnular_configurationTopology : TopologicalSpace Configuration :=
  Configuration.vagueTopology

/-- The correction between two positive cutoffs has its Coulomb singularity
cancelled. The two radii are the only discontinuity sets. -/
def cutoffAnnularGradient (α η : ℝ) (X : Plane) : Plane :=
  truncationGradient η X - truncationGradient α X

private theorem measurable_cutoffAnnularGradient (α η : ℝ) :
    Measurable (cutoffAnnularGradient α η) :=
  (measurable_truncationGradient η).sub (measurable_truncationGradient α)

private theorem cutoffAnnularGradient_eq_zero_of_le {α η : ℝ} (h : α ≤ η)
    {X : Plane} (hX : η ≤ ‖X‖) : cutoffAnnularGradient α η X = 0 := by
  simp [cutoffAnnularGradient, truncationGradient, not_lt.mpr hX, not_lt.mpr (h.trans hX)]

private theorem norm_cutoffAnnularGradient_le {α η : ℝ} (hα : 0 < α) (h : α ≤ η)
    (X : Plane) : ‖cutoffAnnularGradient α η X‖ ≤ α⁻¹ := by
  rcases h.eq_or_lt with rfl | hlt
  · simp [cutoffAnnularGradient, inv_nonneg.mpr hα.le]
  rw [cutoffAnnularGradient, norm_sub_rev]
  exact norm_annularGradient_le hα hlt X

private theorem continuousAt_cutoffAnnularGradient {α η : ℝ} (hα : 0 < α) (h : α ≤ η)
    {X : Plane} (hαX : ‖X‖ ≠ α) (hηX : ‖X‖ ≠ η) :
    ContinuousAt (cutoffAnnularGradient α η) X := by
  rcases lt_or_gt_of_ne hαX with hlt | hgt
  · have hz : cutoffAnnularGradient α η =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hlt] with Y hY
      simp [cutoffAnnularGradient, truncationGradient, hY, hY.trans_le h]
    exact continuousAt_const.congr hz.symm
  rcases lt_or_gt_of_ne hηX with hlt | hge
  · have hz : cutoffAnnularGradient α η =ᶠ[𝓝 X] fun Y => -(‖Y‖ ^ 2)⁻¹ • Y := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hgt,
        continuous_norm.continuousAt.eventually_lt continuousAt_const hlt] with Y hY₁ hY₂
      simp [cutoffAnnularGradient, truncationGradient, not_lt.mpr hY₁.le, hY₂]
    have hc : ContinuousAt (fun Y : Plane => -(‖Y‖ ^ 2)⁻¹ • Y) X :=
      ((continuous_norm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (hα.trans hgt).ne')).neg.smul
        continuousAt_id
    exact hc.congr hz.symm
  have hz : cutoffAnnularGradient α η =ᶠ[𝓝 X] fun _ => 0 := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hge] with Y hY
    exact cutoffAnnularGradient_eq_zero_of_le h hY.le
  exact continuousAt_const.congr hz.symm

private theorem memLp_cutoffAnnularGradient_shift {α η : ℝ} (hα : 0 < α) (h : α ≤ η)
    (c : Plane) {U : Set Plane} :
    MemLp (fun X => cutoffAnnularGradient α η (X - c)) 2 (volume.restrict U) := by
  let K := Metric.closedBall c η
  have hK : MeasurableSet K := measurableSet_closedBall
  have hFin : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let _ := hFin
  have hMu : MemLp (fun X => cutoffAnnularGradient α η (X - c)) 2
      ((volume : Measure Plane).restrict K) :=
    MemLp.of_bound
      ((measurable_cutoffAnnularGradient α η).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (α⁻¹) (ae_of_all _ fun X => norm_cutoffAnnularGradient_le hα h (X-c))
  have hEq : K.indicator (fun X => cutoffAnnularGradient α η (X - c)) =
      fun X => cutoffAnnularGradient α η (X - c) := by
    funext X
    by_cases hX : X ∈ K
    · exact indicator_of_mem hX _
    rw [indicator_of_notMem hX]
    symm
    apply cutoffAnnularGradient_eq_zero_of_le h
    exact (lt_of_not_ge (fun hm => hX (by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hm))).le
  have hUniv := (memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr hMu
  rw [hEq] at hUniv
  exact hUniv.mono_measure Measure.restrict_le_self

/-- The translated correction kernel paired with any L² test on a fixed
vertical strip. -/
def cutoffAnnularPairingTest (α η t : ℝ) {U : Set Plane}
    (v : Lp Plane 2 (volume.restrict U)) (a : ℝ) : ℝ :=
  ∫ X, ⟪cutoffAnnularGradient α η (X - onAxis (a-t)), v X⟫ ∂(volume.restrict U)

theorem continuous_cutoffAnnularPairingTest {α η t : ℝ} (hα : 0 < α) (h : α ≤ η)
    {U : Set Plane} (v : Lp Plane 2 (volume.restrict U)) :
    Continuous (cutoffAnnularPairingTest α η t v) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let μ := (volume : Measure Plane).restrict U
  let c := onAxis (a-t)
  let K := Metric.closedBall c (η+1)
  have hK : MeasurableSet K := measurableSet_closedBall
  have hFin : μ K < ⊤ := (Measure.restrict_le_self K).trans_lt measure_closedBall_lt_top
  have hv : IntegrableOn v K μ := integrableOn_Lp_of_measure_ne_top v (by norm_num) hFin.ne
  unfold cutoffAnnularPairingTest ContinuousAt
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (bound := K.indicator (fun X => α⁻¹ * ‖v X‖))
  · apply Eventually.of_forall
    intro b
    exact (((measurable_cutoffAnnularGradient α η).comp
      (measurable_id.sub (measurable_const (a := onAxis (b-t))))).aestronglyMeasurable.inner
        (Lp.stronglyMeasurable v).aestronglyMeasurable)
  · have hNear : ∀ᶠ b in 𝓝 a, ‖onAxis (b-t) - c‖ < 1 := by
      have hc : Continuous (fun b : ℝ => ‖onAxis (b-t) - c‖) :=
        ((continuous_onAxis.comp (continuous_id.sub continuous_const)).sub continuous_const).norm
      apply hc.continuousAt.eventually_lt continuousAt_const
      simp [c]
    filter_upwards [hNear] with b hb
    apply ae_of_all
    intro X
    by_cases hX : X ∈ K
    · rw [indicator_of_mem hX]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_cutoffAnnularGradient_le hα h _) (norm_nonneg _))
    rw [indicator_of_notMem hX, cutoffAnnularGradient_eq_zero_of_le h, inner_zero_left, norm_zero]
    have hFar : η+1 < ‖X-c‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hX
    have hTri' : ‖X-c‖ ≤ ‖X - onAxis (b-t)‖ + ‖onAxis (b-t)-c‖ := by
      convert norm_add_le (X-onAxis (b-t)) (onAxis (b-t)-c) using 1
      abel_nf
    linarith
  · exact (integrable_indicator_iff hK).mpr (hv.norm.const_mul _)
  · have hNoSphere (r : ℝ) : ∀ᵐ X ∂μ, ‖X-c‖ ≠ r := by
      have hs : (volume : Measure Plane) (Metric.sphere c r) = 0 := Measure.addHaar_sphere volume c r
      have he : ∀ᵐ X ∂(volume : Measure Plane), X ∉ Metric.sphere c r := by
        rw [ae_iff]
        simpa only [not_not, ofPred_mem_eq] using hs
      exact (ae_restrict_of_ae he).mono (fun X hX => by simpa [Metric.mem_sphere, dist_eq_norm] using hX)
    filter_upwards [hNoSphere α, hNoSphere η] with X hXα hXη
    have hCont : Continuous (fun b : ℝ => X - onAxis (b-t)) :=
      continuous_const.sub (continuous_onAxis.comp (continuous_id.sub continuous_const))
    have hk := ContinuousAt.comp' (f := fun b : ℝ => X - onAxis (b-t))
      (g := cutoffAnnularGradient α η) (x := a)
      (continuousAt_cutoffAnnularGradient hα h hXα hXη) hCont.continuousAt
    exact (hk.inner (continuousAt_const (y := v X))).tendsto

private theorem cutoffAnnularGradient_eq_zero_of_horizontal {α η t R a : ℝ}
    (h : α ≤ η) {X : Plane} (hX : |X 0 + t| ≤ R) (ha : a ∉ Icc (-(R+η)) (R+η)) :
    cutoffAnnularGradient α η (X - onAxis (a-t)) = 0 := by
  apply cutoffAnnularGradient_eq_zero_of_le h
  have hCoord : |X 0 + t - a| ≤ ‖X - onAxis (a-t)‖ := by
    convert PiLp.norm_apply_le (X - onAxis (a-t)) 0 using 1
    simp [onAxis, PiLp.sub_apply, Real.norm_eq_abs]
    ring_nf
  have hTri : |a| ≤ |X 0 + t - a| + |X 0 + t| := by
    simpa only [← abs_neg (X 0 + t - a), neg_sub, sub_add_cancel] using
      abs_add_le (a - (X 0 + t)) (X 0 + t)
  have ha' : R+η < |a| := lt_of_not_ge (fun ha' => ha (abs_le.mp ha'))
  linarith

theorem hasCompactSupport_cutoffAnnularPairingTest {α η t R : ℝ} (h : α ≤ η)
    {U : Set Plane} (hU : MeasurableSet U) (hB : ∀ X ∈ U, |X 0 + t| ≤ R)
    (v : Lp Plane 2 (volume.restrict U)) : HasCompactSupport (cutoffAnnularPairingTest α η t v) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(R+η)) (R+η)) isCompact_Icc
  intro a ha
  by_contra he
  apply ha
  unfold cutoffAnnularPairingTest
  refine integral_eq_zero_of_ae (Filter.Eventually.mono (ae_restrict_mem hU) fun X hX => ?_)
  dsimp only [Pi.zero_apply]
  rw [cutoffAnnularGradient_eq_zero_of_horizontal h (hB X hX) he, inner_zero_left]

private theorem cutoffAnnularGradient_translate (X : Plane) (t a : ℝ) :
    X - onAxis (a-t) = X + onAxis t - onAxis a := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.sub_apply, onAxis]
  ring

private theorem cutoffCorrection_sub_eq_sum_on_boundedHorizontal
    (γ : Configuration) {α η t R : ℝ} (h : α ≤ η) {X : Plane} (hX : |X 0 + t| ≤ R)
    {n : ℕ} {a : Fin n → ℝ}
    (ha : Configuration.ofTuple a = γ.restrict (Icc (-(R+η)) (R+η)) measurableSet_Icc) :
    cutoffCorrection γ η (X + onAxis t) - cutoffCorrection γ α (X + onAxis t) =
      ∑ i, cutoffAnnularGradient α η (X - onAxis (a i-t)) := by
  rw [cutoffCorrection, cutoffCorrection, ← integral_sub (integrable_cutoffCorrection_term _ _ _)
    (integrable_cutoffCorrection_term _ _ _)]
  change (∫ x, cutoffAnnularGradient α η (X + onAxis t - onAxis x) ∂γ.measure) = _
  simp_rw [← cutoffAnnularGradient_translate]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => cutoffAnnularGradient_eq_zero_of_horizontal h hX hx),
    ← show (Configuration.ofTuple a).measure = γ.measure.restrict (Icc (-(R+η)) (R+η)) from
      congrArg Configuration.measure ha, Configuration.integral_ofTuple]

/-- The difference of two cutoff corrections is square integrable on any
fixed horizontally bounded strip, including configurations with multiplicity. -/
theorem memLp_cutoffCorrection_sub_shift {α η t R : ℝ} (hα : 0 < α) (h : α ≤ η)
    (γ : Configuration) {U : Set Plane} (hU : MeasurableSet U) (hB : ∀ X ∈ U, |X 0 + t| ≤ R) :
    MemLp (fun X => cutoffCorrection γ η (X + onAxis t) - cutoffCorrection γ α (X + onAxis t))
      2 (volume.restrict U) := by
  obtain ⟨a, ha⟩ := Configuration.exists_tuple_of_mem_fibre measurableSet_Icc
    (γ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc (-(R+η)) (R+η)))
  have hL : MemLp (fun X => ∑ i, cutoffAnnularGradient α η (X - onAxis ((a i : ℝ)-t)))
      2 (volume.restrict U) := memLp_finsetSum _ fun i _ => memLp_cutoffAnnularGradient_shift hα h _
  exact hL.ae_eq ((ae_restrict_mem hU).mono fun X hX =>
    (cutoffCorrection_sub_eq_sum_on_boundedHorizontal γ h (hB X hX) ha).symm)

/-- Annular correction pairings are vague continuous, with the test allowed
to be any L² element on the fixed vertical strip. -/
theorem continuous_cutoffCorrection_sub_shift_pairing {α η t R : ℝ} (hα : 0 < α) (h : α ≤ η)
    {U : Set Plane} (hU : MeasurableSet U) (hB : ∀ X ∈ U, |X 0 + t| ≤ R)
    (v : Lp Plane 2 (volume.restrict U)) :
    Continuous (fun γ : Configuration => ∫ X,
      ⟪cutoffCorrection γ η (X + onAxis t) - cutoffCorrection γ α (X + onAxis t), v X⟫
        ∂(volume.restrict U)) := by
  let f := cutoffAnnularPairingTest α η t v
  have hf := continuous_cutoffAnnularPairingTest (t := t) hα h v
  have hfc := hasCompactSupport_cutoffAnnularPairingTest h hU hB v
  convert Configuration.continuous_integral_test f hf hfc using 1
  funext γ
  obtain ⟨a, ha⟩ := Configuration.exists_tuple_of_mem_fibre measurableSet_Icc
    (γ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc (-(R+η)) (R+η)))
  calc
    _ = ∫ X, ∑ i, ⟪cutoffAnnularGradient α η (X - onAxis ((a i : ℝ)-t)), v X⟫
      ∂(volume.restrict U) := by
      refine integral_congr_ae ((ae_restrict_mem hU).mono fun X hX => ?_)
      dsimp only
      rw [cutoffCorrection_sub_eq_sum_on_boundedHorizontal γ h (hB X hX) ha, sum_inner]
    _ = ∑ i, f (a i : ℝ) := by
      rw [integral_finsetSum]
      · rfl
      intro i _
      let K (X : Plane) := cutoffAnnularGradient α η (X - onAxis ((a i : ℝ)-t))
      have hK := memLp_cutoffAnnularGradient_shift hα h (onAxis ((a i : ℝ)-t)) (U := U)
      exact (L2.integrable_inner (𝕜 := ℝ) (hK.toLp K) v).congr
        ((hK.coeFn_toLp).mono fun X hX => congrArg (fun z : Plane => ⟪z, v X⟫) hX)
    _ = ∫ a, f a ∂γ.measure := by
      rw [← Configuration.integral_ofTuple, ha]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro a ha
      unfold f cutoffAnnularPairingTest
      refine integral_eq_zero_of_ae ((ae_restrict_mem hU).mono fun X hX => ?_)
      dsimp only [Pi.zero_apply]
      rw [cutoffAnnularGradient_eq_zero_of_horizontal h (hB X hX) ha, inner_zero_left]

end

end SineBetaDLR

end
