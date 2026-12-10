module

public import SineBetaDLR.SmearedDivergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- A compactly supported test and its derivative can be inserted into the
weak pairing by bounded smooth approximation. -/
structure SmoothTestApproximation (φ : Plane → ℝ) (D : Plane → (Plane →L[ℝ] ℝ)) where
  tests : ℕ → Plane → ℝ
  radius : ℝ
  valueBound : ℝ
  derivativeBound : ℝ
  smooth : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tests n)
  test_zero : ∀ n X, X ∉ Metric.closedBall (0 : Plane) radius → tests n X = 0
  derivative_zero : ∀ X, X ∉ Metric.closedBall (0 : Plane) radius → D X = 0
  value_le : ∀ n X, ‖tests n X‖ ≤ valueBound
  derivative_le : ∀ n X, ‖fderiv ℝ (tests n) X‖ ≤ derivativeBound
  tendsto_value : ∀ X, Tendsto (fun n => tests n X) atTop (𝓝 (φ X))
  tendsto_derivative : ∀ᵐ X ∂volume, Tendsto (fun n => fderiv ℝ (tests n) X) atTop (𝓝 (D X))

namespace SmoothTestApproximation

variable {φ : Plane → ℝ} {D : Plane → (Plane →L[ℝ] ℝ)}

theorem measurable (h : SmoothTestApproximation φ D) : Measurable φ :=
  measurable_of_tendsto_metrizable (fun n => (h.smooth n).continuous.measurable)
    (tendsto_pi_nhds.mpr h.tendsto_value)

theorem compact_support (h : SmoothTestApproximation φ D) (n : ℕ) :
    HasCompactSupport (h.tests n) :=
  HasCompactSupport.intro (isCompact_closedBall _ _) (h.test_zero n)

theorem limit_zero (h : SmoothTestApproximation φ D) (X : Plane)
    (hX : X ∉ Metric.closedBall (0 : Plane) h.radius) : φ X = 0 := by
  have hl := h.tendsto_value X
  have hz : (fun n => h.tests n X) = (fun _ => (0 : ℝ)) := funext fun n => h.test_zero n X hX
  rw [hz] at hl
  exact (tendsto_nhds_unique tendsto_const_nhds hl).symm

/-- The approximation is preserved by translation of the compact test. -/
def translate (h : SmoothTestApproximation φ D) (a : Plane) :
    SmoothTestApproximation (fun X => φ (X - a)) (fun X => D (X - a)) := by
  have hoff (X : Plane) (hx : X ∉ Metric.closedBall (0 : Plane) (h.radius + ‖a‖)) :
      X - a ∉ Metric.closedBall (0 : Plane) h.radius := by
    intro hin
    have hIn : ‖X - a‖ ≤ h.radius := by simpa only [Metric.mem_closedBall, dist_zero_right] using hin
    have hX := norm_le_norm_add_norm_sub' X a
    apply hx
    have hx' : ‖X‖ ≤ h.radius + ‖a‖ := by linarith
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx'
  have hf (n : ℕ) (X : Plane) : fderiv ℝ (fun Y => h.tests n (Y-a)) X =
      fderiv ℝ (h.tests n) (X-a) := by
    simpa only [sub_eq_add_neg] using
      (fderiv_comp_add_right (𝕜 := ℝ) (f := h.tests n) (x := X) (-a))
  refine ⟨fun n X => h.tests n (X - a), h.radius + ‖a‖, h.valueBound, h.derivativeBound,
    fun n => (h.smooth n).comp (contDiff_id.sub contDiff_const),
    fun n X hX => h.test_zero n (X - a) (hoff X hX),
    fun X hX => h.derivative_zero _ (hoff X hX),
    fun n X => h.value_le n (X-a), fun n X => ?_,
    fun X => h.tendsto_value (X-a), ?_⟩
  · rw [hf]
    exact h.derivative_le n (X-a)
  · have hPres := measurePreserving_sub_right (volume : Measure Plane) a
    filter_upwards [hPres.quasiMeasurePreserving.ae h.tendsto_derivative] with X hX
    simpa only [hf] using hX

/-- Smooth approximations combine under addition of compact tests. -/
def add {ψ : Plane → ℝ} {E : Plane → (Plane →L[ℝ] ℝ)}
    (h : SmoothTestApproximation φ D) (k : SmoothTestApproximation ψ E) :
    SmoothTestApproximation (fun X => φ X + ψ X) (fun X => D X + E X) := by
  have hR (X : Plane) (hx : X ∉ Metric.closedBall (0 : Plane) (max h.radius k.radius)) :
      X ∉ Metric.closedBall (0 : Plane) h.radius ∧ X ∉ Metric.closedBall (0 : Plane) k.radius :=
    ⟨fun hi => hx (Metric.closedBall_subset_closedBall (le_max_left _ _) hi),
      fun hi => hx (Metric.closedBall_subset_closedBall (le_max_right _ _) hi)⟩
  have hf (n : ℕ) (X : Plane) : fderiv ℝ (fun Y => h.tests n Y + k.tests n Y) X =
      fderiv ℝ (h.tests n) X + fderiv ℝ (k.tests n) X :=
    fderiv_add ((h.smooth n).differentiable (by norm_num)).differentiableAt
      ((k.smooth n).differentiable (by norm_num)).differentiableAt
  refine ⟨fun n X => h.tests n X + k.tests n X, max h.radius k.radius,
    h.valueBound + k.valueBound, h.derivativeBound + k.derivativeBound,
    fun n => (h.smooth n).add (k.smooth n), ?_, ?_, ?_, ?_,
    fun X => (h.tendsto_value X).add (k.tendsto_value X), ?_⟩
  · intro n X hx
    rw [h.test_zero n X (hR X hx).1, k.test_zero n X (hR X hx).2, add_zero]
  · intro X hx
    rw [h.derivative_zero X (hR X hx).1, k.derivative_zero X (hR X hx).2, add_zero]
  · intro n X
    exact (norm_add_le _ _).trans (add_le_add (h.value_le n X) (k.value_le n X))
  · intro n X
    rw [hf]
    exact (norm_add_le _ _).trans (add_le_add (h.derivative_le n X) (k.derivative_le n X))
  · filter_upwards [h.tendsto_derivative, k.tendsto_derivative] with X hX kX
    simpa only [hf] using hX.add kX

def zero : SmoothTestApproximation (fun _ => 0) (fun _ => 0) where
  tests := fun _ _ => 0
  radius := 0
  valueBound := 0
  derivativeBound := 0
  smooth := fun _ => contDiff_const
  test_zero := fun _ _ _ => rfl
  derivative_zero := fun _ _ => rfl
  value_le := fun _ _ => by simp
  derivative_le := fun _ _ => by simp [fderiv_const_apply]
  tendsto_value := fun _ => tendsto_const_nhds
  tendsto_derivative := ae_of_all _ fun _ => by simp [fderiv_const_apply]

theorem nonempty_finsetSum {ι : Type*} (s : Finset ι)
    {f : ι → Plane → ℝ} {G : ι → Plane → (Plane →L[ℝ] ℝ)}
    (h : ∀ i ∈ s, Nonempty (SmoothTestApproximation (f i) (G i))) :
    Nonempty (SmoothTestApproximation (fun X => ∑ i ∈ s, f i X) (fun X => ∑ i ∈ s, G i X)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (⟨zero⟩ : Nonempty (SmoothTestApproximation (fun _ => 0) (fun _ => 0)))
  | @insert a s ha ih =>
    obtain ⟨haApprox⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨hsApprox⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using
      (⟨haApprox.add hsApprox⟩ : Nonempty (SmoothTestApproximation _ _))

private theorem derivative_test_zero (h : SmoothTestApproximation φ D) (n : ℕ)
    (X : Plane) (hX : X ∉ Metric.closedBall (0 : Plane) h.radius) :
    fderiv ℝ (h.tests n) X = 0 := by
  apply fderiv_of_notMem_tsupport
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hOpen : IsOpen (Metric.closedBall (0 : Plane) h.radius)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  filter_upwards [hOpen.mem_nhds hX] with Y hY
  exact h.test_zero n Y hY

theorem tendsto_fieldPairing (h : SmoothTestApproximation φ D) {F : Plane → Plane}
    (hF : LocallyIntegrable F volume) :
    Tendsto (fun n => ∫ X, fderiv ℝ (h.tests n) X (F X)) atTop
      (𝓝 (∫ X, D X (F X))) := by
  let S := Metric.closedBall (0 : Plane) h.radius
  let μ := (volume : Measure Plane).restrict S
  let f := fun n X => fderiv ℝ (h.tests n) X (F X)
  let g := fun X => D X (F X)
  have hFμ : Integrable F μ := hF.integrableOn_isCompact (isCompact_closedBall _ _)
  have hz (n : ℕ) : (∫ X, f n X) = ∫ X, f n X ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX =>
      by simp only [f, h.derivative_test_zero n X hX, zero_apply]).symm
  have hgz : (∫ X, g X) = ∫ X, g X ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX =>
      by simp only [g, h.derivative_zero X hX, zero_apply]).symm
  have hDeriv (n : ℕ) : Continuous (fderiv ℝ (h.tests n)) :=
    ((h.smooth n).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).continuous_fderiv
      (by norm_num)
  change Tendsto (fun n => ∫ X, f n X) atTop (𝓝 (∫ X, g X))
  simp_rw [hz, hgz]
  apply tendsto_integral_of_dominated_convergence (fun X => h.derivativeBound * ‖F X‖)
  · intro n
    exact (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
      hFμ.aestronglyMeasurable (hDeriv n).aestronglyMeasurable
  · exact hFμ.norm.const_mul _
  · intro n
    exact ae_of_all _ fun X => ((fderiv ℝ (h.tests n) X).le_opNorm (F X)).trans
      (mul_le_mul_of_nonneg_right (h.derivative_le n X) (norm_nonneg _))
  · filter_upwards [ae_restrict_of_ae h.tendsto_derivative] with X hX
    exact ((ContinuousLinearMap.apply ℝ ℝ (F X)).continuous.tendsto (D X)).comp hX

private theorem tendsto_counted_on_interval (γ : Configuration) {r M : ℝ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hz : ∀ n x, x ∉ Icc (-r) r → f n x = 0)
    (hg : ∀ x, x ∉ Icc (-r) r → g x = 0)
    (hB : ∀ n x, ‖f n x‖ ≤ M)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f n x ∂γ.measure) atTop (𝓝 (∫ x, g x ∂γ.measure)) := by
  let S := Icc (-r) r
  let μ := γ.measure.restrict S
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
    exact ENNReal.natCast_ne_top _)
  have he (n : ℕ) : (∫ x, f n x ∂γ.measure) = ∫ x, f n x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hz n)).symm
  have he' : (∫ x, g x ∂γ.measure) = ∫ x, g x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hg).symm
  simp_rw [he, he']
  exact tendsto_integral_of_dominated_convergence (fun _ : ℝ => M)
    (fun n => (hf n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (hB n))
    (ae_of_all _ ht)

theorem tendsto_chargePairing (h : SmoothTestApproximation φ D) (γ : Configuration) :
    Tendsto (fun n => ∫ x, h.tests n (onAxis x) ∂γ.measure) atTop
      (𝓝 (∫ x, φ (onAxis x) ∂γ.measure)) := by
  have hAx {x : ℝ} (hx : x ∉ Icc (-h.radius) h.radius) :
      onAxis x ∉ Metric.closedBall (0 : Plane) h.radius := by
    intro hX
    apply hx
    exact abs_le.mp (by simpa only [Metric.mem_closedBall, dist_zero_right, norm_onAxis] using hX)
  exact tendsto_counted_on_interval γ
    (fun n => ((h.smooth n).continuous.comp continuous_onAxis).measurable)
    (fun n _ hx => h.test_zero n _ (hAx hx))
    (fun _ hx => h.limit_zero _ (hAx hx))
    (fun n x => h.value_le n (onAxis x))
    (fun x => h.tendsto_value (onAxis x))

theorem tendsto_backgroundPairing (h : SmoothTestApproximation φ D) :
    Tendsto (fun n => ∫ x, h.tests n (onAxis x)) atTop
      (𝓝 (∫ x, φ (onAxis x))) := by
  let S := Icc (-h.radius) h.radius
  let μ := (volume : Measure ℝ).restrict S
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hAx {x : ℝ} (hx : x ∉ S) : onAxis x ∉ Metric.closedBall (0 : Plane) h.radius := by
    intro hX
    apply hx
    exact abs_le.mp (by simpa only [Metric.mem_closedBall, dist_zero_right, norm_onAxis] using hX)
  have he (n : ℕ) : (∫ x, h.tests n (onAxis x)) = ∫ x, h.tests n (onAxis x) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => h.test_zero n _ (hAx hx)).symm
  have he' : (∫ x, φ (onAxis x)) = ∫ x, φ (onAxis x) ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => h.limit_zero _ (hAx hx)).symm
  simp_rw [he, he']
  exact tendsto_integral_of_dominated_convergence (fun _ : ℝ => h.valueBound)
    (fun n => ((h.smooth n).continuous.comp continuous_onAxis).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => h.value_le n (onAxis x))
    (ae_of_all _ fun x => h.tendsto_value (onAxis x))

end SmoothTestApproximation

theorem SmoothTestApproximation.tendsto_smearedChargePairing {φ : Plane → ℝ}
    {D : Plane → (Plane →L[ℝ] ℝ)} (h : SmoothTestApproximation φ D) (γ : Configuration)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ∫ x, smearedChargeTest ε (h.tests n) x ∂γ.measure) atTop
      (𝓝 (∫ x, smearedChargeTest ε φ x ∂γ.measure)) := by
  have hm (n : ℕ) := (h.smooth n).continuous.measurable
  apply SmoothTestApproximation.tendsto_counted_on_interval (r := h.radius + ε) γ
    (fun n => measurable_smearedChargeTest ε (hm n))
    (fun n _ hx => smearedChargeTest_eq_zero_of_outside hε (h.test_zero n) hx)
    (fun _ hx => smearedChargeTest_eq_zero_of_outside hε h.limit_zero hx)
    (fun n x => norm_smearedChargeTest_le ε (hm n) (h.value_le n) x)
  intro x
  simp_rw [smearedChargeTest_eq_integral ε (hm _)]
  rw [smearedChargeTest_eq_integral ε h.measurable]
  apply tendsto_integral_of_dominated_convergence (fun _ : Plane => h.valueBound)
  · intro n
    exact ((h.smooth n).continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => ae_of_all _ fun X => h.value_le n (X + onAxis x)
  · exact ae_of_all _ fun X => h.tendsto_value (X + onAxis x)

theorem SmearedDivergenceCompatible.pairing_of_smoothApproximation
    {γ : Configuration} {F : Plane → Plane} {φ : Plane → ℝ}
    {D : Plane → (Plane →L[ℝ] ℝ)} {ε : ℝ}
    (hF : SmearedDivergenceCompatible ε γ F) (hL : LocallyIntegrable F volume)
    (hε : 0 < ε) (h : SmoothTestApproximation φ D) :
    (∫ X, D X (F X)) =
      2 * Real.pi * ((∫ x, smearedChargeTest ε φ x ∂γ.measure) - ∫ x, φ (onAxis x)) := by
  have hPair := h.tendsto_fieldPairing hL
  have hSmeared := h.tendsto_smearedChargePairing γ hε
  have hBackground := h.tendsto_backgroundPairing
  have hRhs := (hSmeared.sub hBackground).const_mul (2 * Real.pi)
  have hEq (n : ℕ) := hF (h.tests n) (h.smooth n) (h.compact_support n)
  simp_rw [hEq] at hPair
  exact tendsto_nhds_unique hPair hRhs

end

end SineBetaDLR

end
