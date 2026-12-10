module

public import SineBetaDLR.CircularLimitIntensity
public import SineBetaDLR.CircularArcVarianceFromCumulative
public import SineBetaDLR.VagueIntervalCount

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

local instance instVagueTopologyCircularLimitVariance : TopologicalSpace Configuration := Configuration.vagueTopology

def intervalVarianceTest (a b : ℝ) (γ : Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (((γ.count (Icc a b) : ℝ) - (b - a)) ^ 2)

private theorem measurable_intervalVarianceTest (a b : ℝ) :
    Measurable (intervalVarianceTest a b) :=
  ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count measurableSet_Icc)).sub_const _).pow_const 2).ennreal_ofReal

/-- The finite arc estimate transfers to each fixed interval of the centered
representative, once the whole interval is inside the fundamental cell. -/
theorem eventually_circularConfigurationLaw_interval_variance_le
    {β : ℝ} (hβ : 0 < β) {B : ℝ → ℝ≥0∞}
    (hC : ∀ (N : ℕ), 0 < N → ∀ a b : ℝ,
      0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ, ENNReal.ofReal (((γ.count (Icc a b) : ℝ) - (b - a)) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ B (b - a))
    {a b : ℝ} (hab : a ≤ b) :
    ∀ᶠ N : ℕ in atTop,
      (∫⁻ γ, intervalVarianceTest a b γ ∂circularConfigurationLaw β N) ≤
        B (b - a) := by
  have hNreal := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hNreal.eventually
    (eventually_gt_atTop (2 * max (max (-a) b) (b-a)))] with N hN hLarge
  let P := periodicCircularProcess β hβ N hN
  let s := circularCell N
  have hS : MeasurableSet s := measurableSet_Ico
  have hs : Icc a b ⊆ s := by
    intro x hx
    have haN : -a ≤ max (max (-a) b) (b-a) := (le_max_left _ _).trans (le_max_left _ _)
    have hbN : b ≤ max (max (-a) b) (b-a) := (le_max_right _ _).trans (le_max_left _ _)
    change -(N : ℝ)/2 ≤ x ∧ x < (N : ℝ)/2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hCount (γ : Configuration) : (γ.restrict s hS).count (Icc a b) = γ.count (Icc a b) := by
    unfold Configuration.count
    change ⌊((γ.measure.restrict s) (Icc a b)).toReal⌋₊ = _
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hs]
  rw [← periodicCircularLaw_restrict_cell β N hN,
    lintegral_map (measurable_intervalVarianceTest a b) (Configuration.measurable_restrict hS)]
  have htest (γ : Configuration) : intervalVarianceTest a b (γ.restrict s hS) =
      intervalVarianceTest a b γ := by simp only [intervalVarianceTest, hCount]
  simp only [htest]
  change countDiscrepancySecondMoment P a b ≤ _
  have hShift := countDiscrepancySecondMoment_translate
    (periodicCircularProcess_stationary β hβ N hN) a (b-a)
  have hLen : b - a ≤ (N : ℝ) := by
    have hLe : b-a ≤ max (max (-a) b) (b-a) := le_max_right _ _
    have hNp : 0 ≤ (N : ℝ) := by positivity
    linarith
  rw [show a + (b-a) = b by ring] at hShift
  change countDiscrepancySecondMoment (periodicCircularProcess β hβ N hN) a b ≤ _
  have hArc := periodicGibbs_arcCount_secondMoment_eq_periodic hβ N hN
    le_rfl (sub_nonneg.mpr hab) hLen
  simp only [sub_zero] at hArc
  rw [hShift, ← hArc]
  simpa only [sub_zero] using hC N hN 0 (b-a) le_rfl (sub_nonneg.mpr hab) hLen

/-- Fatou transfers the centered second moment under a common almost-sure
vague coupling. Unit intensity supplies atom-free fixed endpoints. -/
theorem countDiscrepancySecondMoment_le_of_coupled_circular_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {β : ℝ}
    {P : PointProcess} {X : ℕ → Ω → Configuration} {Y : Ω → Configuration}
    (hβ : 0 < β) (hI : UnitIntensity P) {B : ℝ → ℝ≥0∞}
    (hVar : ∀ (N : ℕ), 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ, intervalVarianceTest a b γ ∂periodicGibbsConfigurationLaw β N) ≤ B (b-a))
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hXLaw : ∀ n, μ.map (X n) = circularConfigurationLaw β n)
    (hYLaw : μ.map Y = (P : Measure Configuration))
    (hConv : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {a b : ℝ} (hab : a ≤ b) : countDiscrepancySecondMoment P a b ≤ B (b-a) := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · have h₀ := ae_measure_singleton_eq_zero hI a
    have he : intervalVarianceTest a a =ᵐ[(P : Measure Configuration)] 0 := by
      filter_upwards [h₀] with γ h
      simp [intervalVarianceTest, Configuration.count, h]
    change (∫⁻ γ, intervalVarianceTest a a γ ∂(P : Measure Configuration)) ≤ _
    rw [lintegral_congr_ae he]
    simp
  have hEndpoints (x : ℝ) : ∀ᵐ ω ∂μ, (Y ω).measure {x} = 0 := by
    have hh := ae_measure_singleton_eq_zero hI x
    rw [← hYLaw] at hh
    exact ae_of_ae_map hY.aemeasurable hh
  let f := intervalVarianceTest a b
  have hm : Measurable f := measurable_intervalVarianceTest a b
  have he : (fun ω => f (Y ω)) =ᵐ[μ] fun ω => liminf (fun n => f (X n ω)) atTop := by
    filter_upwards [hConv, hEndpoints a, hEndpoints b] with ω hω h₁ h₂
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (((Configuration.tendsto_count_Icc_toReal hω h₁ h₂).sub_const _).pow 2)).liminf_eq.symm
  change (∫⁻ γ, f γ ∂(P : Measure Configuration)) ≤ _
  rw [← hYLaw, lintegral_map hm hY, lintegral_congr_ae he]
  refine (lintegral_liminf_le (fun n => hm.comp (hX n))).trans ?_
  have hB := eventually_circularConfigurationLaw_interval_variance_le hβ hVar hab.le
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards [hB] with n hn
  change (∫⁻ ω, f (X n ω) ∂μ) ≤ _
  rw [← lintegral_map hm (hX n), hXLaw]
  exact hn

/-- The finite circular logarithmic profile passes to all intervals of the
weak-limit witness when a common vague coupling is available. -/
theorem countDiscrepancySecondMoment_le_log_of_coupled_circular_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {β : ℝ}
    {P : PointProcess} {X : ℕ → Ω → Configuration} {Y : Ω → Configuration}
    (hβ : 0 < β) (hVar : LogarithmicCircularCumulativeBound β) (hI : UnitIntensity P)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hXLaw : ∀ n, μ.map (X n) = circularConfigurationLaw β n)
    (hYLaw : μ.map Y = (P : Measure Configuration))
    (hConv : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a ≤ b →
      countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * Real.log (2 + (b-a))) := by
  obtain ⟨C, hC, hV⟩ := hVar
  refine ⟨C, hC, fun a b hab => ?_⟩
  apply countDiscrepancySecondMoment_le_of_coupled_circular_limit μ hβ hI
    (B := fun t => ENNReal.ofReal (C * Real.log (2+t))) ?_ hX hY hXLaw hYLaw hConv hab
  intro N hN u v hu huv hv
  unfold intervalVarianceTest
  rw [periodicGibbs_arcCount_secondMoment_eq_cumulative hβ N hN hu huv hv]
  have hU : v - u ∈ Icc (0 : ℝ) (N : ℝ) := ⟨sub_nonneg.mpr huv, by linarith⟩
  apply (hV N hN (v-u) hU).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  apply (min_le_right _ _).trans
  apply Real.log_le_log (by have := periodicCellMargin_nonneg hU; positivity)
  exact add_le_add le_rfl (show periodicCellMargin (N : ℝ) (v-u) ≤ v-u from min_le_left _ _)

end

end SineBetaDLR

end
