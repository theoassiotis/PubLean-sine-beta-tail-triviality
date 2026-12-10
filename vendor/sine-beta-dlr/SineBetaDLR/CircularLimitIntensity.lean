module

public import SineBetaDLR.ReducedPalmConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology CompactlySupported BoundedContinuousFunction NNReal

namespace SineBetaDLR
noncomputable section

local instance instVagueTopologyCircularLimitIntensity : TopologicalSpace Configuration :=
  Configuration.vagueTopology

private theorem compactRootObservable_const (χ : ℝ →C_c ℝ) :
    Configuration.campbellRootObservable χ (1 : Configuration →ᵇ ℝ) =
      fun γ => ∫ x, χ x ∂γ.measure := by
  funext γ
  simp [Configuration.campbellRootObservable]

/-- Uniform local count-square moments permit passage of the intensity
identity on all continuous compactly supported probes to the circular limit. -/
theorem IsSineBeta.integrable_and_integral_compact_counting_probe {β : ℝ}
    (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P)
    (hVar : LinearCircularArcCountBound β) (χ : ℝ →C_c ℝ) :
    Integrable (fun γ : Configuration => ∫ x, χ x ∂γ.measure) (P : Measure Configuration) ∧
      (∫ γ, ∫ x, χ x ∂γ.measure ∂(P : Measure Configuration)) = ∫ x : ℝ, χ x := by
  let Q := fun n : ℕ => periodicCircularProcess β hβ (n+1) (Nat.succ_pos n)
  have h := integrable_and_tendsto_campbellRootObservable_of_count_sq
    (hP.tendsto_periodicCircularProcess hβ)
    (fun m => hVar.eventually_periodic_square_count_bound hβ (by positivity : 0 ≤ (m : ℝ))) χ 1
  rw [compactRootObservable_const] at h
  refine ⟨h.1, ?_⟩
  have hEq (n : ℕ) :
      (∫ γ, ∫ x, χ x ∂γ.measure ∂(Q n : Measure Configuration)) = ∫ x : ℝ, χ x := by
    have hC := integral_campbellRootObservable (periodicCircularProcess_stationary β hβ (n+1) (Nat.succ_pos n))
      (periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n)) χ 1
    have := reducedPalmMeasure_isProbability (Q n)
      (periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n))
    rw [compactRootObservable_const] at hC
    change (∫ γ, ∫ x, χ x ∂γ.measure ∂(Q n : Measure Configuration)) =
      (∫ x : ℝ, χ x) * (∫ _ : Configuration, (1 : ℝ) ∂reducedPalmMeasure (Q n)) at hC
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using hC
  exact tendsto_nhds_unique h.2 (tendsto_const_nhds.congr (fun n => (hEq n).symm))

private theorem lintegral_intensityMeasure_compact_probe (P : PointProcess)
    (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x)
    (hi : Integrable (fun γ : Configuration => ∫ x, χ x ∂γ.measure) (P : Measure Configuration)) :
    (∫⁻ x, ENNReal.ofReal (χ x) ∂intensityMeasure P) =
      ENNReal.ofReal (∫ γ, ∫ x, χ x ∂γ.measure ∂(P : Measure Configuration)) := by
  have hMeas : Measurable (fun x : ℝ => ENNReal.ofReal (χ x)) :=
    χ.continuous.measurable.ennreal_ofReal
  rw [intensityMeasure, Measure.lintegral_bind (m := (P : Measure Configuration))
    Configuration.measurable_measure.aemeasurable hMeas.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun γ => integral_nonneg hχ)]
  apply lintegral_congr
  intro γ
  symm
  exact ofReal_integral_eq_lintegral_ofReal (χ.integrable) (ae_of_all _ hχ)

/-- The circular weak-limit witness has unit intensity from the finite
circular variance estimate and the compact-test intensity identity. -/
theorem IsSineBeta.unitIntensity_of_linearCircularArcCountBound {β : ℝ}
    (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P)
    (hVar : LinearCircularArcCountBound β) : UnitIntensity P := by
  let ν := intensityMeasure P
  have htest (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) :
      (∫⁻ x, ENNReal.ofReal (χ x) ∂ν) = ENNReal.ofReal (∫ x : ℝ, χ x) := by
    obtain ⟨hi, he⟩ := hP.integrable_and_integral_compact_counting_probe hβ hVar χ
    rw [lintegral_intensityMeasure_compact_probe P χ hχ hi, he]
  have hFin : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    obtain ⟨f, hf1, hfc, _, hfr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    let χ : ℝ →C_c ℝ := ⟨f, hfc⟩
    have hν : ν K ≤ ∫⁻ x, ENNReal.ofReal (χ x) ∂ν := by
      rw [← lintegral_indicator_one hK.measurableSet]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        change 1 ≤ ENNReal.ofReal (f x)
        simp [hf1 hx]
      · rw [indicator_of_notMem hx]
        exact bot_le
    exact hν.trans_lt ((htest χ (fun x => (hfr x).1)).trans_lt ENNReal.ofReal_lt_top)
  have := intensityMeasure_isAddLeftInvariant (hP.isStationary hβ)
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ν = c • (volume : Measure ℝ) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul ν volume⟩
  obtain ⟨χ, hχ, hχ1⟩ := exists_normalized_rootWeight
  have hV : (∫⁻ x, ENNReal.ofReal (χ x) ∂(volume : Measure ℝ)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal χ.integrable (ae_of_all _ hχ),
      hχ1, ENNReal.ofReal_one]
  have he := htest χ hχ
  rw [hc, lintegral_smul_measure, hV, hχ1, ENNReal.ofReal_one] at he
  rw [ENNReal.smul_def, smul_eq_mul, mul_one] at he
  have hc1 : c = 1 := by exact_mod_cast he
  intro S hS _
  rw [← intensityMeasure_apply P hS]
  simpa only [hc1, one_smul] using congrArg (fun μ : Measure ℝ => μ S) hc

theorem IsSineBeta.tendsto_periodicCircular_reducedPalm_of_arcVariance {β : ℝ}
    (hβ : 0 < β) {P : PointProcess} (hP : IsSineBeta β P)
    (hVar : LinearCircularArcCountBound β) :
    Tendsto (fun n => reducedPalm (periodicCircularProcess β hβ (n+1) (Nat.succ_pos n))
      (periodicCircularProcess_unitIntensity β hβ (n+1) (Nat.succ_pos n)))
      atTop (𝓝 (reducedPalm P (hP.unitIntensity_of_linearCircularArcCountBound hβ hVar))) :=
  hP.tendsto_periodicCircular_reducedPalm hβ _ hVar

/-- Once the circular-limit witness has finite energy and the canonical
DLR property, stationarity supplies the remaining existence hypothesis. -/
theorem IsSineBeta.isSolution_of_finiteEnergy_canonicalDLR {q β : ℝ}
    {P : PointProcess} (h : IsSineBeta β P) (hne : 0 < β)
    (hE : processEnergy q P < ⊤) (hD : CanonicalDLR β P) :
    IsSolution q β P :=
  ⟨h.isStationary hne, hE, hD⟩

end
end SineBetaDLR
end
