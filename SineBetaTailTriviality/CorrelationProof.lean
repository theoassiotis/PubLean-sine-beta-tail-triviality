module

public import SineBetaTailTriviality.CountPolynomialDensity
public import SineBetaTailTriviality.CountExponentialMoment
public import SineBetaTailTriviality.CircularCountMoment
public import SineBetaTailTriviality.QualitativeCountCluster
public import SineBetaTailTriviality.CountClusterBridge
public import SineBetaTailTriviality.RawEndpointBridge
public import SineBetaTailTriviality.Results

@[expose] public section

open MeasureTheory

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The second proof of Theorem 1.1 from the two exact count inputs.
Proposition 3.2 and the dense count-polynomial span are checked independently. -/
theorem theorem_1_1_correlation_of_count_inputs
    (hMoment : ∀ β hβ, LocalCountExponentialMoment (sineBetaLaw β hβ))
    (hCluster : ∀ β hβ, CountClusterDecay (sineBetaLaw β hβ)) : theorem_1_1 :=
  theorem_1_1_correlation proposition_3_2_proof hMoment hCluster

/-- The native count moment leaves only the count-cluster limit in the
second proof of Theorem 1.1. -/
theorem theorem_1_1_correlation_of_count_cluster
    (hCluster : ∀ β hβ, CountClusterDecay (sineBetaLaw β hβ)) : theorem_1_1 :=
  theorem_1_1_correlation_of_count_inputs sineBeta_localCountExponentialMoment hCluster

/-- The exact remaining qualitative input may be given by finite joint
count probabilities of the native raw opposite-half-line clusters. -/
theorem theorem_1_1_correlation_of_raw_joint_count_atoms
    (hAtoms : ∀ β hβ, RawOppositeHalfLineJointCountAtomDecay
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2 * Real.pi) (by positivity)))) : theorem_1_1 := by
  apply theorem_1_1_correlation_of_count_cluster
  intro β hβ
  exact countClusterDecay_of_raw_joint_count_atoms
    ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
    (sineBeta_localCountExponentialMoment β hβ) (2 * Real.pi) (by positivity) (hAtoms β hβ)

/-- The second proof with the scale and count adapters for the external estimates. -/
theorem theorem_1_1_correlation_of_external_estimates
    (hTail : ∀ β hβ, RightIntervalHolcombValkoTail β (sineBetaLaw β hβ))
    (hFactorialDecay : ∀ β hβ, ∃ ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ,
      HasRawFactorialClusterIdentity
        (((sineBetaLaw β hβ) : Measure Configuration).map
          (Configuration.dilate (2 * Real.pi) (by positivity))) ρ ∧
      DumazMalvyTheorem12Bound β ρ) : theorem_1_1 := by
  apply theorem_1_1_correlation_of_count_inputs
  · exact fun β hβ => sineBeta_localCountExponentialMoment_of_holcombValko β hβ (hTail β hβ)
  · intro β hβ
    obtain ⟨ρ, hId, hDecay⟩ := hFactorialDecay β hβ
    exact sineBeta_countClusterDecay_of_dumazMalvy_theorem12 β hβ ρ hId hDecay

/-- A tilt-zero phase model used to choose the raw correlation densities. -/
noncomputable def sineBetaRawPhaseModel (β : ℝ) (hβ : 0 < β) : SineBetaMom.PhaseModel :=
  (SineBetaMom.phaseExistence_checked β 0 hβ le_rfl).choose

theorem isSineBetaRawPhaseModel (β : ℝ) (hβ : 0 < β) :
    SineBetaMom.IsPhaseModel (sineBetaRawPhaseModel β hβ) β 0 :=
  (SineBetaMom.phaseExistence_checked β 0 hβ le_rfl).choose_spec

/-- A fixed bounded phase-correlation family with the checked raw endpoint. -/
noncomputable def sineBetaRawFactorialDensity (β : ℝ) (hβ : 0 < β) :
    ∀ m : ℕ, (Fin m → ℝ) → ℝ :=
  (exists_bounded_correlation_family_for_phase β hβ
    (sineBetaRawPhaseModel β hβ) (isSineBetaRawPhaseModel β hβ)).choose

theorem sineBetaRawFactorialDensity_spec (β : ℝ) (hβ : 0 < β) :
    let ρ := sineBetaRawFactorialDensity β hβ
    (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
      (∀ m, ∃ C : ℝ, ∀ x, |ρ m x| ≤ C) ∧
      ∀ m, 0 < m → SineBetaMom.IsCorrelationDensity (sineBetaRawPhaseModel β hβ) (ρ m) :=
  (exists_bounded_correlation_family_for_phase β hβ
    (sineBetaRawPhaseModel β hβ) (isSineBetaRawPhaseModel β hβ)).choose_spec

theorem sineBeta_rawDisjointRectangleCorrelation (β : ℝ) (hβ : 0 < β) :
    RawDisjointRectangleCorrelation
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2 * Real.pi) (by positivity))) (sineBetaRawFactorialDensity β hβ) := by
  obtain ⟨_, _, hBound, hCorr⟩ := sineBetaRawFactorialDensity_spec β hβ
  exact rawDisjointRectangleCorrelation_of_phase_count_law _
    (sineBetaRawPhaseModel β hβ) (isSineBetaRawPhaseModel β hβ) _ hCorr hBound
    (sineBeta_hasRawPhaseCountLaw β hβ _ (isSineBetaRawPhaseModel β hβ))

theorem sineBeta_hasRawFactorialClusterIdentity (β : ℝ) (hβ : 0 < β) :
    HasRawFactorialClusterIdentity
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2 * Real.pi) (by positivity))) (sineBetaRawFactorialDensity β hβ) := by
  obtain ⟨hρ, hρ₀, hBound, _⟩ := sineBetaRawFactorialDensity_spec β hβ
  exact hasRawFactorialClusterIdentity_of_disjoint_rectangles _
    (rawScaledMeasure_stationary ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
      (2 * Real.pi) (by positivity)) _ hρ hρ₀ hBound (sineBeta_rawDisjointRectangleCorrelation β hβ)

/-- The second proof with only the two quantitative source estimates as premises.
The finite joint count law comparison fixes both estimates on the paper's law. -/
theorem theorem_1_1_correlation_of_raw_source_estimates
    (hTail : ∀ β hβ, RightIntervalHolcombValkoTail β
      (dilatedPointProcess (sineBetaLaw β hβ) (2 * Real.pi) (by positivity)))
    (hDecay : ∀ β hβ, DumazMalvyTheorem12Bound β (sineBetaRawFactorialDensity β hβ)) : theorem_1_1 := by
  apply theorem_1_1_correlation_of_external_estimates
  · intro β hβ
    exact rightIntervalHolcombValkoTail_of_dilation (2 * Real.pi) (by positivity) (hTail β hβ)
  · intro β hβ
    exact ⟨sineBetaRawFactorialDensity β hβ, sineBeta_hasRawFactorialClusterIdentity β hβ, hDecay β hβ⟩

end SineBetaTailTriviality

end
