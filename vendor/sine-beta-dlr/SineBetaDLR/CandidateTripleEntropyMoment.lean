module

public import SineBetaDLR.CandidatePeriodicErrorMoment
public import SineBetaDLR.DilationTripleEntropyMoment

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

theorem neutralFibrePeriodicError_count_restrict {L : ℝ} (hL : 0 < L) (γ : Configuration) :
    neutralFibrePeriodicError L hL (γ.count (box L)) (γ.restrict (box L) (measurableSet_box L)) =
      candidatePeriodicError L hL γ := by
  unfold neutralFibrePeriodicError candidatePeriodicError candidateNeutralConfiguration
  by_cases hn : 0 < γ.count (box L)
  · rw [dite_eq_left hn, dite_eq_left hn]
  · rw [dite_eq_right hn, dite_eq_right hn]
    have hzero : γ.count (box L) = 0 := Nat.eq_zero_of_not_pos hn
    rw [hzero, Nat.cast_zero, periodicConfigurationError_empty_zero]

/-- The triple-law candidate error is the first absolute moment of the actual
random-count neutral dilation of the candidate process. -/
theorem CanonicalDLR.circularReplacementTriple_candidate_moment
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) = candidatePeriodicErrorFirstMoment P L hL := by
  let f := fun N η => ENNReal.ofReal |neutralFibrePeriodicError L hL N η|
  have hf (N : ℕ) : Measurable (f N) := by
    simpa only [f, Real.norm_eq_abs] using (measurable_neutralFibrePeriodicError hL N).norm.ennreal_ofReal
  have h := hP.circularReplacementTriple_left_lintegral hL hr hn f hf hCount
  apply h.trans
  apply lintegral_congr
  intro γ
  simp only [f, neutralFibrePeriodicError_count_restrict hL γ]

theorem CanonicalDLR.circularReplacementTriple_candidate_moment_lt_top
    {β L : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) :
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) < ⊤ := by
  rw [hP.circularReplacementTriple_candidate_moment hL hr hn hCount]
  obtain ⟨_, _, hBound⟩ := candidatePeriodicError_moment_linear hS hI hP.ae_simple hLinear
  have hi := (hBound L hL).1
  change (∫⁻ γ, ENNReal.ofReal |candidatePeriodicError L hL γ| ∂(P : Measure Configuration)) < ⊤
  have hh := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  simpa only [Real.norm_eq_abs] using hh

end
end SineBetaDLR
end
