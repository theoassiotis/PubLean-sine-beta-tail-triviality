module

public import SineBetaMom.ReciprocalWindowMatching
public import SineBetaMom.SinePhaseTransport
import SineBetaMom.JacobiGreenReferenceSpectrum
import SineBetaMom.SpectralWeightTilt

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Exact labelled rows and their simple zero-padded reciprocal
spectra, on the same standard Borel probability space as the limit
operator. The square comparison needs no cofinality of either sign. -/
structure ReciprocalOperatorReference (angleLaw : (N : ℕ) → Measure (Angles N)) where
  Sample : Type
  space : MeasurableSpace Sample
  standardBorel : @StandardBorelSpace Sample space
  law : @Measure Sample space
  probability : IsProbabilityMeasure law
  angles : (N : ℕ) → Sample → Angles N
  finiteLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (angles N) law (angleLaw N)
  limitSlots : Sample → ℤ → ℝ
  finiteSlots : ℕ → Sample → ℤ → ℝ
  limitMeasurable : ∀ k : ℤ, @Measurable Sample ℝ space inferInstance
    (fun ω => limitSlots ω k)
  limitSquare : ∀ᵐ ω ∂law, Summable (fun k => (limitSlots ω k)^2)
  finiteSquare : ∀ᵐ ω ∂law, ∀ N, Summable (fun k => (finiteSlots N ω k)^2)
  limitSimple : ∀ᵐ ω ∂law, Set.InjOn (limitSlots ω) {k | limitSlots ω k ≠ 0}
  finiteSimple : ∀ᵐ ω ∂law, ∀ N, 0 < N →
    Set.InjOn (finiteSlots N ω) {k | finiteSlots N ω k ≠ 0}
  chart : ∀ᵐ ω ∂law, ∀ N : ℕ, 0 < N →
    Set.range (fun i => (N : ℝ) * angles N ω i) =
      reciprocalSpectralPoints (finiteSlots N ω) ∩ spatialInterval N
  squareComparison : ∀ᵐ ω ∂law,
    Tendsto (fun N : ℕ => ∑' k : ℤ, (finiteSlots N ω k - limitSlots ω k)^2) atTop (𝓝 0)

attribute [instance] ReciprocalOperatorReference.space ReciprocalOperatorReference.standardBorel

/-- Joint rational interval counts of the real limiting spectrum. -/
noncomputable def ReciprocalOperatorReference.rationalCounts {angleLaw : (N : ℕ) → Measure (Angles N)}
    (O : ReciprocalOperatorReference angleLaw) (ω : O.Sample) (ab : ℚ × ℚ) : ℝ≥0∞ :=
  (reciprocalSpectralPoints (O.limitSlots ω) ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal

/-- Exact labelled CβE rows and their simple zero-padded reciprocal
spectra, on the same standard Borel probability space as the limit
operator. The square comparison needs no cofinality of either sign. -/
structure SineReciprocalOperatorReference (β : ℝ) where
  Sample : Type
  space : MeasurableSpace Sample
  standardBorel : @StandardBorelSpace Sample space
  law : @Measure Sample space
  probability : IsProbabilityMeasure law
  angles : (N : ℕ) → Sample → Angles N
  finiteLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (angles N) law (circularLaw β N)
  limitSlots : Sample → ℤ → ℝ
  finiteSlots : ℕ → Sample → ℤ → ℝ
  limitMeasurable : ∀ k : ℤ, @Measurable Sample ℝ space inferInstance
    (fun ω => limitSlots ω k)
  limitSquare : ∀ᵐ ω ∂law, Summable (fun k => (limitSlots ω k)^2)
  finiteSquare : ∀ᵐ ω ∂law, ∀ N, Summable (fun k => (finiteSlots N ω k)^2)
  limitSimple : ∀ᵐ ω ∂law, Set.InjOn (limitSlots ω) {k | limitSlots ω k ≠ 0}
  finiteSimple : ∀ᵐ ω ∂law, ∀ N, 0 < N →
    Set.InjOn (finiteSlots N ω) {k | finiteSlots N ω k ≠ 0}
  chart : ∀ᵐ ω ∂law, ∀ N : ℕ, 0 < N →
    Set.range (fun i => (N : ℝ) * angles N ω i) =
      reciprocalSpectralPoints (finiteSlots N ω) ∩ spatialInterval N
  squareComparison : ∀ᵐ ω ∂law,
    Tendsto (fun N : ℕ => ∑' k : ℤ, (finiteSlots N ω k - limitSlots ω k)^2) atTop (𝓝 0)

attribute [instance] SineReciprocalOperatorReference.space SineReciprocalOperatorReference.standardBorel

/-- Joint rational interval counts of the real limiting spectrum. -/
noncomputable def SineReciprocalOperatorReference.rationalCounts {β : ℝ}
    (O : SineReciprocalOperatorReference β) (ω : O.Sample) (ab : ℚ × ℚ) : ℝ≥0∞ :=
  (reciprocalSpectralPoints (O.limitSlots ω) ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal

/-- Specialize an exact circular reference while preserving its finite
angle rows, reciprocal slots, and joint count observation. -/
noncomputable def ReciprocalOperatorReference.toSine {β : ℝ}
    (O : ReciprocalOperatorReference (circularLaw β)) : SineReciprocalOperatorReference β where
  Sample := O.Sample
  space := O.space
  standardBorel := O.standardBorel
  law := O.law
  probability := O.probability
  angles := O.angles
  finiteLaw := O.finiteLaw
  limitSlots := O.limitSlots
  finiteSlots := O.finiteSlots
  limitMeasurable := O.limitMeasurable
  limitSquare := O.limitSquare
  finiteSquare := O.finiteSquare
  limitSimple := O.limitSimple
  finiteSimple := O.finiteSimple
  chart := O.chart
  squareComparison := O.squareComparison

/-- Equal joint rational count laws transport the labelled reciprocal
operator coupling to any realization of the zero-tilt phase model. -/
theorem sineSpectralCoupling_of_reciprocalOperator {β : ℝ} {S : PhaseModel}
    (hS : IsPhaseModel S β 0) (O : SineReciprocalOperatorReference β)
    (hLaw : S.law.map (phaseRationalIntervalCounts S) = O.law.map O.rationalCounts) :
    Nonempty (SineSpectralCoupling β S) := by
  let _ := O.probability
  have hLocal : ∀ᵐ ω ∂O.law, ∀ R : ℝ,
      (reciprocalSpectralPoints (O.limitSlots ω) ∩ Icc (-R) R).Finite :=
    O.limitSquare.mono fun _ hω R => locallyFinite_reciprocalSpectralPoints hω R
  have hMeas : Measurable O.rationalCounts := Measurable.of_eval fun _ =>
    measurable_reciprocalSpectralPoints_encard O.limitMeasurable measurableSet_Ioo
  have hInj : ∀ᵐ ω ∂O.law, ∀ N : ℕ, 0 < N → Function.Injective (O.angles N ω) := by
    apply ae_all_iff.mpr
    intro N
    by_cases hN : 0 < N
    · filter_upwards [(O.finiteLaw N hN).quasiMeasurePreserving.ae
        ((circularLaw_ac β N).ae_le (ae_anglesVolume_distinct N))] with ω hω
      exact fun _ => hω
    · exact Eventually.of_forall fun _ h => (hN h).elim
  obtain ⟨ρ, hFst, hSnd, hPoints⟩ := exists_phasePointCoupling_of_rationalCountLaw hS O.law
    (fun ω => reciprocalSpectralPoints (O.limitSlots ω)) hLocal hMeas hLaw
  refine ⟨{
    Sample := S.Sample × O.Sample
    space := inferInstance
    law := ρ
    phaseSample := Prod.fst
    phaseLaw := hFst
    angles := fun N p => O.angles N p.2
    finiteLaw := fun N hN => (O.finiteLaw N hN).comp hSnd
    localMatch := ?_ }⟩
  intro R hR
  filter_upwards [hPoints, hSnd.quasiMeasurePreserving.ae O.finiteSquare,
    hSnd.quasiMeasurePreserving.ae O.limitSquare, hSnd.quasiMeasurePreserving.ae O.finiteSimple,
    hSnd.quasiMeasurePreserving.ae O.limitSimple, hSnd.quasiMeasurePreserving.ae hInj,
    hSnd.quasiMeasurePreserving.ae O.chart, hSnd.quasiMeasurePreserving.ae O.squareComparison]
    with p hp hFinSq hLimSq hFinSimple hLimSimple hAngles hChart hCompare
  intro hL hU
  rw [hp] at hL hU ⊢
  exact reciprocalSpectra_windowMatch hFinSq hLimSq hCompare hLimSimple hFinSimple
    hAngles hChart hR hL hU

/-- The padded reciprocal operator connector supplies the exact factorial
test local limit in the phase realization. -/
theorem sineBetaFactorialLocalLimit_of_reciprocalOperator {β : ℝ} {S : PhaseModel}
    (hS : IsPhaseModel S β 0) (O : SineReciprocalOperatorReference β)
    (hLaw : S.law.map (phaseRationalIntervalCounts S) = O.law.map O.rationalCounts) (m : ℕ) :
    Nonempty (SineBetaFactorialLocalLimit β m S) := by
  obtain ⟨C⟩ := sineSpectralCoupling_of_reciprocalOperator hS O hLaw
  exact sineBetaFactorialLocalLimit_of_phaseModel_spectralCoupling C hS m

end SineBetaMom

end
