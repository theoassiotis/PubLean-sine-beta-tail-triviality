module

public import SineBetaMom.ReferenceAngleChart
public import SineBetaMom.SinePhaseTransport
public import SineBetaMom.IndexedSpectrumCounts

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The source Sineβ operator coupling before identifying the spectrum with
the phase realization. The finite laws use unlabelled radian angles. -/
structure SineOperatorReference (β : ℝ) where
  Sample : Type
  space : MeasurableSpace Sample
  standardBorel : @StandardBorelSpace Sample space
  law : @Measure Sample space
  probability : IsProbabilityMeasure law
  angles : (N : ℕ) → Sample → Angles N
  finiteCountLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Measure ℝ) space inferInstance
    (fun ω => angleCountingMeasure (angles N ω)) law
    (((referenceAnglesVolume N).withDensity (fun η => ENNReal.ofReal (circularWeight β η /
      ∫ ξ, circularWeight β ξ ∂referenceAnglesVolume N))).map angleCountingMeasure)
  limitIndex : Sample → ℤ → ℝ
  finiteIndex : ℕ → Sample → ℤ → ℝ
  limitIndexMeasurable : ∀ k : ℤ, @Measurable Sample ℝ space inferInstance
    (fun ω => limitIndex ω k)
  orderedLimit : ∀ᵐ ω ∂law, StrictMono (limitIndex ω) ∧
    (∀ x : ℝ, ∃ k : ℤ, limitIndex ω k < x) ∧ (∀ x : ℝ, ∃ k : ℤ, x < limitIndex ω k)
  orderedFinite : ∀ᵐ ω ∂law, ∀ N : ℕ, 0 < N → StrictMono (finiteIndex N ω) ∧
    Function.Injective (fun i => unitPoint (angles N ω i)) ∧ Set.range (finiteIndex N ω) =
      {x | ∃ (i : Fin N) (k : ℤ), x = (N : ℝ) * (angles N ω i + (k : ℝ)*radianPeriod)}
  indexConvergence : ∀ᵐ ω ∂law, ∀ k : ℤ,
    Tendsto (fun N => finiteIndex N ω k) atTop (𝓝 (limitIndex ω k))

attribute [instance] SineOperatorReference.space SineOperatorReference.standardBorel

noncomputable def SineOperatorReference.rationalCounts {β : ℝ}
    (R : SineOperatorReference β) (ω : R.Sample) (ab : ℚ × ℚ) : ℝ≥0∞ :=
  (Set.range (R.limitIndex ω) ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal

/-- The operator's indexed limit and the phase model can be supplied on
different spaces. Equal count laws identify the limiting spectrum in the
coupling. The finite angles are then transported and uniformly relabelled. -/
theorem sineSpectralCoupling_of_operator {β : ℝ} (hβ : 0 ≤ β) {S : PhaseModel}
    (hS : IsPhaseModel S β 0) (R : SineOperatorReference β)
    (hLaw : S.law.map (phaseRationalIntervalCounts S) = R.law.map R.rationalCounts) :
    Nonempty (SineSpectralCoupling β S) := by
  let := R.probability
  let := hS.1
  have hLocal : ∀ᵐ ω ∂R.law, ∀ r : ℝ, (Set.range (R.limitIndex ω) ∩ Icc (-r) r).Finite :=
    R.orderedLimit.mono fun _ h r => locallyFinite_range_of_ordered h.1 h.2.1 h.2.2 r
  have hMeas : Measurable R.rationalCounts :=
    Measurable.of_eval fun _ => measurable_range_encard_inter R.limitIndexMeasurable measurableSet_Ioo
  obtain ⟨ρ, hFst, hSnd, hPoints⟩ := exists_phasePointCoupling_of_rationalCountLaw
    hS R.law (fun ω => Set.range (R.limitIndex ω)) hLocal hMeas hLaw
  refine sineSpectralCoupling_of_referenceUnlabelledAngles hβ hFst
    (θ := fun N p => R.angles N p.2) (limitIndex := fun p => R.limitIndex p.2)
    (finiteIndex := fun N p => R.finiteIndex N p.2)
    (fun N hN => (R.finiteCountLaw N hN).comp hSnd) ?_
    (hSnd.quasiMeasurePreserving.ae R.orderedFinite)
    (hSnd.quasiMeasurePreserving.ae R.indexConvergence)
  filter_upwards [hPoints, hSnd.quasiMeasurePreserving.ae R.orderedLimit] with p hp hOrd
  exact ⟨hOrd.1, hOrd.2.1, hOrd.2.2, hp.symm⟩

/-- The zero-tilt finite/limit operator coupling and the phase model need
only agree in law on rational interval counts. -/
def ValkoViragOperatorAndPhaseReference : Prop :=
  ∀ β : ℝ, 0 < β → ∃ (S : PhaseModel) (R : SineOperatorReference β),
    IsPhaseModel S β 0 ∧
    S.law.map (phaseRationalIntervalCounts S) = R.law.map R.rationalCounts

end SineBetaMom

end
