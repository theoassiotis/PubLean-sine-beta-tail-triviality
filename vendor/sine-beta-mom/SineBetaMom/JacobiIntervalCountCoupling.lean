module

public import SineBetaMom.LiValkoPhaseChecked
public import SineBetaMom.ReciprocalIntervalCount
public import SineBetaMom.IndexedSpectrumCounts
import SineBetaMom.ZetaPositivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The finite number of points in the half-open interval in raw `Nθ`
coordinates. The finite angle laws are simple almost surely. -/
noncomputable def finiteScaledIntervalCount {N : ℕ} (a b : ℝ) (θ : Angles N) : ℝ≥0∞ :=
  (Set.range (fun i => (N : ℝ) * θ i) ∩ Ioc a b).encard.toENNReal

theorem measurable_finiteScaledIntervalCount (N : ℕ) (a b : ℝ) :
    Measurable (finiteScaledIntervalCount (N := N) a b) := by
  have hEval (i : Fin N) : Measurable (fun θ : Angles N => θ i) := measurable_pi_apply i
  have hScaled (i : Fin N) : Measurable (fun θ : Angles N => (N : ℝ) * θ i) :=
    (hEval i).const_mul (N : ℝ)
  exact measurable_range_encard_inter hScaled measurableSet_Ioc

/-- Common-space coupling for the exact labelled Jacobi laws and the phase
process. Each deterministic half-open interval count is eventually exact. -/
structure JacobiIntervalCountCoupling (β δ : ℝ) (P : PhaseModel) where
  Sample : Type
  space : MeasurableSpace Sample
  law : @Measure Sample space
  phaseSample : Sample → P.Sample
  phaseLaw : @MeasurePreserving Sample P.Sample space P.space phaseSample law P.law
  angles : (N : ℕ) → Sample → Angles N
  finiteLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (angles N) law (jacobiLaw β δ N)
  intervalExact : ∀ a b : ℝ, ∀ᵐ ω ∂law, ∀ᶠ N in atTop,
    finiteScaledIntervalCount a b (angles N ω) = pointCount P (Ioc a b) (phaseSample ω)

attribute [instance] JacobiIntervalCountCoupling.space

/-- Transport the reciprocal spectrum and its finite rows to the phase
model using the law of all rational open-interval counts. Atomlessness of
the endpoints gives the exact finite matching for half-open intervals. -/
theorem jacobiIntervalCountCoupling_of_reciprocalOperator {β δ : ℝ} {P : PhaseModel}
    (hP : IsPhaseModel P β δ) (O : ReciprocalOperatorReference (jacobiLaw β δ))
    (hLaw : P.law.map (phaseRationalIntervalCounts P) = O.law.map O.rationalCounts) :
    Nonempty (JacobiIntervalCountCoupling β δ P) := by
  let : IsProbabilityMeasure O.law := O.probability
  have hLocal : ∀ᵐ ω ∂O.law, ∀ R : ℝ,
      (reciprocalSpectralPoints (O.limitSlots ω) ∩ Icc (-R) R).Finite :=
    O.limitSquare.mono fun _ hω R => locallyFinite_reciprocalSpectralPoints hω R
  have hMeas : Measurable O.rationalCounts := Measurable.of_eval fun _ =>
    measurable_reciprocalSpectralPoints_encard O.limitMeasurable measurableSet_Ioo
  obtain ⟨ρ, hFst, hSnd, hPoints⟩ := exists_phasePointCoupling_of_rationalCountLaw hP O.law
    (fun ω => reciprocalSpectralPoints (O.limitSlots ω)) hLocal hMeas hLaw
  refine ⟨{
    Sample := P.Sample × O.Sample
    space := inferInstance
    law := ρ
    phaseSample := Prod.fst
    phaseLaw := hFst
    angles := fun N p => O.angles N p.2
    finiteLaw := fun N hN => (O.finiteLaw N hN).comp hSnd
    intervalExact := ?_ }⟩
  intro a b
  have := hSnd.quasiMeasurePreserving
  filter_upwards [hPoints, this.ae O.finiteSquare, this.ae O.limitSquare,
    this.ae O.squareComparison, this.ae O.limitSimple, this.ae O.finiteSimple,
    this.ae O.chart, hFst.quasiMeasurePreserving.ae (ae_notMem_phasePoints hP a),
    hFst.quasiMeasurePreserving.ae (ae_notMem_phasePoints hP b)]
    with p hp hFinite hLimit hSq hLSimple hFSimple hChart ha hb
  rw [hp] at ha hb
  simpa only [finiteScaledIntervalCount, pointCount, hp] using
    eventually_reciprocalSpectra_intervalCount_eq hFinite hLimit hSq hLSimple hFSimple hChart ha hb

/-- Every phase model in the real nonnegative-tilt range has the half-open
count coupling with exact labelled circular Jacobi marginals. -/
theorem exists_jacobiIntervalCountCoupling {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {P : PhaseModel} (hP : IsPhaseModel P β δ) : Nonempty (JacobiIntervalCountCoupling β δ P) := by
  obtain ⟨μ, _, hB⟩ := exists_oneSidedBrownianPathLaw
  obtain ⟨C, _⟩ := exists_jacobiBrownianArrayCoupling_checked hβ hδ hB hB
  obtain ⟨Q, hQ, hPhase⟩ := brownianPhaseCountReference_checked hB β δ hβ hδ
  let : IsProbabilityMeasure C.law := C.probability
  obtain ⟨O, hO⟩ := exists_jacobiReciprocalOperatorReference_of_hyperbolicBrownianCoupling
    hβ hδ C.law C.row C.rowLaw hB hB C.driver C.driverLaw C.kernelLimit
  change O.law.map O.rationalCounts = C.law.map (hyperbolicBrownianRationalCounts β δ ∘ C.driver) at hO
  have hM := aemeasurable_hyperbolicBrownianRationalCounts hB hB hβ hδ
  rw [← C.driverLaw.map_eq] at hM
  have hEq := hM.map_map_of_aemeasurable C.driverLaw.measurable.aemeasurable
  rw [C.driverLaw.map_eq] at hEq
  have hPQ := phaseRationalIntervalCounts_law_eq_of_unique prove_phaseCountLawUnique hβ hδ hP hQ
  exact jacobiIntervalCountCoupling_of_reciprocalOperator hP O
    (hPQ.trans (hPhase.trans (hO.trans hEq.symm).symm))

end SineBetaMom

end
