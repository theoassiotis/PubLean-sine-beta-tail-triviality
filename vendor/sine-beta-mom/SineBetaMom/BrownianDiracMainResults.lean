module

public import SineBetaMom.JacobiGreenBrownianReference
public import SineBetaMom.SineReciprocalReferenceBrownian
public import SineBetaMom.ReciprocalReferenceMainResults

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The remaining probabilistic operator coupling, in terms of the exact
finite Jacobi rows and the explicit time-changed Brownian path. -/
structure JacobiBrownianArrayCoupling (β δ : ℝ) (μB μW : Measure OneSidedRealPath) where
  Sample : Type
  space : MeasurableSpace Sample
  standardBorel : @StandardBorelSpace Sample space
  law : @Measure Sample space
  probability : IsProbabilityMeasure law
  row : (n : ℕ) → Sample → SpectralGammaSource n
  rowLaw : ∀ n, @MeasurePreserving Sample (SpectralGammaSource n) space inferInstance
    (row n) law (jacobiGammaRawSourceLaw β δ n)
  driver : Sample → OneSidedRealPath × OneSidedRealPath
  driverLaw : @MeasurePreserving Sample (OneSidedRealPath × OneSidedRealPath) space inferInstance
    driver law (μB.prod μW)
  kernelLimit : ∀ᵐ ω ∂law, Tendsto (fun n => ∫ p,
    ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
      diracResolventKernel (hyperbolicBrownianDiracPath β δ (driver ω)) p‖^2
        ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0)

attribute [instance] JacobiBrownianArrayCoupling.space JacobiBrownianArrayCoupling.standardBorel

/-- The additional integral-trace convergence for the compact-open secular
limit at positive tilt. -/
def JacobiBrownianArrayCoupling.TraceConverges {β δ : ℝ} {μB μW : Measure OneSidedRealPath}
    (C : JacobiBrownianArrayCoupling β δ μB μW) : Prop :=
  ∀ᵐ ω ∂C.law, Tendsto (fun n => ∫ t,
    diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (C.row n ω)) (n+1)) t
      ∂diracTimeVolume) atTop
        (𝓝 (∫ t, diracTraceIntegrand (hyperbolicBrownianDiracPath β δ (C.driver ω)) t ∂diracTimeVolume))

/-- The remaining source phase identification. The phase law and Brownian
operator can be realized on separate spaces. -/
def BrownianPhaseCountReference (μB μW : Measure OneSidedRealPath) : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 ≤ δ → ∃ P : PhaseModel, IsPhaseModel P β δ ∧
    P.law.map (phaseRationalIntervalCounts P) = (μB.prod μW).map (hyperbolicBrownianRationalCounts β δ)

theorem liValkoOperatorAndPhaseReference_of_BrownianDiracCouplings
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (hCoupling : ∀ β δ : ℝ, 0 < β → 0 < δ →
      ∃ C : JacobiBrownianArrayCoupling β δ μB μW, C.TraceConverges)
    (hPhase : ∀ β δ : ℝ, 0 < β → 0 < δ → ∃ P : PhaseModel, IsPhaseModel P β δ ∧
      P.law.map (phaseRationalIntervalCounts P) =
        (μB.prod μW).map (hyperbolicBrownianRationalCounts β δ)) : LiValkoOperatorAndPhaseReference := by
  intro β δ hβ hδ
  obtain ⟨C,hTrace⟩ := hCoupling β δ hβ hδ
  obtain ⟨P,hP,hLaw⟩ := hPhase β δ hβ hδ
  let := C.probability
  obtain ⟨R,hR⟩ := exists_jacobiOperatorReference_of_hyperbolicBrownianCoupling_countLaw hβ hδ
    C.law C.row C.rowLaw hB hW C.driver C.driverLaw C.kernelLimit hTrace
  exact ⟨P,R,hP,hLaw.trans hR.symm⟩

/-- Both moment limits use the Brownian coupling and phase identification at positive tilt. -/
theorem momentTheorems_of_positiveTiltBrownianDiracCouplings
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (hCoupling : ∀ β δ : ℝ, 0 < β → 0 < δ →
      ∃ C : JacobiBrownianArrayCoupling β δ μB μW, C.TraceConverges)
    (hPhase : ∀ β δ : ℝ, 0 < β → 0 < δ → ∃ P : PhaseModel, IsPhaseModel P β δ ∧
      P.law.map (phaseRationalIntervalCounts P) =
        (μB.prod μW).map (hyperbolicBrownianRationalCounts β δ)) :
    theorem1_7_integer ∧ theorem1_7_real :=
  momentTheorems_of_JacobiOperatorReference
    (liValkoOperatorAndPhaseReference_of_BrownianDiracCouplings hB hW hCoupling hPhase)

theorem sineReciprocalOperatorAndPhaseReference_of_BrownianDiracCouplings
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (hCoupling : ∀ β : ℝ, 0 < β → Nonempty (JacobiBrownianArrayCoupling β 0 μB μW))
    (hPhase : BrownianPhaseCountReference μB μW) : SineReciprocalOperatorAndPhaseReference := by
  intro β hβ
  obtain ⟨C⟩ := hCoupling β hβ
  obtain ⟨P,hP,hLaw⟩ := hPhase β 0 hβ le_rfl
  let := C.probability
  obtain ⟨O,hO⟩ := exists_sineReciprocalOperatorReference_of_hyperbolicBrownianCoupling hβ
    C.law C.row C.rowLaw hB hW C.driver C.driverLaw C.kernelLimit
  change O.law.map O.rationalCounts = C.law.map (hyperbolicBrownianRationalCounts β 0 ∘ C.driver) at hO
  have hM := aemeasurable_hyperbolicBrownianRationalCounts hB hW hβ le_rfl
  rw [← C.driverLaw.map_eq] at hM
  have hEq := hM.map_map_of_aemeasurable C.driverLaw.measurable.aemeasurable
  rw [C.driverLaw.map_eq] at hEq
  exact ⟨P,O,hP,hLaw.trans (hO.trans hEq.symm).symm⟩

/-- The paper's two main theorems from the source Brownian coupling and
the phase-count identification. Trace convergence is needed at positive tilt. -/
theorem mainTheorems_of_BrownianDiracCouplings
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (hCoupling : ∀ β δ : ℝ, 0 < β → 0 ≤ δ →
      ∃ C : JacobiBrownianArrayCoupling β δ μB μW, (0 < δ → C.TraceConverges))
    (hPhase : BrownianPhaseCountReference μB μW) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  apply mainTheorems_of_JacobiAndReciprocalReferences
  · apply liValkoOperatorAndPhaseReference_of_BrownianDiracCouplings hB hW _
      (fun β δ hβ hδ => hPhase β δ hβ hδ.le)
    intro β δ hβ hδ
    obtain ⟨C,hC⟩ := hCoupling β δ hβ hδ.le
    exact ⟨C,hC hδ⟩
  · apply sineReciprocalOperatorAndPhaseReference_of_BrownianDiracCouplings hB hW _ hPhase
    intro β hβ
    obtain ⟨C,_⟩ := hCoupling β 0 hβ le_rfl
    exact ⟨C⟩

end SineBetaMom

end
