module

public import SineBetaMom.DiracSpectralMeasurableCounts
public import SineBetaMom.DiracSpectralMeasurableValues
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace SineBetaMom

/-- The scalar L² class of the conjugated Dirac kernel in the common
unweighted Hilbert coordinates. -/
noncomputable def diracResolventKernelClass (P : DiracPath)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    Lp ℝ 2 (diracHilbertVolume.prod diracHilbertVolume) :=
  diracKernelAsL2 (diracResolventKernel P) (measurable_diracResolventKernel P hx hy) hI

/-- A jointly measurable path and measurable endpoint have a measurable
integral trace over physical time. -/
theorem measurable_diracIntegralTrace {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hX : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hY : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hQ : Measurable (fun ω => (P ω).endpoint)) :
    Measurable (fun ω => ∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume) := by
  have h : Measurable (fun w : Ω × ℝ => diracTraceIntegrand (P w.1) w.2) :=
    (hX.sub (hQ.comp measurable_fst)).div (measurable_const.mul hY)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := diracTimeVolume)).measurable

section RandomDirac

variable {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hx : ∀ ω, Measurable (P ω).x) (hy : ∀ ω, Measurable (P ω).y)
    (hI : ∀ ω, Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hK : @Measurable Ω _ _ (borel (Lp ℝ 2 (diracHilbertVolume.prod diracHilbertVolume)))
      (fun ω => diracResolventKernelClass (P ω) (hx ω) (hy ω) (hI ω)))

include hK

/-- Borel measurability into the common L² kernel space gives measurable
reciprocal slots in the source's integer indexing convention. -/
theorem measurable_diracResolventSpectrum_intValue (k : ℤ) :
    Measurable (fun ω => (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue k) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology DiracHilbertSpace := MeasureTheory.Lp.SecondCountableTopology
  exact measurable_realL2KernelSpectrum_value hK
    (fun ω => diracResolventOperator_isSymmetric (P ω) (hx ω) (hy ω) (hI ω))
    (Equiv.intEquivNatSumNat k)

theorem measurable_uncurry_diracResolventSecular
    (hTrace : Measurable (fun ω => ∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume)) :
    Measurable (Function.uncurry fun ω => diracResolventSecular (P ω) (hx ω) (hy ω) (hI ω)) :=
  measurable_uncurry_normalizedReciprocalSecular
    (measurable_diracResolventSpectrum_intValue hx hy hI hK) hTrace

theorem measurable_diracResolventSecular_realZeroCount {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ω =>
      ({x : ℝ | diracResolventSecular (P ω) (hx ω) (hy ω) (hI ω) (x : ℂ) = 0} ∩
        A).encard.toENNReal) :=
  measurable_normalizedReciprocalSecular_realZeroCount
    (measurable_diracResolventSpectrum_intValue hx hy hI hK)
    (fun ω => (hasSum_diracResolventSpectrum_intValue_sq (P ω) (hx ω) (hy ω) (hI ω)).summable) hA

/-- The measurable secular function as a random variable in compact-open
function space. -/
theorem measurable_diracResolventSecularContinuous
    (hTrace : Measurable (fun ω => ∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume)) :
    Measurable (fun ω => normalizedReciprocalSecularContinuous
      (hasSum_diracResolventSpectrum_intValue_sq (P ω) (hx ω) (hy ω) (hI ω)).summable
      (∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume)) :=
  measurable_normalizedReciprocalSecularContinuous
    (measurable_diracResolventSpectrum_intValue hx hy hI hK) hTrace _

end RandomDirac

/-- A samplewise identification with measurable reciprocal spectral points
gives the `PhaseModel` point-count measurability field directly. -/
theorem measurable_pointCount_of_reciprocalSpectralPoints (Q : PhaseModel)
    {ι : Type*} [Countable ι] {r : Q.Sample → ι → ℝ}
    (hr : ∀ i, Measurable (fun ω => r ω i))
    (hEq : ∀ ω, phasePoints Q ω = reciprocalSpectralPoints (r ω))
    {A : Set ℝ} (hA : MeasurableSet A) : Measurable (pointCount Q A) := by
  have hFn : pointCount Q A = fun ω => (reciprocalSpectralPoints (r ω) ∩ A).encard.toENNReal := by
    funext ω
    change (phasePoints Q ω ∩ A).encard.toENNReal = _
    rw [hEq ω]
  rw [hFn]
  exact measurable_reciprocalSpectralPoints_encard hr hA

end SineBetaMom

end
