module

public import SineBetaMom.BrownianDiracMainResults
public import SineBetaMom.DiracResolventRecouplingFinite
public import SineBetaMom.DiracResolventRecouplingObservable

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- A probability coupling of the exact finite Jacobi raw rows and the
paired Brownian driver supplies the almost-sure operator coupling as soon
as both the squared kernel distance and the trace converge in probability. -/
theorem exists_jacobiBrownianArrayCoupling_of_tendstoInMeasure
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (n : ℕ) → Ω → SpectralGammaSource n)
    (hRow : ∀ n, MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β δ n))
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (driver : Ω → OneSidedRealPath × OneSidedRealPath)
    (hDriver : MeasurePreserving driver ν (μB.prod μW))
    (hKernel : TendstoInMeasure ν (fun n ω => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (hyperbolicBrownianDiracPath β δ (driver ω)) p‖^2
          ∂diracTimeVolume.prod diracTimeVolume) atTop (fun _ => 0))
    (hTrace : TendstoInMeasure ν (fun n ω => ∫ t,
      diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) t
        ∂diracTimeVolume) atTop
      (fun ω => ∫ t, diracTraceIntegrand (hyperbolicBrownianDiracPath β δ (driver ω)) t ∂diracTimeVolume)) :
    ∃ C : JacobiBrownianArrayCoupling β δ μB μW, C.TraceConverges := by
  let P (n : ℕ) (ω : Ω) := finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)
  let Q (ω : Ω) := hyperbolicBrownianDiracPath β δ (driver ω)
  have hFinite (n : ℕ) := measurable_finiteJacobiDiracPath_of_coefficients
    (γ := fun ω => spectralRawModifiedVerblunsky (row n ω))
    (fun j => (measurable_spectralRawModifiedVerblunsky j).comp (hRow n).measurable) (n+1)
  have hPI (n : ℕ) (ω : Ω) :
      Integrable (fun p => ‖diracResolventKernel (P n ω) p‖^2) (diracTimeVolume.prod diracTimeVolume) :=
    integrable_finiteJacobiDiracPath_kernel_sq (spectralRawModifiedVerblunsky (row n ω)) (Nat.succ_pos n)
  obtain ⟨hQX,hQY,hQE⟩ := measurable_hyperbolicBrownianDiracPath β δ
  have hPath : Measurable (fun a : Ω × ℝ => (driver a.1,a.2)) :=
    (hDriver.measurable.comp measurable_fst).prodMk measurable_snd
  have hQI : ∀ᵐ ω ∂ν, Integrable (fun p => ‖diracResolventKernel (Q ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume) :=
    hDriver.quasiMeasurePreserving.ae
      ((ae_hyperbolicBrownianPath_simpleSpectrum hB hW hβ hδ).mono fun _ h => h.choose)
  obtain ⟨ξ,hProb,hCopies,hConv⟩ := exists_diracKernelTraceRecoupling_of_tendstoInMeasure ν P Q
    (fun n => (hFinite n).1) (fun n => (hFinite n).2.1) (fun n => (hFinite n).2.2)
    (hQX.comp hPath) (hQY.comp hPath) (hQE.comp hDriver.measurable) hPI hQI hKernel hTrace
  let C : JacobiBrownianArrayCoupling β δ μB μW := {
    Sample := ℝ × (Option ℕ → Ω)
    space := inferInstance
    standardBorel := inferInstance
    law := ξ
    probability := hProb
    row := fun n z => row n (z.2 (some n))
    rowLaw := fun n => (hRow n).comp (hCopies (some n))
    driver := fun z => driver (z.2 none)
    driverLaw := hDriver.comp (hCopies none)
    kernelLimit := hConv.mono fun _ h => h.1 }
  exact ⟨C,hConv.mono fun _ h => h.2⟩

end SineBetaMom

end
