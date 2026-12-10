module

public import SineBetaMom.JacobiGreenReference
public import SineBetaMom.SpectralWeightGammaNormalize

@[expose] public section

open Filter MeasureTheory Module.End Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The positive-tilt operator reference from a coupling of exact finite
Jacobi spectral arrays and a measurable limiting Dirac path. The row law
supplies both the labelled Jacobi angle marginal and positive raw weights. -/
theorem exists_jacobiOperatorReference_of_jacobiGammaRawDiracArrays
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (row : (n : ℕ) → Ω → SpectralGammaSource n)
    (hRow : ∀ n, MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β δ n))
    (P : Ω → DiracPath)
    (hX : Measurable (fun p : Ω × ℝ => (P p.1).x p.2))
    (hY : Measurable (fun p : Ω × ℝ => (P p.1).y p.2))
    (hQ : Measurable (fun ω => (P ω).endpoint))
    (hx : ∀ ω, Measurable (P ω).x) (hy : ∀ ω, Measurable (P ω).y)
    (hI : ∀ ω, Integrable (fun p => ‖diracResolventKernel (P ω) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hKernel : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ p,
      ‖diracResolventKernel (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) p -
        diracResolventKernel (P ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0))
    (hTrace : ∀ᵐ ω ∂ν, Tendsto (fun n => ∫ t,
      diracTraceIntegrand (finiteJacobiDiracPath (spectralRawModifiedVerblunsky (row n ω)) (n+1)) t
        ∂diracTimeVolume) atTop (𝓝 (∫ t, diracTraceIntegrand (P ω) t ∂diracTimeVolume)))
    (hSimple : ∀ᵐ ω ∂ν, ∀ a : ℝ, a ≠ 0 → Module.finrank ℝ
      (eigenspace (diracResolventOperator (P ω) (hx ω) (hy ω) (hI ω)).toLinearMap a) ≤ 1) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) => (reciprocalSpectralPoints
        (diracResolventSpectrum (P ω) (hx ω) (hy ω) (hI ω)).intValue ∩
          Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  let θ (n : ℕ) (ω : Ω) := (row n ω).1
  let w (n : ℕ) (ω : Ω) := (row n ω).2
  have hAngles (n : ℕ) : MeasurePreserving (θ n) ν (jacobiLaw β δ (n+1)) :=
    (measurePreserving_jacobiGammaRaw_angles hβ n).comp (hRow n)
  have hWeights (n : ℕ) : ∀ᵐ ω ∂ν, ∀ j, 0 < w n ω j := by
    let : IsProbabilityMeasure (jacobiLaw β δ (n+1)) :=
      jacobiLaw_isProbabilityMeasure hβ.le hδ.le _
    let : IsProbabilityMeasure (spectralGammaRawWeightLaw (β/2) (n+1)) :=
      spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) _
    have hS : MeasurePreserving Prod.snd (jacobiGammaRawSourceLaw β δ n)
        (spectralGammaRawWeightLaw (β/2) (n+1)) := measurePreserving_snd
    have hPos := (hS.comp (hRow n)).quasiMeasurePreserving.ae
      (spectralGammaRawWeightLaw_ae_positive (half_pos hβ) (n+1))
    exact hPos.mono fun ω hω j => hω j (mem_univ j)
  exact exists_jacobiOperatorReference_of_labelledDiracArrays ν θ w hAngles hWeights P
    hX hY hQ hx hy hI hKernel hTrace hSimple

end SineBetaMom

end
