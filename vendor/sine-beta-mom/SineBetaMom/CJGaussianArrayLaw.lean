module

public import SineBetaMom.CJGaussianRawRow
public import SineBetaMom.CountableObservationCoupling
public import SineBetaMom.FiniteJacobiModifiedLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory

namespace SineBetaMom

abbrev CJGaussianArraySample :=
  ((OneSidedRealPath × OneSidedRealPath) × ((n : ℕ) → CJGaussianRowAux n)) ×
    ((n : ℕ) → SpectralGammaSource n)

/-- All exact Jacobi rows and the common Brownian drivers, with the
normalized one-step couplings realized at the Brownian grid increments. -/
structure CJGaussianArrayLaw (β δ : ℝ) (μB μW : Measure OneSidedRealPath) where
  law : Measure CJGaussianArraySample
  probability : IsProbabilityMeasure law
  driverLaw : MeasurePreserving (fun p => p.1.1) law (μB.prod μW)
  auxiliaryLaw : ∀ n, MeasurePreserving (fun p => p.1.2 n) law (cjGaussianRowAuxLaw β δ n)
  rawLaw : ∀ n, MeasurePreserving (fun p => p.2 n) law (jacobiGammaRawSourceLaw β δ n)
  gaussianAgreement : ∀ᵐ p ∂law, ∀ n, ∀ j : Fin n,
    brownianGridStandardIncrement (cjGaussianGrid β n) p.1.1.1 j = ((p.1.2 n).1.1 j).2 ∧
    brownianGridStandardIncrement (cjGaussianGrid β n) p.1.1.2 j = ((p.1.2 n).1.2 j).2
  rawAgreement : ∀ᵐ p ∂law, ∀ n, ∀ j : Fin (n + 1),
    cjGaussianAuxRawRow β (p.1.2 n) j =
      cjHyperbolicCoordinates (spectralRawModifiedVerblunsky (p.2 n) j.val)

theorem exists_cjGaussianArrayLaw {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) :
    Nonempty (CJGaussianArrayLaw β δ μB μW) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  choose ρ hρProb hρDriver hρAux hρGrid using fun n => exists_cjGaussianRowCoupling hβ hδ n hB hW
  let (n : ℕ) : IsProbabilityMeasure (ρ n) := hρProb n
  obtain ⟨μ, hμProb, hμDriver, hμRow⟩ := exists_jointObservationCoupling (μB.prod μW) ρ
    (fun n => (hρDriver n).map_eq)
  let : IsProbabilityMeasure μ := hμProb
  have hμAux n : MeasurePreserving (fun p => p.2 n) μ (cjGaussianRowAuxLaw β δ n) :=
    (hρAux n).comp (hμRow n)
  have hμGrid : ∀ᵐ p ∂μ, ∀ n, ∀ j : Fin n,
      brownianGridStandardIncrement (cjGaussianGrid β n) p.1.1 j = ((p.2 n).1.1 j).2 ∧
      brownianGridStandardIncrement (cjGaussianGrid β n) p.1.2 j = ((p.2 n).1.2 j).2 :=
    ae_all_iff.mpr (fun n => (hμRow n).quasiMeasurePreserving.ae (hρGrid n))
  let ν := jacobiGammaRawSourceLaw β δ
  let (n : ℕ) : IsProbabilityMeasure (ν n) := jacobiGammaRawSourceLaw_isProbabilityMeasure hβ hδ n
  let Z (n : ℕ) (p : (OneSidedRealPath × OneSidedRealPath) × ((n : ℕ) → CJGaussianRowAux n)) :=
    cjGaussianAuxRawRow β (p.2 n)
  let X (n : ℕ) (r : SpectralGammaSource n) (j : Fin (n+1)) :=
    cjHyperbolicCoordinates (spectralRawModifiedVerblunsky r j.val)
  have hZ n : MeasurePreserving (Z n) μ (Measure.pi fun j : Fin (n+1) => finiteCJHyperbolicLaw β δ j) :=
    (measurePreserving_cjGaussianAuxRawRow hβ hδ n).comp (hμAux n)
  have hX n : MeasurePreserving (X n) (ν n) (Measure.pi fun j : Fin (n+1) => finiteCJHyperbolicLaw β δ j) :=
    measurePreserving_spectralRawCJHyperbolicCoordinates hβ hδ n
  obtain ⟨ω, hωProb, hωBase, hωRaw, hωObs⟩ := exists_countableObservationCoupling μ ν
    (fun n => (hZ n).measurable) (fun n => (hX n).measurable)
    (fun n => (hZ n).map_eq.trans (hX n).map_eq.symm)
  refine ⟨⟨ω, hωProb, hμDriver.comp hωBase, fun n => (hμAux n).comp hωBase,
    hωRaw, hωBase.quasiMeasurePreserving.ae hμGrid, ?_⟩⟩
  exact hωObs.mono fun p hp n j => congrFun (hp n) j

end SineBetaMom

end
