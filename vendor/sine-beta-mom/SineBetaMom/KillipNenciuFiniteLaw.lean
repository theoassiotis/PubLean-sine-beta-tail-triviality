module

public import SineBetaMom.KNChartDensity
public import SineBetaMom.FiniteOPUCChartCut
public import SineBetaMom.SpectralWeightGammaEvaluation

@[expose] public section

open MeasureTheory

namespace SineBetaMom

/-- The concrete ordered spectral chart gives independent total mass,
descending disk coefficients, and an independent uniform terminal angle. -/
theorem measurePreserving_spectralGammaChart {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving (fun p : SpectralGammaSource n =>
      knCoefficientCoordinateEquiv n (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))
      (spectralGammaOrderedSourceLaw β n) (spectralGammaTargetLaw β n) :=
  measurePreserving_spectralGammaChart_of_ae_cut hβ n (ae_knSortedSpectralChartSlit n)

/-- Killip–Nenciu's finite joint evaluation law in the monic Szegő convention.
The proof uses the direct moment-coordinate Jacobian, followed by the
normalized circular and disk densities. -/
theorem killipNenciuMonicFiniteEvaluations : KillipNenciuMonicFiniteEvaluations :=
  killipNenciuMonicFiniteEvaluations_of_spectralGammaChart
    (fun _ hβ n => measurePreserving_spectralGammaChart hβ n)

end SineBetaMom

end
