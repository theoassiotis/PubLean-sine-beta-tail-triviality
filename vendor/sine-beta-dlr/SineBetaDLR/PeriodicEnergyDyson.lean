module

public import SineBetaDLR.CircularDysonBridge
public import SineBetaDLR.PeriodicEnergyExpectation

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

/-- Exact Dyson normalization of the finite periodic Gibbs partition. -/
theorem periodicCoordinatePartition_toReal_eq_gamma {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) :
    (periodicCoordinatePartition β N).toReal = circularGammaPartition β N := by
  rw [periodicCoordinatePartition_eq_circular β N hN,
    circularPartition_eq_torusPartition, circularTorusPartition_eq_inv_cbetaNormalization hβ,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (CBetaE.cbetaNormalization_pos N hβ).le,
    CBetaE.cbetaNormalization, circularGammaPartition, inv_div]

/-- The mean algebraic periodic renormalized energy is bounded by a constant
times the cell length, for the exact circular beta-ensemble law. -/
theorem integral_periodicEnergyValue_le {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    (∫ u, periodicEnergyValue N u ∂periodicCoordinateGibbs β N) ≤
      circularPeriodicEnergyExpectationConstant β * (N : ℝ) :=
  integral_periodicEnergyValue_le_of_gammaPartition hβ
    (fun _ hb _ hn => periodicCoordinatePartition_toReal_eq_gamma hb hn) N hN

end

end SineBetaDLR

end
