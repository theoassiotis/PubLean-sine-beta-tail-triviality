module

public import SineBetaMom.ReversedCanonicalMeasurabilityAE

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Random environment and real spectral parameter are jointly measurable
into the entire continuous-path space. -/
theorem measurable_reversedDiracWeightedGlobalSolution_spectral {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) (P : Ω → DiracPath)
    (hAm : Measurable (fun x : Ω × ℝ ↦ reversedDiracWeightedCoefficient (P x.1) a x.2))
    (hA : ∀ ω, IntervalIntegrable (reversedDiracWeightedCoefficient (P ω) a) volume 0 T) :
    Measurable (fun x : Ω × ℝ ↦ reversedDiracWeightedGlobalSolution ha hT (hA x.1) x.2) := by
  have hm : Measurable (fun x : (Ω × ℝ) × ℝ ↦
      reversedDiracWeightedCoefficient (P x.1.1) a x.2) :=
    hAm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact measurable_reversedDiracWeightedGlobalSolution_family ha hT (fun x : Ω × ℝ ↦ P x.1)
    hm (fun x ↦ hA x.1) measurable_snd

/-- Full joint measurability in environment, spectrum, and time for the
unweighted canonical frame, including its terminal evaluation. -/
theorem measurable_reversedDiracGlobalSolution_spectral {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) (P : Ω → DiracPath)
    (hAm : Measurable (fun x : Ω × ℝ ↦ reversedDiracWeightedCoefficient (P x.1) a x.2))
    (hA : ∀ ω, IntervalIntegrable (reversedDiracWeightedCoefficient (P ω) a) volume 0 T) :
    Measurable (fun x : (Ω × ℝ) × ℝ ↦ reversedDiracUnscale a hT
      (reversedDiracWeightedGlobalSolution ha hT (hA x.1.1) x.1.2) x.2) :=
  measurable_reversedDiracUnscale_family hT
    (measurable_reversedDiracWeightedGlobalSolution_spectral ha hT P hAm hA)

end SineBetaMom

end
