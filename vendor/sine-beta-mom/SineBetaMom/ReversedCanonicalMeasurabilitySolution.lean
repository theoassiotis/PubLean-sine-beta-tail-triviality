module

public import SineBetaMom.ReversedCanonicalMeasurabilityLimit

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The chosen global weighted canonical solution is measurable as an
entire continuous path, for arbitrary measurable real spectral parameters. -/
theorem measurable_reversedDiracWeightedGlobalSolution_family {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) (P : Ω → DiracPath)
    (hAm : Measurable (fun x : Ω × ℝ ↦ reversedDiracWeightedCoefficient (P x.1) a x.2))
    (hA : ∀ ω, IntervalIntegrable (reversedDiracWeightedCoefficient (P ω) a) volume 0 T)
    {z : Ω → ℝ} (hzm : Measurable z) :
    Measurable (fun ω ↦ reversedDiracWeightedGlobalSolution ha hT (hA ω) (z ω)) := by
  apply measurable_reversedCanonical_solution_of_fixedPoint ha hT hAm hA measurable_const hzm
  intro ω
  exact reversedDiracWeightedGlobalSolution_eq ha hT (hA ω) (z ω)

theorem measurable_reversedCanonicalExtend_family {T : ℝ} (hT : 0 ≤ T)
    {g : Ω → ReversedCanonicalPath T} (hgm : Measurable g) :
    Measurable (fun x : Ω × ℝ ↦ reversedCanonicalExtend hT (g x.1) x.2) := by
  have he : Measurable (fun p : ReversedCanonicalPath T × Icc (0:ℝ) T ↦ p.1 p.2) :=
    (show Continuous (fun p : ReversedCanonicalPath T × Icc (0:ℝ) T ↦ p.1 p.2) from
      continuous_eval).measurable
  exact he.comp ((hgm.comp measurable_fst).prodMk
    ((show Continuous (projIcc 0 T hT) from continuous_projIcc).measurable.comp measurable_snd))

/-- The original, unweighted two-coordinate frame is jointly measurable
in the random environment and real time, including the entrance endpoint. -/
theorem measurable_reversedDiracUnscale_family {a T : ℝ} (hT : 0 ≤ T)
    {g : Ω → ReversedCanonicalPath T} (hgm : Measurable g) :
    Measurable (fun x : Ω × ℝ ↦ reversedDiracUnscale a hT (g x.1) x.2) := by
  have hm := measurable_reversedCanonicalExtend_family hT hgm
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact hm.fst
  · exact (measurable_snd.pow_const a).mul hm.snd

theorem measurable_reversedDiracGlobalSolution_family {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) (P : Ω → DiracPath)
    (hAm : Measurable (fun x : Ω × ℝ ↦ reversedDiracWeightedCoefficient (P x.1) a x.2))
    (hA : ∀ ω, IntervalIntegrable (reversedDiracWeightedCoefficient (P ω) a) volume 0 T)
    {z : Ω → ℝ} (hzm : Measurable z) :
    Measurable (fun x : Ω × ℝ ↦ reversedDiracUnscale a hT
      (reversedDiracWeightedGlobalSolution ha hT (hA x.1) (z x.1)) x.2) :=
  measurable_reversedDiracUnscale_family hT
    (measurable_reversedDiracWeightedGlobalSolution_family ha hT P hAm hA hzm)

end SineBetaMom

end
