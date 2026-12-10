module

public import SineBetaMom.ReversedCanonicalGlobal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A jointly measurable random coefficient and a measurable continuous
path give a jointly measurable Volterra integrand. -/
theorem measurable_reversedCanonicalForcing_family {T : ℝ} (hT : 0 ≤ T)
    {A : Ω → ℝ → ReversedCanonicalCoefficient}
    (hAm : Measurable (Function.uncurry A)) {g : Ω → ReversedCanonicalPath T}
    (hgm : Measurable g) :
    Measurable (fun x : Ω × ℝ ↦ reversedCanonicalForcing hT (A x.1) (g x.1) x.2) := by
  have hEval : Measurable (fun x : Ω × ℝ ↦ g x.1 (projIcc 0 T hT x.2)) := by
    have he : Measurable (fun p : ReversedCanonicalPath T × Icc (0:ℝ) T ↦ p.1 p.2) :=
      (show Continuous (fun p : ReversedCanonicalPath T × Icc (0:ℝ) T ↦ p.1 p.2) from
        continuous_eval).measurable
    exact he.comp ((hgm.comp measurable_fst).prodMk
      ((show Continuous (projIcc 0 T hT) from continuous_projIcc).measurable.comp measurable_snd))
  have ha : Continuous (fun p : ReversedCanonicalCoefficient × ReversedCanonicalPair ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ha.measurable.comp (hAm.prodMk hEval)

/-- The weighted Volterra operator is measurably dependent on a jointly
measurable coefficient. Integrability is needed samplewise to obtain a
continuous output path, while total parameter integrals give measurability. -/
theorem measurable_reversedCanonicalVolterra_family {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : Ω → ℝ → ReversedCanonicalCoefficient}
    (hAm : Measurable (Function.uncurry A))
    (hA : ∀ ω, IntervalIntegrable (A ω) volume 0 T)
    {g : Ω → ReversedCanonicalPath T} (hgm : Measurable g) :
    Measurable (fun ω ↦ reversedCanonicalVolterra ha hT (hA ω) (g ω)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hF := measurable_reversedCanonicalForcing_family hT hAm hgm
  have hI₁ : Measurable (fun ω ↦ ∫ s in 0..(t:ℝ),
      (reversedCanonicalForcing hT (A ω) (g ω) s).1) := by
    simp only [intervalIntegral.integral_of_le t.2.1]
    exact hF.fst.stronglyMeasurable.integral_prod_right'.measurable
  have hI₂ : Measurable (fun ω ↦ ∫ s in 0..(t:ℝ), s^a *
      (reversedCanonicalForcing hT (A ω) (g ω) s).2) := by
    simp only [intervalIntegral.integral_of_le t.2.1]
    exact ((measurable_snd.pow_const a).mul hF.snd).stronglyMeasurable.integral_prod_right'.measurable
  have h := hI₁.prodMk (hI₂.const_mul ((t:ℝ)^(-a)))
  simpa only [reversedCanonicalVolterra_apply, reversedCanonicalVolterraApply_at,
    reversedCanonicalPrimitive] using h

end SineBetaMom

end
