module

public import SineBetaMom.ReversedHyperbolicPastSimultaneous
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace SineBetaMom

/-- Recover the relative endpoint from the earlier path by evaluating
its horizontal coordinate at ages tending to infinity. -/
noncomputable def reversedHyperbolicRelativeBoundary (F : BrownianDriverPath → ReversedHyperbolicRelativePath)
    (B : BrownianDriverPath) : ℝ :=
  limUnder atTop (fun n : ℕ => (F B n).2)

theorem measurable_reversedHyperbolicRelativeBoundary {t : ℝ}
    {F : BrownianDriverPath → ReversedHyperbolicRelativePath}
    (hF : @Measurable BrownianDriverPath ReversedHyperbolicRelativePath (continuousDriverPast t) inferInstance F) :
    @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance
      (reversedHyperbolicRelativeBoundary F) := by
  let _ : MeasurableSpace BrownianDriverPath := continuousDriverPast t
  exact (StronglyMeasurable.limUnder (l := atTop) fun n : ℕ =>
    ((ContinuousMap.measurable_eval (n : ℝ≥0)).comp hF).snd.stronglyMeasurable).measurable

theorem reversedHyperbolicRelativeBoundary_eq_of_tendsto (c : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) {endpoint t : ℝ} (ht : t ≤ 0)
    {F : BrownianDriverPath → ReversedHyperbolicRelativePath} {B : BrownianDriverPath}
    (hF : F B = reversedHyperbolicRelativePath c t X p)
    (hEndpoint : Tendsto (fun u : ℝ≥0 => X p u) atTop (𝓝 endpoint)) :
    reversedHyperbolicRelativeBoundary F B =
      (endpoint - X p (-t).toNNReal) / hyperbolicHeight c (extendOneSidedPath p.1) (-t) := by
  let a := (-t).toNNReal
  have hAge : Tendsto (fun n : ℕ => a + (n : ℝ≥0)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left a.coe_nonneg)
      (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have h := ((hEndpoint.comp hAge).sub_const (X p a)).div_const
    (hyperbolicHeight c (extendOneSidedPath p.1) (-t))
  unfold reversedHyperbolicRelativeBoundary
  rw [hF]
  apply Tendsto.limUnder_eq
  simpa only [Function.comp_def, reversedHyperbolicRelativePath, ContinuousMap.coe_mk,
    Real.coe_toNNReal _ (neg_nonneg.mpr ht), a] using h

end SineBetaMom

end
