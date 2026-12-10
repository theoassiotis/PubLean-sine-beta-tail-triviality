module

public import SineBetaMom.BrownianNoiseExistence
public import SineBetaMom.HyperbolicEndpointRestartBrownian

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SineBetaMom

abbrev HyperbolicEndpointSourceSample := TwoSidedScalarSample × TwoSidedScalarSample

/-- The original two-coordinate Brownian source. Its first two independent
one-sided paths give the horizontal driver, and the last two give the
vertical driver. The phase coordinates are placeholders for this source. -/
noncomputable abbrev hyperbolicEndpointSourceModel (μB μW : Measure OneSidedRealPath) : PhaseModel where
  Sample := HyperbolicEndpointSourceSample
  space := inferInstance
  law := (μW.prod μW).prod (μB.prod μB)
  noise t p := twoSidedBrownianDriver p t
  phase _ _ _ := 0
  terminal _ := 0

@[simp] theorem hyperbolicEndpointSourceModel_noise_zero (μB μW : Measure OneSidedRealPath)
    (p : HyperbolicEndpointSourceSample) : (hyperbolicEndpointSourceModel μB μW).noise 0 p = (0,0) := by
  change (twoSidedScalarPath 0 p.1,twoSidedScalarPath 0 p.2) = (0,0)
  simp only [twoSidedScalarPath_zero]

/-- The exact two-sided Brownian noise contract holds for the mixed product
of any two one-sided Brownian laws. Their canonical path laws agree. -/
theorem isBrownianNoise_hyperbolicEndpointSourceModel {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) :
    IsBrownianNoise (hyperbolicEndpointSourceModel μB μW) := by
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  have hEq := oneSidedBrownianPathLaw_eq hB hW
  rw [hEq]
  exact isBrownianNoise_twoSidedBrownianDriver hW _ _

/-- Read the centered positive halves, with vertical path first and
horizontal path second. The centering gives exact pathwise evaluation. -/
def hyperbolicEndpointSourcePositivePair (p : HyperbolicEndpointSourceSample) :
    OneSidedRealPath × OneSidedRealPath :=
  (oneSidedBrownianShift 0 p.2.1,oneSidedBrownianShift 0 p.1.1)

theorem measurable_hyperbolicEndpointSourcePositivePair : Measurable hyperbolicEndpointSourcePositivePair := by
  have hC := measurable_oneSidedBrownianShift 0
  exact (hC.comp measurable_snd.fst).prodMk (hC.comp measurable_fst.fst)

/-- The centered positive halves have exactly the specified independent
one-sided laws in vertical-horizontal order. -/
theorem measurePreserving_hyperbolicEndpointSourcePositivePair {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) :
    MeasurePreserving hyperbolicEndpointSourcePositivePair (hyperbolicEndpointSourceModel μB μW).law
      (μB.prod μW) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  let P := hyperbolicEndpointSourceModel μB μW
  have hfB : MeasurePreserving (Prod.fst : TwoSidedScalarSample → OneSidedRealPath) (μB.prod μB) μB :=
    measurePreserving_fst
  have hfW : MeasurePreserving (Prod.fst : TwoSidedScalarSample → OneSidedRealPath) (μW.prod μW) μW :=
    measurePreserving_fst
  have hPos : MeasurePreserving (fun p : HyperbolicEndpointSourceSample => (p.2.1,p.1.1)) P.law
      (μB.prod μW) := Measure.measurePreserving_swap.comp (hfW.prod hfB)
  change MeasurePreserving (Prod.map (oneSidedBrownianShift 0) (oneSidedBrownianShift 0) ∘
    (fun p : HyperbolicEndpointSourceSample => (p.2.1,p.1.1))) P.law (μB.prod μW)
  exact ((measurePreserving_oneSidedBrownianShift hB 0).prod
    (measurePreserving_oneSidedBrownianShift hW 0)).comp hPos

/-- Pointwise correspondence with the actual source driver for every
nonnegative time, including time zero. -/
theorem hyperbolicEndpointSourceModel_noise_of_nonneg (μB μW : Measure OneSidedRealPath)
    (p : HyperbolicEndpointSourceSample) {t : ℝ} (ht : 0 ≤ t) :
    (hyperbolicEndpointSourceModel μB μW).noise t p =
      ((hyperbolicEndpointSourcePositivePair p).2 t.toNNReal,
       (hyperbolicEndpointSourcePositivePair p).1 t.toNNReal) := by
  change (twoSidedScalarPath t p.1,twoSidedScalarPath t p.2) =
    (oneSidedBrownianShift 0 p.1.1 t.toNNReal,oneSidedBrownianShift 0 p.2.1 t.toNNReal)
  simp only [twoSidedScalarPath, oneSidedBrownianShift_apply, zero_add,
    Real.toNNReal_of_nonpos (neg_nonpos.mpr ht), sub_self, sub_zero]

end SineBetaMom

end
