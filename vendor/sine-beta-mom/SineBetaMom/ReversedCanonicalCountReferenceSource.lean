module

public import SineBetaMom.ReversedCanonicalCountReferenceGeometry
public import SineBetaMom.ReversedCanonicalRawPastEquation
public import SineBetaMom.PhasePastBrownianReference
public import SineBetaMom.CJTerminalPhase

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace SineBetaMom

/-- An independent Pearson boundary, the two source negative paths, and a
fresh positive-time Brownian pair. -/
abbrev ReversedCanonicalCountSource :=
  (ℝ × (OneSidedRealPath × OneSidedRealPath)) × (OneSidedRealPath × OneSidedRealPath)

def reversedCanonicalCountSourceLaw (μ : Measure OneSidedRealPath) (δ : ℝ) :
    Measure ReversedCanonicalCountSource := ((cjPearsonLaw (δ+1)).prod (μ.prod μ)).prod (μ.prod μ)

theorem isProbabilityMeasure_reversedCanonicalCountSourceLaw
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsProbabilityMeasure (reversedCanonicalCountSourceLaw μ δ) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  unfold reversedCanonicalCountSourceLaw
  infer_instance

def reversedCanonicalCountSourcePast (ω : ReversedCanonicalCountSource) :
    OneSidedRealPath × OneSidedRealPath := ω.1.2

def reversedCanonicalCountSourceEndpoint (ω : ReversedCanonicalCountSource) : ℝ := ω.1.1

def reversedCanonicalCountSourceTerminal : ReversedCanonicalCountSource → ℝ :=
  cjTerminalPhase ∘ reversedCanonicalCountSourceEndpoint

def reversedCanonicalCountSourceSignedPast (ω : ReversedCanonicalCountSource) :
    OneSidedRealPath × OneSidedRealPath := reversedCanonicalSignedSwapOneSided (reversedCanonicalCountSourcePast ω)

def reversedCanonicalCountSourceDriver (ω : ReversedCanonicalCountSource) : BrownianDriverPath :=
  phaseBrownianWithFuture (reversedCanonicalCountSourceSignedPast ω) ω.2

theorem measurePreserving_reversedCanonicalCountSourcePast
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasurePreserving reversedCanonicalCountSourcePast (reversedCanonicalCountSourceLaw μ δ) (μ.prod μ) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  exact measurePreserving_snd.comp measurePreserving_fst

theorem measurePreserving_reversedCanonicalCountSourceSignedPast
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasurePreserving reversedCanonicalCountSourceSignedPast (reversedCanonicalCountSourceLaw μ δ) (μ.prod μ) :=
  (measurePreserving_reversedCanonicalSignedSwapOneSided hB).comp
    (measurePreserving_reversedCanonicalCountSourcePast hB hδ)

theorem reversedCanonicalCountSourceDriver_apply_of_nonpos (ω : ReversedCanonicalCountSource) {t : ℝ}
    (ht : t ≤ 0) : reversedCanonicalCountSourceDriver ω t =
      negativeBrownianDriver (reversedCanonicalCountSourceSignedPast ω) t :=
  phaseBrownianWithFuture_apply_of_nonpos _ _ ht

theorem reversedCanonicalCountSourceDriver_eq_source (ω : ReversedCanonicalCountSource) {t : ℝ}
    (ht : t ≤ 0) : reversedCanonicalCountSourceDriver ω t =
      reversedCanonicalSignedSwap (negativeBrownianDriver (reversedCanonicalCountSourcePast ω) t) :=
  (reversedCanonicalCountSourceDriver_apply_of_nonpos ω ht).trans
    (negativeBrownianDriver_reversedCanonicalSignedSwapOneSided _ _)

/-- The completed negative driver has the exact two-sided Brownian law,
with a positive-time pair independent of the boundary and the past. -/
theorem hasLaw_reversedCanonicalCountSourceDriver
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    HasLaw reversedCanonicalCountSourceDriver (twoSidedBrownianPathLaw μ) (reversedCanonicalCountSourceLaw μ δ) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (cjPearsonLaw (δ+1)) := cjPearsonLaw_isProbabilityMeasure_of_half_lt (by linarith)
  let R := (cjPearsonLaw (δ+1)).prod (μ.prod μ)
  let B (p : ℝ × (OneSidedRealPath × OneSidedRealPath)) := reversedCanonicalSignedSwapOneSided p.2
  have hPast : MeasurePreserving B R (μ.prod μ) :=
    (measurePreserving_reversedCanonicalSignedSwapOneSided hB).comp measurePreserving_snd
  exact hasLaw_phaseBrownianWithFuture.comp (hPast.prod (MeasurePreserving.id (μ.prod μ))).hasLaw

theorem isBrownianNoise_reversedCanonicalCountSource
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (φ : ℝ → ℝ → ReversedCanonicalCountSource → ℝ) :
    IsBrownianNoise (phaseModelWithDriverPath (reversedCanonicalCountSourceLaw μ δ)
      reversedCanonicalCountSourceDriver φ reversedCanonicalCountSourceTerminal) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure (reversedCanonicalCountSourceLaw μ δ) :=
    isProbabilityMeasure_reversedCanonicalCountSourceLaw hB hδ
  let P := phaseModelWithDriverPath (twoSidedBrownianPathLaw μ) id (fun _ _ _ => 0) (fun _ => 0)
  let : IsProbabilityMeasure P.law := inferInstanceAs (IsProbabilityMeasure (twoSidedBrownianPathLaw μ))
  have hNoise : IsBrownianNoise P := isBrownianNoise_twoSidedBrownianPathLaw hB _ _
  have hD := hasLaw_reversedCanonicalCountSourceDriver hB hδ
  have hm : Measurable reversedCanonicalCountSourceDriver :=
    measurable_phaseBrownianWithFuture.comp
      (((measurePreserving_reversedCanonicalCountSourceSignedPast hB hδ).measurable).prodMk measurable_snd)
  have hLaw : (reversedCanonicalCountSourceLaw μ δ).map reversedCanonicalCountSourceDriver = P.law.map id := by
    change (reversedCanonicalCountSourceLaw μ δ).map reversedCanonicalCountSourceDriver = (twoSidedBrownianPathLaw μ).map id
    rw [Measure.map_id]
    exact hD.map_eq
  exact isBrownianNoise_of_driverPathLaw hNoise measurable_id (Eventually.of_forall fun _ _ => rfl)
    hm hLaw φ reversedCanonicalCountSourceTerminal

theorem measurePreserving_reversedCanonicalCountSourceTerminal
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (δ : ℝ) :
    MeasurePreserving reversedCanonicalCountSourceTerminal (reversedCanonicalCountSourceLaw μ δ) (terminalLaw δ) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  exact (measurePreserving_cjTerminalPhase δ).comp (measurePreserving_fst.comp measurePreserving_fst)

/-- Taking any measurable observation of the upward past preserves its
independence from the literal Pearson boundary. -/
theorem measurePreserving_reversedCanonicalCountSource_joint
    {E : Type*} [MeasurableSpace E]
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (δ : ℝ) {Z : (OneSidedRealPath × OneSidedRealPath) → E} (hZ : Measurable Z) :
    MeasurePreserving (fun ω => (reversedCanonicalCountSourceEndpoint ω, Z (reversedCanonicalCountSourcePast ω)))
      (reversedCanonicalCountSourceLaw μ δ) ((cjPearsonLaw (δ+1)).prod ((μ.prod μ).map Z)) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let ρ := μ.prod μ
  let : IsProbabilityMeasure (ρ.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  exact ((MeasurePreserving.id _).prod (hZ.measurePreserving ρ)).comp measurePreserving_fst

theorem indepFun_reversedCanonicalCountSourceTerminal_signedPast
    {μ : Measure OneSidedRealPath} (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    IndepFun reversedCanonicalCountSourceTerminal reversedCanonicalCountSourceSignedPast (reversedCanonicalCountSourceLaw μ δ) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let ρ := μ.prod μ
  let μ₀ := reversedCanonicalCountSourceLaw μ δ
  let : IsProbabilityMeasure μ₀ := isProbabilityMeasure_reversedCanonicalCountSourceLaw hB hδ
  have hT := measurePreserving_reversedCanonicalCountSourceTerminal hB δ
  have hP := measurePreserving_reversedCanonicalCountSourceSignedPast hB hδ
  apply (indepFun_iff_map_prod_eq_prod_map_map hT.measurable.aemeasurable hP.measurable.aemeasurable).mpr
  rw [hT.map_eq, hP.map_eq]
  have hOut := measurePreserving_reversedCanonicalCountSource_joint hB δ
    (measurePreserving_reversedCanonicalSignedSwapOneSided hB).measurable
  rw [(measurePreserving_reversedCanonicalSignedSwapOneSided hB).map_eq] at hOut
  exact ((measurePreserving_cjTerminalPhase δ).prod (MeasurePreserving.id ρ) |>.comp hOut).map_eq

end SineBetaMom

end
