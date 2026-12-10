module

public import SineBetaMom.CJHyperbolicCoefficientBridge
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SineBetaMom

theorem cjBetaPrimeLaw_fact30_isProbabilityMeasure {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    IsProbabilityMeasure (cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)) := by
  let μ := cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)
  let ν := cjPearsonLaw (a / 2 + δ + 1)
  let : SFinite μ := by dsimp [μ, cjBetaPrimeLaw]; infer_instance
  let : IsProbabilityMeasure ν := cjPearsonLaw_isProbabilityMeasure (by linarith)
  have hp : IsProbabilityMeasure ((μ.prod ν).map (fun p => cjHyperbolicInverse p.1 p.2)) := by
    rw [map_cjHyperbolicInverse ha hδ]
    exact cjThetaLaw_isProbabilityMeasure ha hδ
  have hprod : IsProbabilityMeasure (μ.prod ν) :=
    (Measure.isProbabilityMeasure_map_iff measurable_cjHyperbolicInverse.aemeasurable).1 hp
  have hfst : IsProbabilityMeasure ((μ.prod ν).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hprod
  rw [(measurePreserving_fst (μ := μ) (ν := ν)).map_eq] at hfst
  exact hfst

/-- Fact 30's beta-prime marginal is `1+w`. -/
theorem hasLaw_cjHyperbolic_first {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    HasLaw (fun z => (cjHyperbolicCoordinates z).1)
      (cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)) (cjThetaLaw a δ) := by
  let : IsProbabilityMeasure (cjPearsonLaw (a / 2 + δ + 1)) :=
    cjPearsonLaw_isProbabilityMeasure (by linarith)
  constructor
  · exact (measurable_fst.comp measurable_cjHyperbolicCoordinates).aemeasurable
  · have h := congrArg (Measure.map Prod.fst) (map_cjHyperbolicCoordinates ha hδ)
    rw [Measure.map_map measurable_fst measurable_cjHyperbolicCoordinates,
      measurePreserving_fst.map_eq] at h
    exact h

/-- Fact 30's Pearson marginal is `v/(2+w)`. -/
theorem hasLaw_cjHyperbolic_second {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    HasLaw (fun z => (cjHyperbolicCoordinates z).2)
      (cjPearsonLaw (a / 2 + δ + 1)) (cjThetaLaw a δ) := by
  let : IsProbabilityMeasure (cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)) :=
    cjBetaPrimeLaw_fact30_isProbabilityMeasure ha hδ
  let : IsProbabilityMeasure (cjPearsonLaw (a / 2 + δ + 1)) :=
    cjPearsonLaw_isProbabilityMeasure (by linarith)
  constructor
  · exact (measurable_snd.comp measurable_cjHyperbolicCoordinates).aemeasurable
  · have h := congrArg (Measure.map Prod.snd) (map_cjHyperbolicCoordinates ha hδ)
    rw [Measure.map_map measurable_snd measurable_cjHyperbolicCoordinates,
      measurePreserving_snd.map_eq] at h
    exact h

theorem indepFun_cjHyperbolicCoordinates {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    IndepFun (fun z => (cjHyperbolicCoordinates z).1)
      (fun z => (cjHyperbolicCoordinates z).2) (cjThetaLaw a δ) := by
  let := cjThetaLaw_isProbabilityMeasure ha hδ
  have hy := hasLaw_cjHyperbolic_first ha hδ
  have ht := hasLaw_cjHyperbolic_second ha hδ
  rw [indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable ht.aemeasurable,
    hy.map_eq, ht.map_eq]
  exact map_cjHyperbolicCoordinates ha hδ

/-- Li--Valkó, arXiv:2108.11039v1, Fact 30, real δ≥0 and a>0.
The source increment is `2γ/(1−γ)=w−iv`, so the first variable here is `w`. -/
theorem cjFact30_real {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    IndepFun (fun z => (cjAffineIncrement z).re)
      (fun z => -(cjAffineIncrement z).im / (2 + (cjAffineIncrement z).re)) (cjThetaLaw a δ) ∧
    HasLaw (fun z => 1 + (cjAffineIncrement z).re)
      (cjBetaPrimeLaw (a / 2) (a / 2 + 2 * δ + 1)) (cjThetaLaw a δ) ∧
    HasLaw (fun z => -(cjAffineIncrement z).im / (2 + (cjAffineIncrement z).re))
      (cjPearsonLaw (a / 2 + δ + 1)) (cjThetaLaw a δ) := by
  refine ⟨?_, hasLaw_cjHyperbolic_first ha hδ, hasLaw_cjHyperbolic_second ha hδ⟩
  have h := (indepFun_cjHyperbolicCoordinates ha hδ).comp
    (φ := fun y : ℝ => y - 1) (ψ := id) (by fun_prop) measurable_id
  simpa only [Function.comp_def, id_eq, cjHyperbolicCoordinates, add_sub_cancel_left] using h

/-- Fact 30 at the terminal parameter: w=−1 almost surely, v is Pearson IV,
and the constant coordinate is independent of v. -/
theorem cjFact30_terminal_real {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ᵐ z ∂cjThetaTerminalLaw δ, (cjAffineIncrement z).re = -1) ∧
    HasLaw (fun z => -(cjAffineIncrement z).im) (cjPearsonLaw (δ + 1)) (cjThetaTerminalLaw δ) ∧
    IndepFun (fun z => (cjAffineIncrement z).re)
      (fun z => -(cjAffineIncrement z).im) (cjThetaTerminalLaw δ) := by
  let := cjThetaTerminalLaw_isProbabilityMeasure hδ
  have hw := cjAffineIncrement_terminal_real_ae δ
  have hwe : (fun z => (cjAffineIncrement z).re) =ᵐ[cjThetaTerminalLaw δ] (fun _ => -1) := hw
  refine ⟨hw, ⟨?_, map_cjAffineIncrement_terminal_im δ⟩, ?_⟩
  · apply Measurable.aemeasurable
    unfold cjAffineIncrement
    fun_prop
  · exact (indepFun_const_left (-1 : ℝ) (fun z => -(cjAffineIncrement z).im)).congr
      hwe.symm Filter.EventuallyEq.rfl

end SineBetaMom

end
