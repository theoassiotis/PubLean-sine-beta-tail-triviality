module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Rotation with cosine `c` and sine `s`, optionally preceded by
reflection of the second coordinate. -/
def brownianPlanarOrthogonal (reflected : Bool) (c s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let y := if reflected then -z.2 else z.2
  (c * z.1 - s * y, s * z.1 + c * y)

theorem measurable_brownianPlanarOrthogonal {Ω : Type*} [MeasurableSpace Ω]
    {c s : Ω → ℝ} {Z : Ω → ℝ × ℝ} (reflected : Bool)
    (hc : Measurable c) (hs : Measurable s) (hZ : Measurable Z) :
    Measurable (fun ω => brownianPlanarOrthogonal reflected (c ω) (s ω) (Z ω)) := by
  let v (ω : Ω) := if reflected then -(Z ω).2 else (Z ω).2
  have hv : Measurable v := by
    cases reflected
    · exact hZ.snd
    · exact hZ.snd.neg
  exact ((hc.mul hZ.fst).sub (hs.mul hv)).prodMk ((hs.mul hZ.fst).add (hc.mul hv))

/-- A deterministic unit-coefficient orthogonal transformation preserves a
planar centered Gaussian with independent coordinates of equal variance,
including variance zero. -/
theorem measurePreserving_brownianPlanarOrthogonal (reflected : Bool) (v : ℝ≥0)
    {c s : ℝ} (hUnit : c^2 + s^2 = 1) :
    MeasurePreserving (brownianPlanarOrthogonal reflected c s)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let ζ : ℂ := ⟨c, s⟩
  have hNorm : ‖ζ‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(c*c+s*s) = 1
    rw [← pow_two, ← pow_two, hUnit, Real.sqrt_one]
  have hc : Real.cos ζ.arg = c := by simpa [hNorm, ζ] using Complex.norm_mul_cos_arg ζ
  have hs : Real.sin ζ.arg = s := by simpa [hNorm, ζ] using Complex.norm_mul_sin_arg ζ
  let G := gaussianReal 0 v
  let R : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.rotation (-ζ.arg)
  have hR : MeasurePreserving R (G.prod G) (G.prod G) := by
    refine ⟨R.continuous.measurable, IsGaussian.map_rotation_eq_self ?_ _⟩
    simpa only [id_eq] using (integral_id_gaussianReal (μ := 0) (v := v))
  let F (z : ℝ × ℝ) := (z.1, if reflected then -z.2 else z.2)
  have hF : MeasurePreserving F (G.prod G) (G.prod G) := by
    cases reflected
    · exact MeasurePreserving.id _
    · have hNeg : MeasurePreserving (fun w : ℝ => -w) G G := by
        refine ⟨measurable_id.neg, ?_⟩
        simp [G, gaussianReal_map_neg]
      exact (MeasurePreserving.id G).prod hNeg
  have hEq : R ∘ F = brownianPlanarOrthogonal reflected c s := by
    funext z
    simp only [R, Function.comp_apply, ContinuousLinearMap.rotation_apply, Real.cos_neg,
      Real.sin_neg, hc, hs, neg_neg, smul_eq_mul, F, brownianPlanarOrthogonal]
    apply Prod.ext
    · ring
    · rfl
  rw [← hEq]
  exact hR.comp hF

private theorem map_keepLeft_brownianPlanarOrthogonal
    {A : Type*} [MeasurableSpace A] (ν : Measure A) (reflected : Bool) (v : ℝ≥0)
    {c s : A → ℝ} (hc : Measurable c) (hs : Measurable s)
    (hUnit : ∀ᵐ a ∂ν, c a ^ 2 + s a ^ 2 = 1) :
    ((ν.prod ((gaussianReal 0 v).prod (gaussianReal 0 v))).map
      (fun p : A × (ℝ × ℝ) => (p.1, brownianPlanarOrthogonal reflected (c p.1) (s p.1) p.2))) =
      ν.prod ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let F (p : A × (ℝ × ℝ)) := (p.1, brownianPlanarOrthogonal reflected (c p.1) (s p.1) p.2)
  have hF : Measurable F := measurable_fst.prodMk
    (measurable_brownianPlanarOrthogonal reflected (hc.comp measurable_fst)
      (hs.comp measurable_fst) measurable_snd)
  change (ν.prod G).map F = ν.prod G
  ext S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hS.preimage hF), Measure.prod_apply hS]
  apply lintegral_congr_ae
  filter_upwards [hUnit] with a ha
  let R := brownianPlanarOrthogonal reflected (c a) (s a)
  have hR := measurePreserving_brownianPlanarOrthogonal reflected v ha
  have hSec : Prod.mk a ⁻¹' (F ⁻¹' S) = R ⁻¹' (Prod.mk a ⁻¹' S) := rfl
  change G (Prod.mk a ⁻¹' (F ⁻¹' S)) = G (Prod.mk a ⁻¹' S)
  have hSecMeas : MeasurableSet (Prod.mk a ⁻¹' S) := hS.preimage (by fun_prop)
  rw [hSec, ← Measure.map_apply (μ := G) (f := R) hR.measurable hSecMeas]
  exact congrArg (fun ρ : Measure (ℝ × ℝ) => ρ (Prod.mk a ⁻¹' S)) hR.map_eq

/-- A random orthogonal transformation whose coefficients are independent of a
centered isotropic Gaussian preserves the Gaussian law jointly with any
observed past carried by those coefficients. -/
theorem map_pair_brownianPlanarOrthogonal_of_independent
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (reflected : Bool) (v : ℝ≥0) {X : Ω → A} {c s : Ω → ℝ} {Z : Ω → ℝ × ℝ}
    (hX : Measurable X) (hc : Measurable c) (hs : Measurable s) (hZ : Measurable Z)
    (hInd : IndepFun (fun ω => (X ω, (c ω, s ω))) Z μ)
    (hLaw : μ.map Z = (gaussianReal 0 v).prod (gaussianReal 0 v))
    (hUnit : ∀ᵐ ω ∂μ, c ω ^ 2 + s ω ^ 2 = 1) :
    μ.map (fun ω => (X ω, brownianPlanarOrthogonal reflected (c ω) (s ω) (Z ω))) =
      (μ.map X).prod ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let U (ω : Ω) := (X ω, (c ω, s ω))
  let C (a : A × (ℝ × ℝ)) := a.2.1
  let S (a : A × (ℝ × ℝ)) := a.2.2
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let F (p : (A × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    (p.1, brownianPlanarOrthogonal reflected (C p.1) (S p.1) p.2)
  let drop (p : (A × (ℝ × ℝ)) × (ℝ × ℝ)) := (p.1.1, p.2)
  have hU : Measurable U := hX.prodMk (hc.prodMk hs)
  have hC : Measurable C := measurable_snd.fst
  have hS : Measurable S := measurable_snd.snd
  have hF : Measurable F := measurable_fst.prodMk
    (measurable_brownianPlanarOrthogonal reflected (hC.comp measurable_fst)
      (hS.comp measurable_fst) measurable_snd)
  have hDropMeas : Measurable drop := measurable_fst.fst.prodMk measurable_snd
  have hUnitMeas : MeasurableSet {u : A × (ℝ × ℝ) | C u ^ 2 + S u ^ 2 = 1} :=
    measurableSet_eq_fun ((hC.pow_const (2 : ℕ)).add (hS.pow_const (2 : ℕ))) measurable_const
  have hUnit' : ∀ᵐ u ∂(μ.map U), C u ^ 2 + S u ^ 2 = 1 :=
    (ae_map_iff hU.aemeasurable hUnitMeas).mpr hUnit
  have hFMap : ((μ.map U).prod G).map F = (μ.map U).prod G :=
    map_keepLeft_brownianPlanarOrthogonal (μ.map U) reflected v hC hS hUnit'
  let : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hProj : MeasurePreserving Prod.fst (μ.map U) (μ.map X) := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst hU]
    rfl
  have hDrop : MeasurePreserving drop ((μ.map U).prod G) ((μ.map X).prod G) :=
    hProj.prod (MeasurePreserving.id G)
  have hJoint := hInd.map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable
  change μ.map (drop ∘ (F ∘ (fun ω => (U ω, Z ω)))) = _
  rw [← Measure.map_map hDropMeas (hF.comp (hU.prodMk hZ)),
    ← Measure.map_map hF (hU.prodMk hZ), hJoint, hLaw, hFMap, hDrop.map_eq]

end SineBetaMom

end
