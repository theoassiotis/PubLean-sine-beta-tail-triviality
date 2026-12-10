module

public import SineBetaMom.BrownianPredictableTilt
public import SineBetaMom.BrownianCylinderLaw
import SineBetaMom.ZetaPositivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SineBetaMom

private theorem map_withDensity_comp_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} {g : B → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext S hS
  rw [Measure.map_apply hf hS, withDensity_apply _ (hS.preimage hf), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage hf), ← lintegral_indicator hS,
    lintegral_map (hg.indicator hS) hf]
  apply lintegral_congr
  intro a
  by_cases ha : f a ∈ S <;> simp [ha, Function.comp_def]

private theorem map_keepLeft_gaussianRecenter_tilt {A : Type*}
    [MeasurableSpace A] (ν : Measure A) (v : ℝ≥0)
    {θ : A → ℝ × ℝ} (hθ : Measurable θ) :
    (((ν.prod ((gaussianReal 0 v).prod (gaussianReal 0 v))).withDensity
      (fun p : A × (ℝ × ℝ) => gaussianPlanarTilt v (θ p.1) p.2)).map
      (fun p => (p.1, gaussianRecenter v (θ p.1) p.2))) =
      ν.prod ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let D (p : A × (ℝ × ℝ)) := gaussianPlanarTilt v (θ p.1) p.2
  let F (p : A × (ℝ × ℝ)) := (p.1, gaussianRecenter v (θ p.1) p.2)
  have hD : Measurable D := measurable_gaussianPlanarTilt v (hθ.comp measurable_fst) measurable_snd
  have hF : Measurable F := measurable_fst.prodMk
    (measurable_gaussianRecenter v (hθ.comp measurable_fst) measurable_snd)
  change ((ν.prod G).withDensity D).map F = ν.prod G
  ext S hS
  rw [Measure.map_apply hF hS, withDensity_apply _ (hS.preimage hF),
    ← lintegral_indicator (hS.preimage hF), lintegral_prod _ (hD.indicator (hS.preimage hF)).aemeasurable,
    Measure.prod_apply hS]
  apply lintegral_congr
  intro a
  let R := gaussianRecenter v (θ a)
  let Sₐ := Prod.mk a ⁻¹' S
  have hSₐ : MeasurableSet Sₐ := hS.preimage (by fun_prop)
  have hOne := measurePreserving_gaussianRecenter_planarTilt v (θ a)
  calc
    _ = ∫⁻ z, (R ⁻¹' Sₐ).indicator (gaussianPlanarTilt v (θ a)) z ∂G := by
      apply lintegral_congr
      intro z
      by_cases hz : R z ∈ Sₐ <;> simp [R, Sₐ, F, D] at hz ⊢ <;> simp [hz]
    _ = ((G.withDensity (gaussianPlanarTilt v (θ a))).map R) Sₐ := by
      rw [Measure.map_apply hOne.measurable hSₐ, withDensity_apply _ (hSₐ.preimage hOne.measurable),
        lintegral_indicator (hSₐ.preimage hOne.measurable)]
    _ = G Sₐ := congrArg (fun ρ : Measure (ℝ × ℝ) => ρ Sₐ) hOne.map_eq

/-- A predictable exponential tilt of an independent planar Gaussian preserves
the old weighted observation, and the recentered new increment has the
original Gaussian law independently of that observation. The prior weight is
arbitrary and may in particular be a product of preceding tilt factors. -/
theorem map_pair_gaussianRecenter_of_independent
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (v : ℝ≥0) {X : Ω → A} {θ Z : Ω → ℝ × ℝ} {W : Ω → ℝ≥0∞}
    (hX : Measurable X) (hθ : Measurable θ) (hZ : Measurable Z) (hW : Measurable W)
    (hInd : IndepFun (fun ω => (X ω, (θ ω, W ω))) Z μ)
    (hLaw : μ.map Z = (gaussianReal 0 v).prod (gaussianReal 0 v)) :
    (μ.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ ω) (Z ω))).map
      (fun ω => (X ω, gaussianRecenter v (θ ω) (Z ω))) =
      ((μ.withDensity W).map X).prod ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let B := A × ((ℝ × ℝ) × ℝ≥0∞)
  let U (ω : Ω) : B := (X ω, (θ ω, W ω))
  let J (ω : Ω) := (U ω, Z ω)
  let C (p : B) := p.2.1
  let w (p : B) := p.2.2
  let G := (gaussianReal 0 v).prod (gaussianReal 0 v)
  let D (p : B × (ℝ × ℝ)) := gaussianPlanarTilt v (C p.1) p.2
  let F (p : B × (ℝ × ℝ)) := (p.1, gaussianRecenter v (C p.1) p.2)
  let drop (p : B × (ℝ × ℝ)) := (p.1.1, p.2)
  have hU : Measurable U := hX.prodMk (hθ.prodMk hW)
  have hJ : Measurable J := hU.prodMk hZ
  have hC : Measurable C := measurable_snd.fst
  have hw : Measurable w := measurable_snd.snd
  have hD : Measurable D := measurable_gaussianPlanarTilt v (hC.comp measurable_fst) measurable_snd
  have hF : Measurable F := measurable_fst.prodMk
    (measurable_gaussianRecenter v (hC.comp measurable_fst) measurable_snd)
  have hDrop : Measurable drop := measurable_fst.fst.prodMk measurable_snd
  have hJoint : μ.map J = (μ.map U).prod G := by
    rw [show μ.map J = (μ.map U).prod (μ.map Z) from
      hInd.map_prod_eq_prod_map_map hU.aemeasurable hZ.aemeasurable, hLaw]
  have hPush : (μ.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ ω) (Z ω))).map J =
      (((μ.map U).withDensity w).prod G).withDensity D := by
    change (μ.withDensity (((fun p : B × (ℝ × ℝ) => w p.1) * D) ∘ J)).map J = _
    have hwProd : Measurable (fun p : B × (ℝ × ℝ) => w p.1) := hw.comp measurable_fst
    rw [map_withDensity_comp_eq _ hJ (hwProd.mul hD), hJoint,
      withDensity_mul _ hwProd hD, ← prod_withDensity_left hw]
  have hFMap : ((((μ.map U).withDensity w).prod G).withDensity D).map F =
      ((μ.map U).withDensity w).prod G :=
    map_keepLeft_gaussianRecenter_tilt _ v hC
  have hProj : ((μ.map U).withDensity w).map Prod.fst = (μ.withDensity W).map X := by
    rw [← map_withDensity_comp_eq μ hU hw, Measure.map_map measurable_fst hU]
    rfl
  have hDropMap : (((μ.map U).withDensity w).prod G).map drop =
      ((μ.withDensity W).map X).prod G := by
    change (((μ.map U).withDensity w).prod G).map (Prod.map Prod.fst id) = _
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, hProj, Measure.map_id]
  change (μ.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ ω) (Z ω))).map
      (drop ∘ (F ∘ J)) = _
  rw [← Measure.map_map hDrop (hF.comp hJ), ← Measure.map_map hF hJ, hPush, hFMap, hDropMap]

/-- The one-step tilted law for a Brownian increment, with the complete
raw past available for choosing the coefficient, prior weight and payload. -/
theorem measurePreserving_noiseIncrement_predictableTilt_pair
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) {A : Type*} [MeasurableSpace A]
    {X : P.Sample → A} {θ : P.Sample → ℝ × ℝ} {W : P.Sample → ℝ≥0∞}
    (hx : @Measurable P.Sample A (noisePast P a) _ X)
    (hθ : @Measurable P.Sample (ℝ × ℝ) (noisePast P a) _ θ)
    (hW : @Measurable P.Sample ℝ≥0∞ (noisePast P a) _ W) :
    let v := Real.toNNReal (b - a)
    let Z := noiseIncrement P a b
    MeasurePreserving (fun ω => (X ω, gaussianRecenter v (θ ω) (Z ω)))
      (P.law.withDensity (fun ω => W ω * gaussianPlanarTilt v (θ ω) (Z ω)))
      (((P.law.withDensity W).map X).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))) := by
  obtain ⟨hLaw, hInd⟩ := hP.2.2 a b hab
  have hZ : Measurable (noiseIncrement P a b) := (hP.1 b).sub (hP.1 a)
  have hXm := hx.mono (noisePast_le_space hP a) le_rfl
  have hθm := hθ.mono (noisePast_le_space hP a) le_rfl
  have hWm := hW.mono (noisePast_le_space hP a) le_rfl
  have hIndep : IndepFun (fun ω => (X ω, (θ ω, W ω))) (noiseIncrement P a b) P.law := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hInd (hx.prodMk (hθ.prodMk hW)).comap_le
  exact ⟨hXm.prodMk (measurable_gaussianRecenter _ hθm hZ),
    map_pair_gaussianRecenter_of_independent _ hXm hθm hZ hWm hIndep hLaw⟩

end SineBetaMom

end
