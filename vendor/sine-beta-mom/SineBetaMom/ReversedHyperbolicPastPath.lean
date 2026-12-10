module

public import SineBetaMom.ReversedHyperbolicPastMesh
public import SineBetaMom.BrownianWeightedIntegralContinuousExistence
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

abbrev ReversedHyperbolicRelativePath := C(ℝ≥0, ℝ × ℝ)

/-- The earlier path observed at age (r) before the anchor (t). Its
coordinates are the height ratio and the relative horizontal displacement. -/
noncomputable def reversedHyperbolicRelativePath (c t : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) : ReversedHyperbolicRelativePath :=
  let a := (-t).toNNReal
  let Y := hyperbolicHeight c (extendOneSidedPath p.1)
  ⟨fun r => (Y ((a + r : ℝ≥0) : ℝ) / Y a, (X p (a+r) - X p a) / Y a),
    by
      have hT : Continuous (fun r : ℝ≥0 => a+r) := continuous_const.add continuous_id
      have hY := continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) c
      exact ((hY.comp (continuous_subtype_val.comp hT)).div_const _).prodMk
        (((X p).continuous.comp hT).sub continuous_const |>.div_const _)⟩

theorem reversedHyperbolicRelativePath_apply_of_le (c : ℝ)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (p : OneSidedRealPath × OneSidedRealPath) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    reversedHyperbolicRelativePath c t X p (t-s).toNNReal =
      (hyperbolicHeight c (extendOneSidedPath p.1) (-s) /
        hyperbolicHeight c (extendOneSidedPath p.1) (-t),
       (X p (-s).toNNReal - X p (-t).toNNReal) /
        hyperbolicHeight c (extendOneSidedPath p.1) (-t)) := by
  have ha := Real.coe_toNNReal _ (neg_nonneg.mpr ht)
  have hb := Real.coe_toNNReal _ (neg_nonneg.mpr (hst.trans ht))
  have hr := Real.coe_toNNReal _ (sub_nonneg.mpr hst)
  have hTime : (-t).toNNReal + (t-s).toNNReal = (-s).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, ha, hb, hr]
    ring
  simp only [reversedHyperbolicRelativePath, ContinuousMap.coe_mk, hTime, ha, hb]

/-- A probability limit of the weighted left sums gives a raw-past measurable
version of the normalized horizontal increment. The full event works for every
continuous driver with the given negative-time restriction. -/
theorem exists_rawPast_reversedHyperbolicRelativeHorizontal
    {μB μW : Measure OneSidedRealPath} {c s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (hLeft : TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight c (extendOneSidedPath p.1)) (-t) (-s) n p.2)
      atTop (fun p => X p (-s).toNNReal - X p (-t).toNNReal)) :
    ∃ F : BrownianDriverPath → ℝ,
      @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance F ∧
      ∀ᵐ p ∂μB.prod μW, ∀ B : BrownianDriverPath,
        (∀ r ≤ 0, B r = negativeBrownianDriver p r) →
          F B = (X p (-s).toNNReal - X p (-t).toNNReal) /
            hyperbolicHeight c (extendOneSidedPath p.1) (-t) := by
  obtain ⟨k,_,hk⟩ := hLeft.exists_seq_tendsto_ae
  let F (B : BrownianDriverPath) :=
    limUnder atTop (fun n => reversedHyperbolicRelativeHorizontalSum c s t (k n) B)
  have hF : @Measurable BrownianDriverPath ℝ (continuousDriverPast t) inferInstance F := by
    let _ : MeasurableSpace BrownianDriverPath := continuousDriverPast t
    exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (measurable_reversedHyperbolicRelativeHorizontalSum c hst (k n)).stronglyMeasurable).measurable
  refine ⟨F,hF,?_⟩
  filter_upwards [hk] with p hp B hB
  have hP := hp.div_const (hyperbolicHeight c (extendOneSidedPath p.1) (-t))
  have hLim : Tendsto (fun n => reversedHyperbolicRelativeHorizontalSum c s t (k n) B) atTop
      (𝓝 ((X p (-s).toNNReal - X p (-t).toNNReal) /
        hyperbolicHeight c (extendOneSidedPath p.1) (-t))) := by
    simpa only [Function.comp_def, reversedHyperbolicRelativeHorizontalSum_eq_div c p B hB hst ht]
      using hP
  exact hLim.limUnder_eq

private theorem measurableEmbedding_reversedHyperbolicRelativePath_rational :
    MeasurableEmbedding (fun (p : ReversedHyperbolicRelativePath) (q : ℚ) => p (q : ℝ).toNNReal) := by
  let : PolishSpace ReversedHyperbolicRelativePath := {
    toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := inferInstance }
  have hm : Measurable (fun (p : ReversedHyperbolicRelativePath) (q : ℚ) => p (q : ℝ).toNNReal) :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval (q : ℝ).toNNReal
  apply hm.measurableEmbedding
  intro f g hfg
  have hDec : DenseRange Real.toNNReal := Function.Surjective.denseRange fun u =>
    ⟨(u:ℝ), Real.toNNReal_coe⟩
  have hD := hDec.comp Rat.denseRange_cast continuous_real_toNNReal
  exact DFunLike.coe_injective (hD.equalizer f.continuous g.continuous (funext fun q => congrFun hfg q))

/-- A single compact-open, raw-past measurable relative path represents
the normalized earlier Brownian geometry at every earlier time. -/
theorem exists_rawPast_reversedHyperbolicRelativePath
    {μB μW : Measure OneSidedRealPath} (c : ℝ) {t : ℝ} (ht : t ≤ 0)
    (X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath)
    (hLeft : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight c (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) :
    ∃ F : BrownianDriverPath → ReversedHyperbolicRelativePath,
      @Measurable BrownianDriverPath ReversedHyperbolicRelativePath (continuousDriverPast t) inferInstance F ∧
      ∀ᵐ p ∂μB.prod μW, ∀ B : BrownianDriverPath,
        (∀ r ≤ 0, B r = negativeBrownianDriver p r) →
          F B = reversedHyperbolicRelativePath c t X p := by
  let s (q : ℚ) : ℝ := t - ((q : ℝ).toNNReal : ℝ)
  have hst (q : ℚ) : s q ≤ t := sub_le_self _ (NNReal.coe_nonneg _)
  have hFactor (q : ℚ) := exists_rawPast_reversedHyperbolicRelativeHorizontal
    (μB := μB) (μW := μW) (c := c) (hst q) ht X (by
      have hh := hLeft (-t).toNNReal (-(s q)).toNNReal (Real.toNNReal_mono (neg_le_neg (hst q)))
      simpa only [Real.coe_toNNReal _ (neg_nonneg.mpr ht),
        Real.coe_toNNReal _ (neg_nonneg.mpr ((hst q).trans ht))] using hh)
  choose f hf hfEq using hFactor
  let V (B : BrownianDriverPath) (q : ℚ) : ℝ × ℝ :=
    (reversedHyperbolicRelativeHeight c (s q) t B, f q B)
  let E := measurableEmbedding_reversedHyperbolicRelativePath_rational
  let F := E.invFun ∘ V
  have hV : @Measurable BrownianDriverPath (ℚ → ℝ × ℝ) (continuousDriverPast t) inferInstance V := by
    let _ : MeasurableSpace BrownianDriverPath := continuousDriverPast t
    exact Measurable.of_eval fun q => (measurable_reversedHyperbolicRelativeHeight c (hst q)).prodMk (hf q)
  refine ⟨F,E.measurable_invFun.comp hV,?_⟩
  filter_upwards [ae_all_iff.mpr hfEq] with p hp B hB
  have hv : V B = fun q : ℚ => reversedHyperbolicRelativePath c t X p (q : ℝ).toNNReal := by
    funext q
    have hQ : (t-s q).toNNReal = (q : ℝ).toNNReal := by
      rw [show t - s q = ((q : ℝ).toNNReal : ℝ) by unfold s; ring, Real.toNNReal_coe]
    rw [← hQ, reversedHyperbolicRelativePath_apply_of_le c X p (hst q) ht]
    exact Prod.ext (reversedHyperbolicRelativeHeight_eq_ratio c p B hB ((hst q).trans ht) ht) (hp q B hB)
  change E.invFun (V B) = _
  rw [hv]
  exact E.leftInverse_invFun _

/-- The compact-open raw-past factor on the original independent product of
one-sided Brownian paths, with the literal continuous horizontal Itô process. -/
theorem exists_hyperbolicWeightedProcess_rawPastRelativePath
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (c : ℝ) :
    ∃ X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath,
      Measurable X ∧
      (∀ᵐ p ∂μB.prod μW, X p 0 = 0) ∧
      (∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
        (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
          brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
            (hyperbolicHeight c (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
        atTop (fun p => X p b - X p a)) ∧
      ∀ t : ℝ, t ≤ 0 →
        ∃ F : BrownianDriverPath → ReversedHyperbolicRelativePath,
          @Measurable BrownianDriverPath ReversedHyperbolicRelativePath (continuousDriverPast t) inferInstance F ∧
          ∀ᵐ p ∂μB.prod μW, ∀ B : BrownianDriverPath,
            (∀ r ≤ 0, B r = negativeBrownianDriver p r) →
              F B = reversedHyperbolicRelativePath c t X p := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let g (p : OneSidedRealPath × ℝ) := hyperbolicHeight c (extendOneSidedPath p.1) p.2
  have hEval : Continuous (fun a : OneSidedRealPath × ℝ≥0 => a.1 a.2) := continuous_eval
  have hE : Continuous (fun a : OneSidedRealPath × ℝ => extendOneSidedPath a.1 a.2) :=
    hEval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hG : Measurable g :=
    (Real.continuous_exp.comp (hE.sub (continuous_snd.const_mul c))).measurable
  have hC (p : OneSidedRealPath) : Continuous (fun r => g (p,r)) :=
    continuous_hyperbolicHeight (continuous_extendOneSidedPath p) c
  obtain ⟨X,hX,h0,hLeft,_⟩ := exists_brownianUniformWeightedContinuousProcess (η := μB) hW hW hG hC
  exact ⟨X,hX,h0,hLeft,fun _ ht => exists_rawPast_reversedHyperbolicRelativePath c ht X hLeft⟩

end SineBetaMom

end
