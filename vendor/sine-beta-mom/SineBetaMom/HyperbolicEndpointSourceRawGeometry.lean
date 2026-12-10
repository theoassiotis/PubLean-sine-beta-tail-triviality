module

public import SineBetaMom.HyperbolicEndpointSourceConditional
import SineBetaMom.PhaseFiniteUniquenessEstimates
import Mathlib.Topology.Instances.Rat

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace SineBetaMom

private theorem measurableEmbedding_sourceGeometry_rational :
    MeasurableEmbedding (fun (z : HyperbolicEndpointGeometryPath) (q : ℚ) => z (q:ℝ).toNNReal) := by
  let : StandardBorelSpace HyperbolicEndpointGeometryPath := standardBorel_hyperbolicEndpointGeometryPath
  have hM : Measurable (fun (z : HyperbolicEndpointGeometryPath) (q : ℚ) => z (q:ℝ).toNNReal) :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval (q:ℝ).toNNReal
  apply hM.measurableEmbedding
  intro z w hzw
  have hN : DenseRange Real.toNNReal := Function.Surjective.denseRange fun u =>
    ⟨(u:ℝ),Real.toNNReal_coe⟩
  have hD := hN.comp Rat.denseRange_cast continuous_real_toNNReal
  exact DFunLike.coe_injective (hD.equalizer z.continuous w.continuous (funext fun q => congrFun hzw q))

/-- The source stopped geometry admits a continuous-path version that is
raw-past measurable at the deterministic cutoff. -/
theorem exists_rawPast_hyperbolicEndpointSourceStoppedGeometry {μB μW : Measure OneSidedRealPath}
    (δ : ℝ) (T : ℝ≥0) {H : HyperbolicEndpointSourceSample → OneSidedRealPath}
    {X : ℝ → HyperbolicEndpointSourceSample → ℝ}
    (hX : ∀ t ≥ 0, @Measurable HyperbolicEndpointSourceSample ℝ
      (noisePast (hyperbolicEndpointSourceModel μB μW) t) inferInstance (X t))
    (hEq : ∀ᵐ p ∂(hyperbolicEndpointSourceModel μB μW).law,
      ∀ t : ℝ, X t p = H p t.toNNReal) :
    let P := hyperbolicEndpointSourceModel μB μW
    ∃ G : HyperbolicEndpointSourceSample → HyperbolicEndpointGeometryPath,
      @Measurable HyperbolicEndpointSourceSample HyperbolicEndpointGeometryPath (noisePast P (T:ℝ)) inferInstance G ∧
      G =ᵐ[P.law] hyperbolicEndpointSourceStoppedGeometry δ T H := by
  let P := hyperbolicEndpointSourceModel μB μW
  let t (q : ℚ) := min (q:ℝ).toNNReal T
  let E (p : HyperbolicEndpointGeometryPath) (q : ℚ) := p (q:ℝ).toNNReal
  have hE : MeasurableEmbedding E := measurableEmbedding_sourceGeometry_rational
  let V (p : HyperbolicEndpointSourceSample) (q : ℚ) :=
    (X (t q:ℝ) p,hyperbolicStepHeight P (δ+1/2) (t q:ℝ) p)
  have hV : @Measurable HyperbolicEndpointSourceSample (ℚ → ℝ × ℝ) (noisePast P (T:ℝ)) inferInstance V := by
    let _ : MeasurableSpace HyperbolicEndpointSourceSample := noisePast P (T:ℝ)
    apply Measurable.of_eval
    intro q
    have hle : (t q : ℝ) ≤ T := NNReal.coe_le_coe.mpr (min_le_right _ _)
    have hM := (measurable_noiseIncrement_past P (t q).coe_nonneg hle).snd
    have hN : (fun p => (noiseIncrement P 0 (t q:ℝ) p).2) = fun p => (P.noise (t q:ℝ) p).2 := by
      funext p
      change (P.noise (t q:ℝ) p).2-(P.noise 0 p).2 = (P.noise (t q:ℝ) p).2
      rw [show P.noise 0 p=(0,0) from hyperbolicEndpointSourceModel_noise_zero μB μW p,sub_zero]
    rw [hN] at hM
    have hY : Measurable (hyperbolicStepHeight P (δ+1/2) (t q:ℝ)) :=
      Real.continuous_exp.measurable.comp (hM.sub_const _)
    exact (((hX (t q:ℝ) (t q).coe_nonneg).mono (monotone_noisePast P hle) le_rfl).prodMk hY)
  refine ⟨hE.invFun ∘ V,hE.measurable_invFun.comp hV,?_⟩
  filter_upwards [hEq] with p hp
  have hVal : V p = E (hyperbolicEndpointSourceStoppedGeometry δ T H p) := by
    funext q
    have hN := congrArg Prod.snd (hyperbolicEndpointSourceModel_noise_of_nonneg μB μW p (t q).coe_nonneg)
    change (X (t q:ℝ) p,hyperbolicStepHeight P (δ+1/2) (t q:ℝ) p) = _
    rw [hp (t q:ℝ),Real.toNNReal_coe]
    unfold E hyperbolicEndpointSourceStoppedGeometry hyperbolicStepHeight
    rw [hyperbolicEndpointStoppedGeometry_apply,hN,Real.toNNReal_coe]
  change hE.invFun (V p) = _
  rw [hVal]
  exact hE.leftInverse_invFun _

end SineBetaMom

end
