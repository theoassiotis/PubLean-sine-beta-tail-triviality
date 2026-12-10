module

public import SineBetaDLR.CyclicGapGibbsDensity
public import SineBetaDLR.CircularTilt
public import Mathlib.Probability.Kernel.Composition.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The unweighted uniform-root cyclic gap law, from independent uniform positions. -/
def uniformRootedGapLaw (n : ℕ) [NeZero n] : Measure (Fin n → ℝ) :=
  rootedCyclicGapLaw n (binomial (uncenteredCircularWindow n (NeZero.pos n)) n)

theorem measurable_cyclicGapEnergy (β : ℝ) (n : ℕ) [NeZero n] :
    Measurable (@cyclicGapEnergy n _ β) := by
  unfold cyclicGapEnergy
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro k _
  have hs : Measurable (fun x : Fin n → ℝ => cyclicGapSum x i k) := by
    unfold cyclicGapSum
    exact Finset.measurable_fun_sum _ fun j _ => measurable_pi_apply (i + j)
  unfold cyclicGapPotential
  exact (Real.measurable_log.comp (continuous_abs.measurable.comp
    ((Real.measurable_sin.comp (hs.const_mul (Real.pi / n))).const_mul 2))).neg

theorem ae_binomial_simplePeriodSector (n : ℕ) [NeZero n] :
    ∀ᵐ γ ∂binomial (uncenteredCircularWindow n (NeZero.pos n)) n, γ ∈ simplePeriodSector n := by
  unfold binomial
  apply (ae_map_iff (Configuration.measurable_ofTuple n).aemeasurable
    (measurableSet_simplePeriodSector n)).mpr
  filter_upwards [ae_circularReference_tuple_good n (NeZero.pos n)] with u hu
  obtain ⟨hi, hn⟩ := ofTuple_mem_fibre u hu.2
  exact ⟨hi, hn, ofTuple_simple_of_injective u hu.1⟩

/-- A measurable weight on gaps is pulled through the actual marked kernel
when it takes the same value at every root of almost every configuration. -/
private theorem withDensity_rootedCyclicGapLaw {n : ℕ} [NeZero n]
    (μ : Measure Configuration) {w : (Fin n → ℝ) → ℝ≥0∞} {v : Configuration → ℝ≥0∞}
    (hw : Measurable w) (hv : Measurable v)
    (he : ∀ᵐ γ ∂μ, ∀ j, w (rootedCyclicGaps γ j) = v γ) :
    (rootedCyclicGapLaw n μ).withDensity w = rootedCyclicGapLaw n (μ.withDensity v) := by
  rw [rootedCyclicGapLaw, Measure.withDensity_comp hw, rootedCyclicGapLaw]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ hv (Kernel.measurable_coe _ hA)]
  apply lintegral_congr_ae
  filter_upwards [he] with γ hγ
  have hw' : Measurable (Function.uncurry (fun _ : Configuration => w)) :=
    hw.comp measurable_snd
  rw [Kernel.withDensity_apply' _ hw']
  have hs : w =ᵐ[rootedCyclicGapKernel n γ] (fun _ => v γ) := by
    rw [rootedCyclicGapKernel_apply]
    change ∀ᵐ x ∂(uniformRootRankMeasure n).map (rootedCyclicGaps γ), w x = v γ
    exact (ae_map_iff (measurable_of_countable (rootedCyclicGaps γ)).aemeasurable
      (measurableSet_eq_fun hw (measurable_const (a := v γ)))).mpr (ae_of_all _ hγ)
  rw [lintegral_congr_ae (ae_restrict_of_ae hs), lintegral_const,
    Measure.restrict_apply_univ, Pi.mul_apply]

/-- The actual circular gap law has the exponential tilt in (70) relative to
the gap law of uniform independent positions. -/
theorem circularCyclicGapLaw_eq_tilted_uniformRootedGapLaw
    {β : ℝ} (hβ : 0 < β) (n : ℕ) [NeZero n] :
    circularCyclicGapLaw β n =
      (uniformRootedGapLaw n).tilted (fun x => -cyclicGapEnergy β x) := by
  let hn := NeZero.pos n
  let μ := binomial (uncenteredCircularWindow n hn) n
  let f := circularExponent β n
  let c := (β / 2) * (n : ℝ) * periodicNormalization (n : ℝ)
  let g := fun γ => f γ + c
  let G := fun x : Fin n → ℝ => -cyclicGapEnergy β x
  let K := rootedCyclicGapLaw n
  let wf := fun γ => ENNReal.ofReal (Real.exp (g γ))
  let wG := fun x => ENNReal.ofReal (Real.exp (G x))
  have hf : Integrable (fun γ => Real.exp (f γ)) μ := by
    simpa only [μ, f, binomial_uncenteredCircularWindow_eq n hn n] using
      integrable_exp_circularExponent hβ n hn
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hg : Integrable (fun γ => Real.exp (g γ)) μ := by
    simpa only [g, Real.exp_add] using hf.mul_const (Real.exp c)
  have hG : Measurable G := (measurable_cyclicGapEnergy β n).neg
  have hweights : (K μ).withDensity wG = K (μ.withDensity wf) := by
    refine withDensity_rootedCyclicGapLaw μ hG.exp.ennreal_ofReal
      ((measurable_circularExponent β n).add_const c).exp.ennreal_ofReal ?_
    filter_upwards [ae_binomial_simplePeriodSector n] with γ hγ
    intro j
    have he := cyclicGapEnergy_rooted_eq_configurationEnergy β γ hγ j
    change ENNReal.ofReal (Real.exp (-cyclicGapEnergy β (rootedCyclicGaps γ j))) =
      ENNReal.ofReal (Real.exp (circularExponent β n γ + c))
    rw [he]
    congr 2
    unfold circularExponent
    dsimp [c]
    ring
  have hnormalizer : (∫⁻ x, wG x ∂K μ) = ∫⁻ γ, wf γ ∂μ := by
    have h := congrArg (fun ν : Measure (Fin n → ℝ) => ν univ) hweights
    simpa only [K, rootedCyclicGapLaw, Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _),
      measure_univ, lintegral_const, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, one_mul] using h
  have hGint : Integrable (fun x => Real.exp (G x)) (K μ) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hG.exp.aestronglyMeasurable
      (ae_of_all _ fun x => Real.exp_nonneg (G x))).mp
    change (∫⁻ x, wG x ∂K μ) ≠ ⊤
    rw [hnormalizer]
    exact (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable
      (ae_of_all _ fun γ => Real.exp_nonneg (g γ))).mpr hg
  have hfg : μ.tilted g = μ.tilted f := by
    let : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
    calc
      μ.tilted g = (μ.tilted f).tilted (fun _ => c) := (tilted_tilted hf _).symm
      _ = _ := tilted_const _ _
  have hbase : periodicGibbsConfigurationLaw β n = μ.tilted f := by
    rw [periodicGibbsConfigurationLaw_eq_tilted hβ n hn]
    simp only [μ, f, binomial_uncenteredCircularWindow_eq n hn n]
  change K (periodicGibbsConfigurationLaw β n) = (K μ).tilted G
  rw [hbase, ← hfg, ← normalized_withDensity_exp_eq_tilted _ _ hg,
    ← normalized_withDensity_exp_eq_tilted _ _ hGint]
  change K ((∫⁻ γ, wf γ ∂μ)⁻¹ • μ.withDensity wf) =
    (∫⁻ x, wG x ∂K μ)⁻¹ • (K μ).withDensity wG
  rw [hnormalizer, hweights]
  exact Measure.comp_smul _

end
end SineBetaDLR
end
