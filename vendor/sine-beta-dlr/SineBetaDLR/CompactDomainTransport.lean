module

public import SineBetaDLR.AboveTangentCost
public import SineBetaDLR.AboveTangentCouplingLimit
public import SineBetaDLR.MoreauGibbsLaw
public import SineBetaDLR.RegularizedRelativeEntropy

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The finite convex C¹ case of Cordero–Erausquin Proposition 1.1, in the
approximate-coupling form used in (74). This is an explicit input. -/
def FinitePotentialAboveTangent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (W : E → ℝ), ConvexOn ℝ univ W → ContDiff ℝ 1 W →
    Integrable (fun z => (1 + ‖z‖ ^ 2 + ‖gradient W z‖ ^ 2) * Real.exp (-W z)) →
    ∀ (μ ρ : ProbabilityMeasure E),
      μ.toMeasure = (volume : Measure E).tilted (fun z => -W z) →
      klDiv ρ.toMeasure μ.toMeasure ≠ ⊤ →
      ∀ δ : ℝ, 0 < δ →
        ∃ π : ProbabilityMeasure (E × E), π.map Prod.fst = μ ∧ π.map Prod.snd = ρ ∧
          (∫⁻ p, ENNReal.ofReal (aboveTangentCost W p) ∂π.toMeasure) ≤
            ENNReal.ofReal ((klDiv ρ.toMeasure μ.toMeasure).toReal + δ)

private theorem exp_integrable_of_aboveTangent_moment {W : E → ℝ} (hW : Measurable W)
    (hI : Integrable (fun z => (1 + ‖z‖ ^ 2 + ‖gradient W z‖ ^ 2) * Real.exp (-W z))) :
    Integrable (fun z => Real.exp (-W z)) :=
  hI.mono' hW.neg.exp.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact le_mul_of_one_le_left (Real.exp_nonneg _)
      (by linarith only [sq_nonneg ‖z‖, sq_nonneg ‖gradient W z‖]))

/-- The regularization passage in (72)–(75) for a compact-domain extended
potential. The finite-potential transport inequality is the only transport
input. The candidate, the marginals and the Bregman cost are kept fixed. -/
theorem CompactDomainPotential.aboveTangent_of_finitePotential
    (hTransport : FinitePotentialAboveTangent E)
    {V : E → EReal} {K U : Set E} {M : ℝ} {u : E → ℝ}
    (hV : CompactDomainPotential V K M) (hU : IsOpen U)
    [IsFiniteMeasure ((volume : Measure E).restrict U)]
    [NeZero ((volume : Measure E).restrict U)]
    (hConvex : ConvexOn ℝ {z | V z ≠ ⊤} (fun z => (V z).toReal))
    (hu : ContDiffOn ℝ 1 u U) (huM : Measurable u)
    (hVu : ∀ z ∈ U, V z = (u z : EReal)) (hOut : ∀ z ∉ U, V z = ⊤)
    (μ ρ : ProbabilityMeasure E)
    (hμ : μ.toMeasure = ((volume : Measure E).restrict U).tilted (fun z => -u z))
    (hKL : klDiv ρ.toMeasure μ.toMeasure ≠ ⊤) :
    ∃ π : ProbabilityMeasure (E × E), π.map Prod.fst = μ ∧ π.map Prod.snd = ρ ∧
      (∫⁻ p, ENNReal.ofReal ((U ×ˢ U).indicator (aboveTangentCost u) p) ∂π.toMeasure) ≤
        klDiv ρ.toMeasure μ.toMeasure := by
  let W (n : ℕ) := compactMoreauRealEnvelope V ((n : ℝ) + 1)
  let wN (n : ℕ) (z : E) := Real.exp (-W n z)
  let w := U.indicator (fun z => Real.exp (-u z))
  have hM (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hC (n : ℕ) : ContDiff ℝ 1 (W n) := contDiff_one_envelope hV hConvex (hM n)
  have hConvexW (n : ℕ) : ConvexOn ℝ univ (W n) := hV.convexOn_realEnvelope hConvex (hM n).le
  have hMeas (n : ℕ) : Measurable (W n) := (hC n).continuous.measurable
  obtain ⟨R, hR⟩ := hV.compact.isBounded.exists_norm_le
  have hMoment (n : ℕ) : Integrable (fun z =>
      (1 + ‖z‖ ^ 2 + ‖gradient (W n) z‖ ^ 2) * wN n z) :=
    hV.integrable_aboveTangent_moment_of_moreau hConvex (hM n) (le_max_left 0 R)
      (fun p hp => (hR p hp).trans (le_max_right 0 R))
  have hwN (n : ℕ) : Integrable (wN n) := exp_integrable_of_aboveTangent_moment (hMeas n) (hMoment n)
  have hUi := hU.measurableSet
  have hUiG : Integrable (fun z => Real.exp (-u z)) ((volume : Measure E).restrict U) := by
    refine (integrable_const (Real.exp (-M))).mono' huM.neg.exp.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hUi] with z hz
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hm := hV.lower_bound z
    rw [hVu z hz] at hm
    exact Real.exp_le_exp.mpr (neg_le_neg (EReal.coe_le_coe_iff.mp hm))
  have hw : Integrable w := (integrable_indicator_iff hUi).mpr hUiG
  have hw₀ : 0 ≤ w := by
    intro z
    by_cases hz : z ∈ U <;> simp [w, hz, Real.exp_nonneg]
  have hZN (n : ℕ) : 0 < ∫ z, wN n z := integral_exp_pos (hwN n)
  have hZ : 0 < ∫ z, w z := by
    change 0 < ∫ z, U.indicator (fun x => Real.exp (-u x)) z
    rw [integral_indicator hUi]
    exact integral_exp_pos hUiG
  let μN (n : ℕ) : ProbabilityMeasure E :=
    normalizedWeightLaw volume (wN n) (hwN n) (fun _ => Real.exp_nonneg _) (hZN n)
  have hμN (n : ℕ) : (μN n).toMeasure = (volume : Measure E).tilted (fun z => -W n z) :=
    normalizedWeightLaw_exp_toMeasure (hwN n) (hZN n)
  have hμ' : normalizedWeightLaw volume w hw hw₀ hZ = μ := by
    apply Subtype.ext
    exact (normalizedWeightLaw_indicator_exp_toMeasure hUi hw hw₀ hZ).trans hμ.symm
  obtain ⟨hZLim, hL1⟩ := hV.moreauGibbs_normalizers_and_densityL1 hConvex
    hUi huM hVu hOut hwN
  have hμLim : Tendsto μN atTop (𝓝 μ) := by
    have hL1' : Tendsto (fun n => ∫ z,
      |wN n z / (∫ y, wN n y) - w z / (∫ y, w y)|) atTop (𝓝 0) := by
      have hEq : (∫ y, w y) = ∫ y in U, Real.exp (-u y) := integral_indicator hUi
      rw [hEq]
      exact hL1
    rw [← hμ']
    exact normalizedWeightLaw_tendsto_of_densityL1 hwN hw (fun _ _ => Real.exp_nonneg _)
      hw₀ hZN hZ hL1'
  have hB (n : ℕ) (z : E) (hz : z ∈ U) : M ≤ W n z ∧ W n z ≤ u z := by
    have hLow := compactMoreauEnvelope_lower_bound hV.lower_bound (hM n).le z
    have hHigh := compactMoreauEnvelope_le_self V ((n : ℝ) + 1) z
    rw [hV.envelope_eq_coe_real (hM n).le] at hLow hHigh
    rw [hVu z hz] at hHigh
    exact ⟨EReal.coe_le_coe_iff.mp hLow, EReal.coe_le_coe_iff.mp hHigh⟩
  have hpt (z : E) (hz : z ∈ U) : Tendsto (fun n => W n z) atTop (𝓝 (u z)) :=
    (hV.tendstoUniformlyOn_realEnvelope_compact hConvex hVu hu.continuousOn
      (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)
  have hKLTilt : klDiv ρ.toMeasure (((volume : Measure E).restrict U).tilted (fun z => -u z)) ≠ ⊤ :=
    hμ ▸ hKL
  have hEnt := regularizedGibbs_relativeEntropy_tendsto hUi huM hMeas hB hpt
    hUiG hwN hZLim hKLTilt
  have hEntFin (n : ℕ) : klDiv ρ.toMeasure (μN n).toMeasure ≠ ⊤ :=
    (hμN n).symm ▸ (hEnt.1 n).1
  have hEntLim : Tendsto (fun n => (klDiv ρ.toMeasure (μN n).toMeasure).toReal)
      atTop (𝓝 (klDiv ρ.toMeasure μ.toMeasure).toReal) := by
    simp_rw [hμN, hμ]
    exact hEnt.2
  let δ (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hδ (n : ℕ) : 0 < δ n := inv_pos.mpr (hM n)
  choose π hFst hSnd hBound using
    fun n => hTransport (W n) (hConvexW n) (hC n) (hMoment n) (μN n) ρ (hμN n)
      (hEntFin n) (δ n) (hδ n)
  have hδLim : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hb := ENNReal.continuous_ofReal.tendsto _ |>.comp (hEntLim.add hδLim)
  have hH : Tendsto (fun n => ENNReal.ofReal ((klDiv ρ.toMeasure (μN n).toMeasure).toReal + δ n))
      atTop (𝓝 (klDiv ρ.toMeasure μ.toMeasure)) := by
    rw [add_zero, ENNReal.ofReal_toReal hKL] at hb
    exact hb
  let g (n : ℕ) := aboveTangentCost (W n)
  let f := (U ×ˢ U).indicator (aboveTangentCost u)
  have hμU : ∀ᵐ x ∂μ.toMeasure, x ∈ U := by
    rw [hμ]
    exact (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem hUi)
  have hρU : ∀ᵐ x ∂ρ.toMeasure, x ∈ U := (klDiv_ne_top_iff.mp hKL).1.ae_le hμU
  have hFinDom : {z | V z ≠ ⊤} = U := by
    ext z
    by_cases hz : z ∈ U <;> simp [hz, hVu, hOut]
  have hCu : ConvexOn ℝ U u := by
    rw [hFinDom] at hConvex
    refine ⟨hConvex.1, fun x hx y hy a b ha hb hab => ?_⟩
    have hc := hConvex.2 hx hy ha hb hab
    simpa only [hVu x hx, hVu y hy, hVu _ (hConvex.1 hx hy ha hb hab), EReal.toReal_coe] using hc
  have hg₀ (n : ℕ) (p : E × E) : 0 ≤ g n p :=
    aboveTangentCost_nonneg (hConvexW n) (mem_univ _) (mem_univ _)
      ((hC n).differentiable (by norm_num) p.1)
  have hf₀ (p : E × E) : 0 ≤ f p := by
    by_cases hp : p ∈ U ×ˢ U
    · rw [show f p = _ from indicator_of_mem hp _]
      exact aboveTangentCost_nonneg hCu hp.1 hp.2
        (hu.differentiableOn_one.differentiableAt (hU.mem_nhds hp.1))
    · simp [f, hp]
  have hg (n : ℕ) : Measurable (g n) := by
    apply Continuous.measurable
    exact continuousOn_univ.mp (by simpa using
      continuousOn_aboveTangentCost isOpen_univ (hC n).contDiffOn)
  have hf : Measurable f := measurable_restricted_aboveTangentCost hU hu
  have hCont : ContinuousOn f (U ×ˢ U) :=
    (continuousOn_aboveTangentCost hU hu).congr (fun _ hp => indicator_of_mem hp _)
  have hLocal (A : Set (E × E)) (hA : IsCompact A) (hAU : A ⊆ U ×ˢ U) :
      TendstoUniformlyOn g f atTop A := by
    apply tendstoUniformlyOn_aboveTangentCost
    · exact fun _ hK hKU => hV.tendstoUniformlyOn_realEnvelope_compact hConvex hVu hu.continuousOn hK hKU
    · intro C hC' hCU
      have hGrad := hV.tendstoUniformlyOn_gradient_compact hConvex hU hVu hu hC' hCU
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually
        (Metric.tendstoUniformlyOn_iff.mp hGrad ε hε)
    · exact hA
    · exact hAU
  have hπFst : Tendsto (fun n => (π n).map Prod.fst) atTop (𝓝 μ) := by simpa only [hFst] using hμLim
  have hπSnd : Tendsto (fun n => (π n).map Prod.snd) atTop (𝓝 ρ) := by
    simp only [hSnd]
    exact tendsto_const_nhds
  exact exists_coupling_with_limiting_cost_bound hπFst hπSnd hU hU hμU hρU hf hg
    hf₀ hg₀ hCont hLocal hBound hH

end
end SineBetaDLR
end
