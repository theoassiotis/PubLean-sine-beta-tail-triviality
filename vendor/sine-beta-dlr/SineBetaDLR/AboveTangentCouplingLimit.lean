module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace SineBetaDLR

noncomputable section

private theorem isTightMeasureSet_range_of_weakLimit {E : Type*}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) : IsTightMeasureSet (Set.range fun n => (μ n).toMeasure) := by
  have hC := hμ.isCompact_insert_range
  have hK : IsCompact (closure (Set.range μ)) :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hC.isClosed)
  have hT := isTightMeasureSet_of_isCompact_closure hK
  have he : {κ : Measure E | ∃ p ∈ Set.range μ, (p : Measure E) = κ} =
      Set.range (fun n => (μ n).toMeasure) := (Set.range_comp _ _).symm
  exact he ▸ hT

/-- Tightness of the two convergent marginals gives a common subsequential
weak limit with exactly the limiting marginals. -/
theorem exists_weakSubsequence_of_convergent_coupling_marginals
    {E F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace E] [CompleteSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F] [MeasurableSpace E] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] {π : ℕ → ProbabilityMeasure (E × F)}
    {μ : ProbabilityMeasure E} {ν : ProbabilityMeasure F}
    (hμ : Tendsto (fun n => (π n).map Prod.fst) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (π n).map Prod.snd) atTop (𝓝 ν)) :
    ∃ π₀ : ProbabilityMeasure (E × F), ∃ s : ℕ → ℕ,
      StrictMono s ∧ Tendsto (π ∘ s) atTop (𝓝 π₀) ∧
      π₀.map Prod.fst = μ ∧ π₀.map Prod.snd = ν := by
  let A := Set.range (fun n => (π n).toMeasure)
  have hFst : Measure.fst '' A = Set.range (fun n => ((π n).map Prod.fst).toMeasure) :=
    (Set.range_comp _ _).symm
  have hSnd : Measure.snd '' A = Set.range (fun n => ((π n).map Prod.snd).toMeasure) :=
    (Set.range_comp _ _).symm
  have hA : IsTightMeasureSet A := IsTightMeasureSet.prodMk
    (hFst.symm ▸ isTightMeasureSet_range_of_weakLimit hμ)
    (hSnd.symm ▸ isTightMeasureSet_range_of_weakLimit hν)
  have hE : {(p : Measure (E × F)) | ∃ u ∈ Set.range π, (u : Measure (E × F)) = p} = A :=
    (Set.range_comp _ _).symm
  have hC := isCompact_closure_of_isTightMeasureSet (S := Set.range π) (hE.symm ▸ hA)
  obtain ⟨π₀, _, s, hs, hπ⟩ := hC.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨π₀,s,hs,hπ,?_,?_⟩
  · exact tendsto_nhds_unique
      (((ProbabilityMeasure.continuous_map continuous_fst).tendsto π₀).comp hπ)
      (hμ.comp hs.tendsto_atTop)
  · exact tendsto_nhds_unique
      (((ProbabilityMeasure.continuous_map continuous_snd).tendsto π₀).comp hπ)
      (hν.comp hs.tendsto_atTop)

/-- Lower bound for the cost of a weak limit when the costs converge
uniformly on compact subsets of an open set carrying the limit law. -/
theorem lintegral_le_liminf_of_weak_of_locallyUniform
    {E : Type*} [MetricSpace E] [CompleteSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {U : Set E} (hU : IsOpen U)
    (hνU : ∀ᵐ x ∂ν.toMeasure, x ∈ U)
    {f : E → ℝ} {g : ℕ → E → ℝ} (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ n x, 0 ≤ g n x) (hCont : ContinuousOn f U)
    (hLocal : ∀ K : Set E, IsCompact K → K ⊆ U → TendstoUniformlyOn g f atTop K) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂ν.toMeasure) ≤
      atTop.liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂(μ n).toMeasure) := by
  have hLevel (t : ℝ) : ν.toMeasure {x | t < f x} ≤
      atTop.liminf (fun n => (μ n).toMeasure {x | t < g n x}) := by
    let A := U ∩ f ⁻¹' Ioi t
    have hA : IsOpen A := hCont.isOpen_inter_preimage hU isOpen_Ioi
    have hEq : ν.toMeasure {x | t < f x} = ν.toMeasure A := by
      apply measure_congr
      filter_upwards [hνU] with x hx
      simp [A, hx]
    rw [hEq]
    by_contra! hContra
    obtain ⟨K,hKA,hK,hMass⟩ := innerRegularWRT_isCompact_isOpen ν.toMeasure hA _ hContra
    obtain ⟨V,hV,hKV,hVA,hVc⟩ := exists_open_between_and_isCompact_closure hK hA hKA
    have hVU : closure V ⊆ U := hVA.trans inter_subset_left
    obtain ⟨a, ha, hBound⟩ := hVc.exists_forall_le' (hCont.mono hVU)
      (fun x hx => (hVA hx).2)
    have hSub : ∀ᶠ n in atTop, V ⊆ {x | t < g n x} := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hLocal (closure V) hVc hVU)
        (a-t) (sub_pos.mpr ha)] with n hn
      intro x hx
      have hd : |f x - g n x| < a-t := by
        simpa only [Real.dist_eq] using hn x (subset_closure hx)
      have hfa := hBound x (subset_closure hx)
      change t < g n x
      linarith [(abs_lt.mp hd).2]
    have hLin := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hV
    have hLe := (measure_mono hKV).trans (hLin.trans (liminf_le_liminf
      (hSub.mono fun _ hn => measure_mono hn)))
    exact hMass.not_ge hLe
  rw [lintegral_eq_lintegral_meas_lt ν.toMeasure (Eventually.of_forall hf₀) hf.aemeasurable]
  simp_rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall (hg₀ _)) (hg _).aemeasurable]
  refine (lintegral_mono hLevel).trans (lintegral_liminf_le ?_)
  intro n
  exact (show Antitone (fun t : ℝ => (μ n).toMeasure {x | t < g n x}) from
    fun _ _ hab => measure_mono fun _ hc => hab.trans_lt hc).measurable

/-- Passage from the smooth convex approximants to the coupling in (75),
once the marginal limits and compact-interior cost approximation are supplied. -/
theorem exists_coupling_with_limiting_cost_bound
    {E F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace E] [CompleteSpace F]
    [LocallyCompactSpace E] [LocallyCompactSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F] [MeasurableSpace E] [MeasurableSpace F]
    [BorelSpace E] [BorelSpace F] {π : ℕ → ProbabilityMeasure (E × F)}
    {μ : ProbabilityMeasure E} {ν : ProbabilityMeasure F}
    (hμ : Tendsto (fun n => (π n).map Prod.fst) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (π n).map Prod.snd) atTop (𝓝 ν))
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hμU : ∀ᵐ x ∂μ.toMeasure, x ∈ U) (hνV : ∀ᵐ y ∂ν.toMeasure, y ∈ V)
    {f : (E × F) → ℝ} {g : ℕ → (E × F) → ℝ} (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ n p, 0 ≤ g n p) (hCont : ContinuousOn f (U ×ˢ V))
    (hLocal : ∀ K : Set (E × F), IsCompact K → K ⊆ U ×ˢ V → TendstoUniformlyOn g f atTop K)
    {b : ℕ → ℝ≥0∞} {H : ℝ≥0∞} (hBound : ∀ n, (∫⁻ p, ENNReal.ofReal (g n p) ∂(π n).toMeasure) ≤ b n)
    (hH : Tendsto b atTop (𝓝 H)) :
    ∃ π₀ : ProbabilityMeasure (E × F), π₀.map Prod.fst = μ ∧ π₀.map Prod.snd = ν ∧
      (∫⁻ p, ENNReal.ofReal (f p) ∂π₀.toMeasure) ≤ H := by
  obtain ⟨π₀,s,hs,hπ,hFst,hSnd⟩ := exists_weakSubsequence_of_convergent_coupling_marginals hμ hν
  have hs' := hs.tendsto_atTop
  have hFst' : π₀.toMeasure.map Prod.fst = μ.toMeasure := congrArg ProbabilityMeasure.toMeasure hFst
  have hSnd' : π₀.toMeasure.map Prod.snd = ν.toMeasure := congrArg ProbabilityMeasure.toMeasure hSnd
  have h₁ : ∀ᵐ p ∂π₀.toMeasure, p.1 ∈ U := by
    exact ae_of_ae_map measurable_fst.aemeasurable (by simpa only [hFst'] using hμU)
  have h₂ : ∀ᵐ p ∂π₀.toMeasure, p.2 ∈ V := by
    exact ae_of_ae_map measurable_snd.aemeasurable (by simpa only [hSnd'] using hνV)
  have hUV : ∀ᵐ p ∂π₀.toMeasure, p ∈ U ×ˢ V := h₁.and h₂
  have hLocSub (K : Set (E × F)) (hK : IsCompact K) (hKV : K ⊆ U ×ˢ V) :
      TendstoUniformlyOn (g ∘ s) f atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hs'.eventually (Metric.tendstoUniformlyOn_iff.mp (hLocal K hK hKV) ε hε)
  refine ⟨π₀,hFst,hSnd,?_⟩
  have hCost := lintegral_le_liminf_of_weak_of_locallyUniform hπ (hU.prod hV)
    hUV hf (fun n => hg (s n)) hf₀ (fun n => hg₀ (s n)) hCont hLocSub
  convert hCost.trans (liminf_le_liminf (Eventually.of_forall fun n => hBound (s n))) using 1
  exact (hH.comp hs').liminf_eq.symm

end
end SineBetaDLR
end
