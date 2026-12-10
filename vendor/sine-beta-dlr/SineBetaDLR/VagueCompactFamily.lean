module

public import SineBetaDLR.ConfigurationVague
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaDLR.Configuration

noncomputable section

local instance instVagueCompactFamily : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Integrating a continuous family of tests with a common compact support
is jointly continuous in the configuration and test parameter. -/
theorem continuous_integral_compact_family {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {K : Set ℝ} (hK : IsCompact K) (hZero : ∀ t x : ℝ, x ∉ K → F (t, x) = 0) :
    Continuous (fun p : Configuration × ℝ => ∫ x, F (p.2, x) ∂p.1.measure) := by
  obtain ⟨c, hc₁, hcS, _, hcB⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_univ (subset_univ K)
  have hc₁' {x : ℝ} (hx : x ∈ K) : c x = 1 := by simpa using hc₁ hx
  have ht (t : ℝ) : Continuous (fun x => F (t,x)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have htS (t : ℝ) : HasCompactSupport (fun x => F (t,x)) :=
    HasCompactSupport.of_support_subset_isCompact hK (fun x hx => by
      by_contra h
      exact hx (hZero t x h))
  apply continuous_iff_continuousAt.mpr
  intro p
  let M := ∫ x, c x ∂p.1.measure
  have hM : 0 ≤ M := integral_nonneg fun x => (hcB x).1
  have hcP : Continuous (fun q : Configuration × ℝ => ∫ x, c x ∂q.1.measure) :=
    (continuous_integral_test _ c.continuous hcS).comp continuous_fst
  have hfP : Continuous (fun q : Configuration × ℝ => ∫ x, F (p.2, x) ∂q.1.measure) :=
    (continuous_integral_test _ (ht p.2) (htS p.2)).comp continuous_fst
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδε : δ * (M + 1) = ε / 2 := by dsimp [δ]; field_simp
  have hUni : ∀ᶠ t in 𝓝 p.2, ∀ x ∈ K, ‖F (t,x) - F (p.2,x)‖ < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _hx
    have hC : Continuous (fun q : ℝ × ℝ => ‖F q - F (p.2,q.2)‖) :=
      (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
    apply hC.continuousAt.eventually_lt_const
    simpa only [sub_self, norm_zero] using hδ
  have hmass : ∀ᶠ q : Configuration × ℝ in 𝓝 p, (∫ x, c x ∂q.1.measure) < M + 1 :=
    hcP.continuousAt.eventually (Iio_mem_nhds (lt_add_one M))
  have hnear : ∀ᶠ q : Configuration × ℝ in 𝓝 p,
      dist (∫ x, F (p.2,x) ∂q.1.measure) (∫ x, F (p.2,x) ∂p.1.measure) < ε/2 :=
    Metric.tendsto_nhds.mp hfP.continuousAt (ε/2) (half_pos hε)
  filter_upwards [(continuous_snd.tendsto p).eventually hUni, hmass, hnear]
    with q hq hqM hqF
  have hdiff (x : ℝ) : ‖F (q.2,x) - F (p.2,x)‖ ≤ δ * c x := by
    by_cases hx : x ∈ K
    · rw [hc₁' hx, mul_one]
      exact (hq x hx).le
    · rw [hZero _ _ hx, hZero _ _ hx, sub_self, norm_zero]
      exact mul_nonneg hδ.le (hcB x).1
  have hi (t : ℝ) : Integrable (fun x => F (t,x)) q.1.measure :=
    (ht t).integrable_of_hasCompactSupport (htS t)
  have hbound : ‖(∫ x, F (q.2,x) ∂q.1.measure) - (∫ x, F (p.2,x) ∂q.1.measure)‖ ≤
      δ * (∫ x, c x ∂q.1.measure) := by
    rw [← integral_sub (hi q.2) (hi p.2)]
    calc
      _ ≤ ∫ x, ‖F (q.2,x) - F (p.2,x)‖ ∂q.1.measure := norm_integral_le_integral_norm _
      _ ≤ ∫ x, δ * c x ∂q.1.measure := integral_mono ((hi q.2).sub (hi p.2)).norm
        ((c.continuous.integrable_of_hasCompactSupport hcS).const_mul δ) hdiff
      _ = _ := integral_const_mul _ _
  have hsmall := hbound.trans_lt ((mul_lt_mul_of_pos_left hqM hδ).trans_eq hδε)
  have htri := dist_triangle (∫ x, F (q.2,x) ∂q.1.measure)
    (∫ x, F (p.2,x) ∂q.1.measure) (∫ x, F (p.2,x) ∂p.1.measure)
  simp only [Real.dist_eq, Real.norm_eq_abs] at hsmall htri hqF ⊢
  linarith

/-- Vague convergence gives uniform pairing for a compactly parametrized
continuous family of tests that has a common compact support. -/
theorem tendstoUniformlyOn_integral_compact_family {ι : Type*} {l : Filter ι}
    {γs : ι → Configuration} {γ : Configuration} (h : Tendsto γs l (𝓝 γ))
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) {K I : Set ℝ}
    (hK : IsCompact K) (hI : IsCompact I) (hZero : ∀ t x : ℝ, x ∉ K → F (t,x) = 0) :
    TendstoUniformlyOn (fun i t => ∫ x, F (t,x) ∂(γs i).measure)
      (fun t => ∫ x, F (t,x) ∂γ.measure) l I := by
  let G := fun p : Configuration × ℝ => ∫ x, F (p.2,x) ∂p.1.measure
  have hG : Continuous G := continuous_integral_compact_family hF hK hZero
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hn : ∀ᶠ ζ in 𝓝 γ, ∀ t ∈ I, dist (G (γ,t)) (G (ζ,t)) < ε := by
    apply hI.eventually_forall_of_forall_eventually
    intro t _ht
    have hf : Continuous (fun p : Configuration × ℝ => dist (G (γ,p.2)) (G p)) :=
      (hG.comp (continuous_const.prodMk continuous_snd)).dist hG
    exact hf.continuousAt.eventually_lt_const (show dist (G (γ,t)) (G (γ,t)) < ε by
      simpa only [dist_self] using hε)
  exact h.eventually hn

end

end SineBetaDLR.Configuration

end
