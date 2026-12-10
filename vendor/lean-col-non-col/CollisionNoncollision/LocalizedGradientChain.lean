module

public import CollisionNoncollision.LocalizedGradientMultipliers
public import CollisionNoncollision.CoreCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Smooth scalar chain rule in the exact closed marked-gradient graph. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set SineBetaDLR
open scoped Classical ENNReal NNReal Topology ContDiff

noncomputable section

theorem removeParticle_add_self (θ : Configuration) (x : ℝ) (hx : 1 ≤ θ.measure {x}) :
    (removeParticle θ x).add (Configuration.ofTuple (fun _ : Fin 1 => x)) = θ := by
  have hle : Measure.dirac x ≤ θ.measure := by
    apply Measure.le_iff.mpr
    intro S hS
    by_cases h : x ∈ S
    · rw [Measure.dirac_apply_of_mem h]
      exact hx.trans (measure_mono (singleton_subset_iff.mpr h))
    · simp [Measure.dirac_apply' _ hS, h]
  apply Configuration.ext_measure
  unfold removeParticle
  rw [dite_eq_left hx]
  change θ.measure - Measure.dirac x + (∑ _i : Fin 1, Measure.dirac x) = θ.measure
  rw [Fin.sum_univ_one]
  exact Measure.sub_add_cancel_of_le hle

theorem particleGradient_comp_of_occupied {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (θ : Configuration) (x : ℝ)
    (hx : 1 ≤ θ.measure {x}) :
    particleGradient (ψ ∘ f) θ x = deriv ψ (f θ) * particleGradient f θ x := by
  have h := ((hψ.differentiable (by simp) _).hasDerivAt.comp x
    (hf.differentiableAt_add_singletonTuple (removeParticle θ x) x).hasDerivAt).deriv
  change deriv (ψ ∘ (fun y => f ((removeParticle θ x).add (Configuration.ofTuple (fun _ : Fin 1 => y))))) x = _
  simpa only [removeParticle_add_self θ x hx, particleGradient] using h

theorem lipschitzWith_of_bounded_smooth_deriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {D : ℝ} (hD : ∀ x, |deriv ψ x| ≤ D) :
    LipschitzWith ⟨D, (abs_nonneg (deriv ψ 0)).trans (hD 0)⟩ ψ := by
  apply lipschitzWith_of_nnnorm_deriv_le (hψ.differentiable (by simp))
  intro x
  apply NNReal.coe_le_coe.mp
  change |deriv ψ x| ≤ D
  exact hD x

/-- Exact chain rule on the original core, as an equality of L² classes. -/
theorem Core.markedGradient_comp {μ : Law} (u : Core μ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {D : ℝ} (hD : ∀ x, |deriv ψ x| ≤ D) :
    Core.markedGradient (⟨ψ ∘ u.val, u.property.comp hψ hD⟩ : Core μ) =
      boundedMul (fun z : Configuration × ℝ => deriv ψ (u.val z.1))
        ((hψ.continuous_deriv (by simp)).measurable.comp
          ((measurable_of_isLocal u.property.1.1).comp measurable_fst)).aestronglyMeasurable
        D (ae_of_all _ fun z => hD (u.val z.1)) u.markedGradient := by
  apply Lp.ext
  filter_upwards [(Core.memLp_markedGradient
      (⟨ψ ∘ u.val, u.property.comp hψ hD⟩ : Core μ)).coeFn_toLp,
    boundedMul_ae (fun z : Configuration × ℝ => deriv ψ (u.val z.1)) _ D _ u.markedGradient,
    u.memLp_markedGradient.coeFn_toLp, ae_marked_occupied μ] with z hcomp hmul hu hz
  rw [hmul]
  rw [show u.markedGradient z = particleGradient u.val z.1 z.2 from hu]
  exact hcomp.trans (particleGradient_comp_of_occupied u.property.1 hψ z.1 z.2 hz)

/-- Smooth scalar composition with bounded derivative passes through the
same exact core graph. Only zero-preserving composition is needed here. -/
theorem closedMarkedGradientGraph_comp {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration))
    {v : Lp ℝ 2 (markedCountingMeasure μ)}
    (hG : (hf.toLp f, v) ∈ closedMarkedGradientGraph μ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    {D : ℝ} (hD : ∀ x, |deriv ψ x| ≤ D) :
    ∃ hcomp : MemLp (ψ ∘ f) 2 (μ : Measure Configuration),
      (hcomp.toLp (ψ ∘ f),
        boundedMul (fun z : Configuration × ℝ => deriv ψ (f z.1))
          ((hψ.continuous_deriv (by simp)).comp_aestronglyMeasurable
            (AEStronglyMeasurable.marked_fst hf.aestronglyMeasurable))
          D (ae_of_all _ fun z => hD (f z.1)) v) ∈ closedMarkedGradientGraph μ := by
  let L := lipschitzWith_of_bounded_smooth_deriv hψ hD
  have hcomp := L.comp_memLp hψ0 hf
  refine ⟨hcomp, ?_⟩
  obtain ⟨u, hu, hv⟩ := mem_closedMarkedGradientGraph_iff.mp hG
  obtain ⟨ns, hns, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hrep : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ n,
      (coreToL2 μ (u n) : Configuration → ℝ) θ = (u n).val θ :=
    ae_all_iff.mpr fun n => (u n).property.2.1.coeFn_toLp
  have hp : ∀ᵐ θ ∂(μ : Measure Configuration),
      Tendsto (fun n => (u (ns n)).val θ) atTop (𝓝 (f θ)) := by
    filter_upwards [hpoint, hrep, hf.coeFn_toLp] with θ hθ hr hfθ
    simpa only [hr, hfθ] using hθ
  let w (n : ℕ) : Core μ :=
    ⟨ψ ∘ (u (ns n)).val, (u (ns n)).property.comp hψ hD⟩
  have hW (n : ℕ) : coreToL2 μ (EnergyCore.ofCore (w n)) =
      L.compLp hψ0 (coreToL2 μ (u (ns n))) := by
    apply Lp.ext
    filter_upwards [(w n).property.2.1.coeFn_toLp,
      L.coeFn_compLp hψ0 (coreToL2 μ (u (ns n))), (u (ns n)).property.2.1.coeFn_toLp]
      with θ hw hl huθ
    change (coreToL2 μ (u (ns n)) : Configuration → ℝ) θ = (u (ns n)).val θ at huθ
    simp only [Function.comp_apply, huθ] at hl
    exact hw.trans hl.symm
  have hTarget : hcomp.toLp (ψ ∘ f) = L.compLp hψ0 (hf.toLp f) := by
    apply Lp.ext
    filter_upwards [hcomp.coeFn_toLp, L.coeFn_compLp hψ0 (hf.toLp f), hf.coeFn_toLp]
      with θ hθ hl hfθ
    exact hθ.trans (by simpa only [Function.comp_apply, hfθ] using hl.symm)
  have hL2 : Tendsto (fun n => coreToL2 μ (EnergyCore.ofCore (w n))) atTop
      (𝓝 (hcomp.toLp (ψ ∘ f))) := by
    rw [hTarget]
    simp_rw [hW]
    exact (L.continuous_compLp hψ0).continuousAt.tendsto.comp (hu.comp hns.tendsto_atTop)
  let a (n : ℕ) (z : Configuration × ℝ) := deriv ψ ((u (ns n)).val z.1)
  let b (z : Configuration × ℝ) := deriv ψ (f z.1)
  have ha (n : ℕ) : AEStronglyMeasurable (a n) (markedCountingMeasure μ) :=
    ((hψ.continuous_deriv (by simp)).measurable.comp
      ((measurable_of_isLocal (u (ns n)).property.1.1).comp measurable_fst)).aestronglyMeasurable
  have hb : AEStronglyMeasurable b (markedCountingMeasure μ) :=
    (hψ.continuous_deriv (by simp)).comp_aestronglyMeasurable
      (AEStronglyMeasurable.marked_fst hf.aestronglyMeasurable)
  have hA (n : ℕ) : ∀ᵐ z ∂markedCountingMeasure μ, |a n z| ≤ D := ae_of_all _ fun z => hD _
  have hB : ∀ᵐ z ∂markedCountingMeasure μ, |b z| ≤ D := ae_of_all _ fun z => hD _
  have hp' : ∀ᵐ z ∂markedCountingMeasure μ, Tendsto (fun n => a n z) atTop (𝓝 (b z)) :=
    (marked_ae_fst hp).mono fun z hz =>
      (hψ.continuous_deriv (by simp)).continuousAt.tendsto.comp hz
  have hm := tendsto_boundedMul ha hb ((abs_nonneg _).trans (hD 0)) hA hB hp'
    (hv.comp hns.tendsto_atTop)
  have hMark (n : ℕ) : coreToMarkedGradient μ (EnergyCore.ofCore (w n)) =
      boundedMul (a n) (ha n) D (hA n) (coreToMarkedGradient μ (u (ns n))) :=
    (u (ns n)).toCore.markedGradient_comp hψ hD
  apply mem_closedMarkedGradientGraph_iff.mpr
  refine ⟨fun n => EnergyCore.ofCore (w n), hL2, ?_⟩
  simpa only [hMark, Function.comp_apply, b] using hm

end
end CollisionNoncollision
