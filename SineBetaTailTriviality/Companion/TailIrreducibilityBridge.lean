module

/- Smooth-local core and irreducibility comparisons
   between the Sineβ and collision/noncollision interfaces. -/

public import CollisionNoncollision.LocalizedGradientClosed
public import SineBetaTailTriviality.LocalizedTranslation
public import SineBetaTailTriviality.FormConditionalConvergence

@[expose] public section

/-! One-way comparison of the smooth-local and irreducibility interfaces.
No process-class equivalence is asserted. -/

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section

theorem tail_smoothLocal_of_isLocalSmooth {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    SineBetaTailTriviality.SmoothLocal f := by
  obtain ⟨M, hM⟩ := hf.2.1
  refine ⟨isCompact_Icc.isBounded.subset (show range f ⊆ Icc (-M) M from
    fun _ ⟨θ, hθ⟩ => hθ ▸ abs_le.mp (hM θ)), ?_, ?_⟩
  · obtain ⟨r, hr, hfr⟩ := hf.1
    refine ⟨r, hr, ?_⟩
    rw [SineBetaTailTriviality.regionSigma_eq_comap measurableSet_Ioo]
    exact hfr
  · intro r hr η hη n
    have hExt : exterior r η = η := by
      apply SineBetaDLR.Configuration.ext_measure
      change η.measure.restrict (Ioo (-r) r)ᶜ = η.measure
      apply Measure.restrict_eq_self_of_ae_mem
      exact hη
    convert hf.2.2 r hr η n using 1
    · funext x
      rw [sectorRep, hExt]
    · ext x
      simp only [windowTuples, window, Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq]

theorem tail_preEnergy_eq_receiving {μ : Law} {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    SineBetaTailTriviality.preEnergy μ f = preEnergy μ f := by
  have h := lintegral_particleGradient_sq_eq_two_preEnergy μ hf
  rw [markedCountingMeasure, Measure.lintegral_compProd
    (hf.measurable_particleGradient.pow_const 2).ennreal_ofReal] at h
  change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (particleGradient f γ x ^ 2)
    ∂γ.measure ∂(μ : Measure Configuration)) = 2 * preEnergy μ f at h
  have hTail := SineBetaTailTriviality.particleEnergy_integral_eq_two_preEnergy μ f
  change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient f γ x| ^ 2)
    ∂γ.measure ∂(μ : Measure Configuration)) = 2 * SineBetaTailTriviality.preEnergy μ f at hTail
  simp only [sq_abs] at hTail
  have hEq : (2 : ℝ≥0∞) * SineBetaTailTriviality.preEnergy μ f = 2 * preEnergy μ f :=
    hTail.symm.trans h
  have hh := congrArg (fun x : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * x) hEq
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using hh

def coreToTailCore {μ : Law} (f : Core μ) : SineBetaTailTriviality.CoreFunction μ where
  toFun := f.val
  smoothLocal := tail_smoothLocal_of_isLocalSmooth f.property.1
  memL2 := f.property.2.1
  finiteEnergy := by rw [tail_preEnergy_eq_receiving f.property.1]; exact f.property.2.2

theorem tail_closedEnergyGraph_zero_of_hasClosedEnergy_zero {μ : Law}
    {f : Configuration → ℝ} (hf : HasClosedEnergy μ f 0) :
    SineBetaTailTriviality.ClosedEnergyGraph μ (hf.1.toLp f) 0 := by
  obtain ⟨u, hu, hCauchy, hE⟩ := hf.2.2
  refine ⟨fun n => coreToTailCore (u n), ?_, ?_, ?_⟩
  · exact (approximatesL2_iff_coreToL2_tendsto (fun n => EnergyCore.ofCore (u n)) hf.1).mp hu
  · intro ε hε
    obtain ⟨N, hN⟩ := hCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    change SineBetaTailTriviality.preEnergy μ ((u m).val - (u n).val) < ε
    rw [tail_preEnergy_eq_receiving ((u m).property.1.sub (u n).property.1)]
    exact hN m n hm hn
  · have hReal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hE
    change Tendsto (fun n => (SineBetaTailTriviality.preEnergy μ (u n).val).toReal) atTop (𝓝 0)
    simp_rw [tail_preEnergy_eq_receiving (u _).property.1]
    exact hReal

/-- Only one-way core/zero-energy transfer is needed for irreducibility. -/
theorem tail_formIrreducible_to_receiving {μ : Law} (hcl : Closable μ)
    (hTail : SineBetaTailTriviality.FormIrreducible μ) : Irreducible μ := by
  intro f hf hZero
  obtain ⟨e, he⟩ := hf
  have hE : e = 0 := by rwa [closedEnergy_eq_of_hasClosedEnergy hcl he] at hZero
  subst e
  obtain ⟨c, hc⟩ := hTail (he.1.toLp f) (tail_closedEnergyGraph_zero_of_hasClosedEnergy_zero he)
  refine ⟨c, ?_⟩
  filter_upwards [he.1.coeFn_toLp, Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := (μ : Measure Configuration)) c]
    with θ hθ hConst
  rw [hc] at hθ
  exact hθ.symm.trans hConst

end

end CollisionNoncollision

end
