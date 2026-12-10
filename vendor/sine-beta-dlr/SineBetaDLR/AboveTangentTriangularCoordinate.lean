module

public import SineBetaDLR.AboveTangentTriangularBoxExhaustion
public import SineBetaDLR.AboveTangentTriangularEntropyLimits

@[expose] public section

open Filter MeasureTheory Set InformationTheory
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR

noncomputable section

/-- The finite-potential inequality in coordinates. The target may be any
probability measure with finite relative entropy. -/
theorem exists_coordinate_aboveTangent_coupling {n : ℕ}
    {W : (Fin n → ℝ) → ℝ} {dW : (Fin n → ℝ) → Fin n → ℝ}
    (hW : Continuous W) (hD : Continuous dW)
    (hWd : ∀ x i, HasDerivAt (fun t => W (Function.update x i t)) (dW x i) (x i))
    (hCost₀ : ∀ p, 0 ≤ coordinateTangentCost W dW p)
    (heI : Integrable (fun x => Real.exp (-W x)) volume)
    (μ ρ : ProbabilityMeasure (Fin n → ℝ))
    (hμ : μ.toMeasure = realDensityMeasure volume
      (normalizedRealDensity volume (fun x => Real.exp (-W x))))
    (hKL : klDiv ρ.toMeasure μ.toMeasure ≠ ⊤) :
    ∃ π : ProbabilityMeasure ((Fin n → ℝ) × (Fin n → ℝ)),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ρ ∧
      (∫⁻ p, ENNReal.ofReal (coordinateTangentCost W dW p) ∂π.toMeasure) ≤
        klDiv ρ.toMeasure μ.toMeasure := by
  let X := Fin n → ℝ
  let e : X → ℝ := fun x => Real.exp (-W x)
  let Z := ∫ x, e x
  let f := normalizedRealDensity volume e
  have he : Continuous e := Real.continuous_exp.comp hW.neg
  have he₀ (x : X) : 0 < e x := Real.exp_pos _
  have hZ : 0 < Z := integral_positive_continuous_pos he he₀ heI
  have hf : Continuous f := he.div_const _
  have hf₀ (x : X) : 0 < f x := div_pos (he₀ x) hZ
  have hμf : μ.toMeasure = realDensityMeasure volume f := hμ
  obtain ⟨s, ρs, hs, hRho, hKLlim⟩ := exists_positiveContinuousEntropyLimit μ ρ hKL
  have hApproximants (j : ℕ) : ∃ π : ProbabilityMeasure (X × X),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ρs j ∧
      (∫⁻ p, ENNReal.ofReal (coordinateTangentCost W dW p) ∂π.toMeasure) ≤
        klDiv (ρs j).toMeasure μ.toMeasure := by
    obtain ⟨hq, ⟨c, C, hc, hqB⟩, hρ⟩ := hs j
    let q := s j
    let g := fun x => q x * e x
    have hq₀ (x : X) : 0 < q x := hc.trans_le (hqB x).1
    have hg : Continuous g := hq.mul he
    have hg₀ (x : X) : 0 < g x := mul_pos (hq₀ x) (he₀ x)
    have hqNorm (x : X) : ‖q x‖ ≤ C := by rw [Real.norm_of_nonneg (hq₀ x).le]; exact (hqB x).2
    have hgI : Integrable g volume :=
      heI.bdd_mul hq.aestronglyMeasurable (ae_of_all _ hqNorm)
    have hLogQ : Continuous (fun x => Real.log (q x)) := hq.log fun x => (hq₀ x).ne'
    have hlogC : ContinuousOn (fun z : ℝ => ‖Real.log z‖) (Icc c C) :=
      (Real.continuousOn_log.mono (t := Icc c C) fun z hz => (hc.trans_le hz.1).ne').norm
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hlogC
    have hLog : Integrable (fun x => Real.log (g x / e x) * g x) volume := by
      have hL := hgI.bdd_mul hLogQ.aestronglyMeasurable
        (ae_of_all _ fun x => hM (mem_image_of_mem _ (hqB x)))
      refine hL.congr (ae_of_all _ fun x => ?_)
      change Real.log (q x) * g x = Real.log (q x * e x / e x) * g x
      rw [mul_div_cancel_right₀ _ (he₀ x).ne']
    have hgNorm : (∫ x, g x) = Z := by
      have h := integral_realDensityMeasure (μ := μ.toMeasure) hq.measurable.aemeasurable
        (ae_of_all _ fun x => (hq₀ x).le) (fun _ => (1 : ℝ))
      rw [← hρ] at h
      change (∫ _ : X, (1 : ℝ) ∂(ρs j).toMeasure) = ∫ x, 1 * q x ∂μ.toMeasure at h
      have : IsProbabilityMeasure (ρs j).toMeasure := (ρs j).prop
      have hOne : (∫ _ : X, (1 : ℝ) ∂(ρs j).toMeasure) = 1 := by
        rw [integral_const, probReal_univ, one_smul]
      rw [hOne] at h
      simp only [one_mul] at h
      rw [hμf, integral_realDensityMeasure hf.measurable.aemeasurable
        (ae_of_all _ fun x => (hf₀ x).le)] at h
      have h' : (∫ x, q x * (e x / Z)) = 1 := h.symm
      simp only [← mul_div_assoc, integral_div] at h'
      exact (div_eq_iff hZ.ne').mp h' |>.trans (one_mul _)
    have hgLaw : (ρs j).toMeasure = realDensityMeasure volume (normalizedRealDensity volume g) := by
      rw [hρ, hμf]
      let G := normalizedRealDensity volume g
      have hG : Continuous G := hg.div_const _
      have hR := realDensityMeasure_ratio (μ := (volume : Measure X))
        hf.measurable hG.measurable hf₀
      have hDiv : (fun x => G x / f x) = q := by
        funext x
        change g x / (∫ y, g y) / (e x / Z) = q x
        rw [hgNorm]
        dsimp only [g]
        field_simp [(he₀ x).ne', hZ.ne']
      rw [hDiv] at hR
      exact hR.symm
    obtain ⟨π, hfst, hsnd, hcost⟩ := exists_coordinate_aboveTangent_of_positiveDensity
      hW hD hWd hCost₀ hg hg₀ heI hgI hLog
    refine ⟨π, Subtype.ext (hfst.trans hμf.symm), Subtype.ext (hsnd.trans hgLaw.symm), ?_⟩
    rw [hμf, hgLaw]
    exact hcost
  choose π hfst hsnd hCost using hApproximants
  have hF : Tendsto (fun j => (π j).map Prod.fst) atTop (𝓝 μ) := by
    simp_rw [hfst]
    exact tendsto_const_nhds
  have hS : Tendsto (fun j => (π j).map Prod.snd) atTop (𝓝 ρ) := by
    simp_rw [hsnd]
    exact hRho
  have hC := continuous_coordinateTangentCost hW hD
  exact exists_coupling_with_limiting_cost_bound hF hS
    isOpen_univ isOpen_univ (ae_of_all _ fun _ => mem_univ _) (ae_of_all _ fun _ => mem_univ _)
    hC.measurable (fun _ => hC.measurable) hCost₀ (fun _ => hCost₀) hC.continuousOn
    (fun K _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε) hCost hKLlim

end

end SineBetaDLR

end
