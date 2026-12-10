module

public import SineBetaMom.BrownianNoiseExistence
public import SineBetaMom.PhasePastExtension

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace SineBetaMom

/-- The negative-time part of the centered two-sided planar driver. -/
def negativeBrownianDriver (w : OneSidedRealPath × OneSidedRealPath) (t : ℝ) : ℝ × ℝ :=
  (w.1 0 - w.1 (-t).toNNReal, w.2 0 - w.2 (-t).toNNReal)

theorem measurable_negativeBrownianDriver (t : ℝ) :
    Measurable (fun w : OneSidedRealPath × OneSidedRealPath => negativeBrownianDriver w t) := by
  have h : Measurable (fun w : OneSidedRealPath => w 0 - w (-t).toNNReal) :=
    (ContinuousMap.measurable_eval 0).sub (ContinuousMap.measurable_eval (-t).toNNReal)
  exact (h.comp measurable_fst).prodMk (h.comp measurable_snd)

/-- Attach the two independent positive-time paths to the negative paths. -/
noncomputable def phaseBrownianWithFuture (B W : OneSidedRealPath × OneSidedRealPath) : BrownianDriverPath :=
  twoSidedBrownianDriver ((W.1,B.1),(W.2,B.2))

theorem measurable_phaseBrownianWithFuture :
    Measurable (Function.uncurry phaseBrownianWithFuture) :=
  measurable_twoSidedBrownianDriver.comp
    (measurable_snd.fst.prodMk measurable_fst.fst |>.prodMk
      (measurable_snd.snd.prodMk measurable_fst.snd))

theorem phaseBrownianWithFuture_apply_of_nonpos (B W : OneSidedRealPath × OneSidedRealPath)
    {t : ℝ} (ht : t ≤ 0) : phaseBrownianWithFuture B W t = negativeBrownianDriver B t := by
  change (twoSidedScalarPath t (W.1,B.1), twoSidedScalarPath t (W.2,B.2)) = negativeBrownianDriver B t
  simp [twoSidedScalarPath, negativeBrownianDriver, Real.toNNReal_of_nonpos ht]

theorem hasLaw_phaseBrownianWithFuture {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ] :
    HasLaw (Function.uncurry phaseBrownianWithFuture) (twoSidedBrownianPathLaw μ)
      ((μ.prod μ).prod (μ.prod μ)) := by
  have hSwap : MeasurePreserving (Prod.swap : OneSidedRealPath × OneSidedRealPath → _)
      (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have h := (hSwap.prod hSwap).comp (measurePreserving_interleave μ μ μ μ)
  have hD : MeasurePreserving twoSidedBrownianDriver (twoSidedBrownianSourceLaw μ) (twoSidedBrownianPathLaw μ) :=
    measurable_twoSidedBrownianDriver.measurePreserving _
  exact hD.hasLaw.comp h.hasLaw

theorem indepFun_phaseTerminal_withFuture {P : PhaseModel} [IsProbabilityMeasure P.law]
    {μ : Measure OneSidedRealPath} [IsProbabilityMeasure μ]
    {B : P.Sample → OneSidedRealPath × OneSidedRealPath}
    (hB : MeasurePreserving B P.law (μ.prod μ)) (hT : Measurable P.terminal)
    (hI : IndepFun P.terminal B P.law) :
    IndepFun (P.terminal ∘ Prod.fst) (fun p => phaseBrownianWithFuture (B p.1) p.2)
      (P.law.prod (μ.prod μ)) := by
  let ρ := μ.prod μ
  let h (ω : P.Sample) := (P.terminal ω, B ω)
  let obs (p : P.Sample × (OneSidedRealPath × OneSidedRealPath)) := (B p.1, p.2)
  have hh : MeasurePreserving h P.law ((P.law.map P.terminal).prod ρ) :=
    ⟨hT.prodMk hB.measurable, (hI.map_prod_eq_prod_map_map hT.aemeasurable hB.measurable.aemeasurable).trans
      (congrArg _ hB.map_eq)⟩
  have hObs : MeasurePreserving obs (P.law.prod ρ) (ρ.prod ρ) := hB.prod (MeasurePreserving.id ρ)
  have hT' : MeasurePreserving (P.terminal ∘ Prod.fst) (P.law.prod ρ) (P.law.map P.terminal) :=
    (hT.measurePreserving P.law).comp measurePreserving_fst
  have hP : IndepFun (P.terminal ∘ Prod.fst) obs (P.law.prod ρ) := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hT'.measurable.aemeasurable hObs.measurable.aemeasurable).2
    rw [hT'.map_eq, hObs.map_eq]
    exact ((measurePreserving_prodAssoc (P.law.map P.terminal) ρ ρ).comp
      (hh.prod (MeasurePreserving.id ρ))).map_eq
  exact hP.comp measurable_id measurable_phaseBrownianWithFuture

private theorem lintegral_prod_fst_probability {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure ν] (f : Ω → ℝ≥0∞) :
    (∫⁻ z : Ω × Ω', f z.1 ∂μ.prod ν) = ∫⁻ ω, f ω ∂μ := by
  apply le_antisymm
  · simpa only [lintegral_const, measure_univ, mul_one] using
      (lintegral_prod_le (μ := μ) (ν := ν) fun z : Ω × Ω' => f z.1)
  · have h := lintegral_map_le (μ := μ.prod ν) f measurable_fst.aemeasurable
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h

/-- The raw past-increment algebra is unchanged by extending the noise
after its cutoff and adjoining an independent sample. -/
theorem noisePast_prod_of_agreement {P : PhaseModel} [IsProbabilityMeasure P.law]
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {B : P.Sample × Ω → BrownianDriverPath} {t : ℝ}
    (h : ∀ s ≤ t, ∀ z, B z s = P.noise s z.1) :
    noisePast (phaseModelWithDriverPath (P.law.prod ν) B
      (fun x s z => P.phase x s z.1) (P.terminal ∘ Prod.fst)) t = (noisePast P t).comap Prod.fst := by
  unfold noisePast
  simp only [MeasurableSpace.comap_iSup]
  refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun hab => iSup_congr fun hbt => ?_
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext z
  change B z b - B z a = P.noise b z.1 - P.noise a z.1
  exact congrArg₂ (· - ·) (h b hbt z) (h a (hab.trans hbt) z)

/-- Pull the exact past equation back through an independent product,
retaining all negative-time left-sum limits. -/
theorem solvesPhaseSDEOnPast_prod_of_agreement {P : PhaseModel} [IsProbabilityMeasure P.law]
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {B : P.Sample × Ω → BrownianDriverPath} {β δ cutoff : ℝ}
    (h : ∀ s ≤ cutoff, ∀ z, B z s = P.noise s z.1) (hPast : SolvesPhaseSDEOnPast P β δ cutoff) :
    SolvesPhaseSDEOnPast (phaseModelWithDriverPath (P.law.prod ν) B
      (fun x s z => P.phase x s z.1) (P.terminal ∘ Prod.fst)) β δ cutoff := by
  let Q := phaseModelWithDriverPath (P.law.prod ν) B (fun x s z => P.phase x s z.1) (P.terminal ∘ Prod.fst)
  have hFirst : MeasurePreserving (@Prod.fst P.Sample Ω) Q.law P.law := measurePreserving_fst
  intro x
  refine ⟨?_, hFirst.quasiMeasurePreserving.ae (hPast x).2⟩
  intro a ha
  have hS := (hPast x).1 a ha
  refine ⟨?_, hFirst.quasiMeasurePreserving.ae hS.2.1, ?_⟩
  · intro t ht
    change @Measurable _ _ (noisePast Q t) _ (P.phase x t ∘ Prod.fst)
    rw [noisePast_prod_of_agreement (fun s hs => h s (hs.trans ht.2))]
    exact (hS.1 t ht).comp (Measurable.of_comap_le le_rfl)
  · intro c d hac hd hcd
    apply (hS.2.2 c d hac hd hcd).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < n := Nat.zero_lt_of_lt hn
    have hg := monotone_phaseEulerUniformGrid hcd n
    have hLast := phaseEulerUniformGrid_last c d hn'
    have hSum (z : P.Sample × Ω) : phaseNoiseSum (phaseWithSameNoise Q (fun _ t => Q.phase x t)) x c d n z =
        phaseNoiseSum (phaseWithSameNoise P (fun _ t => P.phase x t)) x c d n z.1 := by
      unfold phaseNoiseSum
      apply Finset.sum_congr rfl
      intro i hi
      have h₁ : phaseEulerUniformGrid c d n (i+1) ≤ cutoff :=
        ((hg (Finset.mem_range.mp hi)).trans_eq hLast).trans hd
      have h₀ : phaseEulerUniformGrid c d n i ≤ cutoff := (hg (Nat.le_succ i)).trans h₁
      have hB₀ := h _ h₀ z
      have hB₁ := h _ h₁ z
      dsimp only [phaseEulerUniformGrid] at hB₀ hB₁
      simp only [Q, phaseWithSameNoise, phaseModelWithDriverPath, noiseIncrement]
      rw [hB₀, hB₁]
    let f (w : P.Sample) := ENNReal.ofReal
      ((P.phase x d w - P.phase x c w - (∫ t in Icc c d, phaseDrift β δ x t (P.phase x t w)) -
        phaseNoiseSum (phaseWithSameNoise P (fun _ t => P.phase x t)) x c d n w)^2)
    change (∫⁻ w, f w ∂P.law) = ∫⁻ z : P.Sample × Ω, ENNReal.ofReal
      ((Q.phase x d z - Q.phase x c z - (∫ t in Icc c d, phaseDrift β δ x t (Q.phase x t z)) -
        phaseNoiseSum (phaseWithSameNoise Q (fun _ t => Q.phase x t)) x c d n z)^2) ∂P.law.prod ν
    rw [← lintegral_prod_fst_probability P.law ν f]
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => congrArg (fun s : ℝ => ENNReal.ofReal
      ((P.phase x d z.1 - P.phase x c z.1 - (∫ t in Icc c d, phaseDrift β δ x t (P.phase x t z.1)) - s)^2))
      (hSum z).symm

end SineBetaMom

end
