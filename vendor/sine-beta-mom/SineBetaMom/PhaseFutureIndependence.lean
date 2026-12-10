module

public import SineBetaMom.BrownianNoiseExistenceContinuous
public import SineBetaMom.PhaseTimeTranslationDriver

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SineBetaMom

/-- Observe the entire Brownian increment record after a deterministic time. -/
def noiseFutureRecord (P : PhaseModel) (a : ℝ) (ω : P.Sample) (u : ℝ≥0) : ℝ × ℝ :=
  noiseIncrement P a (a + u) ω

theorem measurable_noisePastRecord {P : PhaseModel} (hP : IsBrownianNoise P) (a : ℝ) :
    Measurable (noisePastRecord P a) :=
  Measurable.of_eval fun u => (hP.1 u.val.2).sub (hP.1 u.val.1)

theorem measurable_noiseFutureRecord {P : PhaseModel} (hP : IsBrownianNoise P) (a : ℝ) :
    Measurable (noiseFutureRecord P a) :=
  Measurable.of_eval fun u => (hP.1 (a + u)).sub (hP.1 a)

private theorem indepFun_past_future_twoSided {μ : Measure OneSidedRealPath}
    [IsProbabilityMeasure μ]
    (φ : ℝ → ℝ → TwoSidedScalarSample × TwoSidedScalarSample → ℝ)
    (η : TwoSidedScalarSample × TwoSidedScalarSample → ℝ) :
    let P := phaseModelWithDriverPath (twoSidedBrownianSourceLaw μ) twoSidedBrownianDriver φ η
    IndepFun (noisePastRecord P 0) (noiseFutureRecord P 0) P.law := by
  intro P
  let X (p : OneSidedRealPath) (u : NoisePastInterval 0) :=
    p (-u.val.1).toNNReal - p (-u.val.2).toNNReal
  let Y (p : OneSidedRealPath) (u : ℝ≥0) := p u - p 0
  have hX : Measurable X := Measurable.of_eval fun u =>
    (ContinuousMap.measurable_eval (-u.val.1).toNNReal).sub
      (ContinuousMap.measurable_eval (-u.val.2).toNNReal)
  have hY : Measurable Y := Measurable.of_eval fun u =>
    (ContinuousMap.measurable_eval u).sub (ContinuousMap.measurable_eval 0)
  have hPair : IndepFun (fun p : TwoSidedScalarSample => X p.2) (fun p => Y p.1) (μ.prod μ) :=
    (indepFun_prod hY hX).symm
  have h := indepFun_prod_blocks (hX.comp measurable_snd) (hY.comp measurable_fst)
    (hX.comp measurable_snd) (hY.comp measurable_fst) hPair hPair
  let combine (ι : Type) (p : (ι → ℝ) × (ι → ℝ)) (u : ι) := (p.1 u, p.2 u)
  have hCombine (ι : Type) : Measurable (combine ι) := Measurable.of_eval fun u =>
    ((measurable_pi_apply u).comp measurable_fst).prodMk ((measurable_pi_apply u).comp measurable_snd)
  refine (h.comp (hCombine (NoisePastInterval 0)) (hCombine ℝ≥0)).congr ?_ ?_
  · exact Eventually.of_forall fun p => by
      funext u
      have ha : u.val.1.toNNReal = 0 := Real.toNNReal_of_nonpos (u.property.1.trans u.property.2)
      have hb : u.val.2.toNNReal = 0 := Real.toNNReal_of_nonpos u.property.2
      change (X p.1.2 u, X p.2.2 u) = (twoSidedScalarPath u.val.2 p.1 - twoSidedScalarPath u.val.1 p.1,
        twoSidedScalarPath u.val.2 p.2 - twoSidedScalarPath u.val.1 p.2)
      congr 1 <;> simp only [X, twoSidedScalarPath, ha, hb, sub_self, zero_sub] <;> ring
  · exact Eventually.of_forall fun p => by
      funext u
      have hu : (-(u : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.mpr u.coe_nonneg)
      change (Y p.1.1 u, Y p.2.1 u) =
        (twoSidedScalarPath (0 + u) p.1 - twoSidedScalarPath 0 p.1,
          twoSidedScalarPath (0 + u) p.2 - twoSidedScalarPath 0 p.2)
      simp [Y, twoSidedScalarPath, hu]

private theorem indepFun_past_future_zero {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) : IndepFun (noisePastRecord P 0) (noiseFutureRecord P 0) P.law := by
  obtain ⟨μ, hProb, hB⟩ := exists_oneSidedBrownianPathLaw
  let : IsProbabilityMeasure μ := hProb
  let Q := phaseModelWithDriverPath (twoSidedBrownianSourceLaw μ) twoSidedBrownianDriver
    (fun _ _ _ => 0) (fun _ => 0)
  let : IsProbabilityMeasure Q.law := show IsProbabilityMeasure (twoSidedBrownianSourceLaw μ) from inferInstance
  have hQ : IsBrownianNoise Q := isBrownianNoise_twoSidedBrownianDriver hB _ _
  let F (B : ℝ → ℝ × ℝ) : (NoisePastInterval 0 → ℝ × ℝ) × (ℝ≥0 → ℝ × ℝ) :=
    (fun u => B u.val.2 - B u.val.1, fun u => B (0 + u) - B 0)
  have hF : Measurable F :=
    (Measurable.of_eval fun u => (measurable_pi_apply u.val.2).sub (measurable_pi_apply u.val.1)).prodMk
      (Measurable.of_eval fun u => (measurable_pi_apply (0 + (u : ℝ))).sub (measurable_pi_apply 0))
  have hJ := congrArg (Measure.map F) (brownianNoise_arrayLaw_eq hP hQ (fun t : ℝ => t))
  rw [Measure.map_map hF (Measurable.of_eval hP.1), Measure.map_map hF (Measurable.of_eval hQ.1)] at hJ
  change P.law.map (fun ω => (noisePastRecord P 0 ω, noiseFutureRecord P 0 ω)) =
    Q.law.map (fun ω => (noisePastRecord Q 0 ω, noiseFutureRecord Q 0 ω)) at hJ
  have hPM := (measurable_noisePastRecord hP 0).prodMk (measurable_noiseFutureRecord hP 0)
  have hQM := (measurable_noisePastRecord hQ 0).prodMk (measurable_noiseFutureRecord hQ 0)
  have hM₁ := congrArg (Measure.map Prod.fst) hJ
  rw [Measure.map_map measurable_fst hPM, Measure.map_map measurable_fst hQM] at hM₁
  have hM₂ := congrArg (Measure.map Prod.snd) hJ
  rw [Measure.map_map measurable_snd hPM, Measure.map_map measurable_snd hQM] at hM₂
  change P.law.map (noisePastRecord P 0) = Q.law.map (noisePastRecord Q 0) at hM₁
  change P.law.map (noiseFutureRecord P 0) = Q.law.map (noiseFutureRecord Q 0) at hM₂
  have hInd : IndepFun (noisePastRecord Q 0) (noiseFutureRecord Q 0) Q.law :=
    indepFun_past_future_twoSided _ _
  apply (indepFun_iff_map_prod_eq_prod_map_map (measurable_noisePastRecord hP 0).aemeasurable
    (measurable_noiseFutureRecord hP 0).aemeasurable).2
  rw [hJ, hM₁, hM₂]
  exact hInd.map_prod_eq_prod_map_map (measurable_noisePastRecord hQ 0).aemeasurable
    (measurable_noiseFutureRecord hQ 0).aemeasurable

/-- The whole future increment record, with its product measurable space,
is independent of the raw past at the starting time. -/
theorem indep_noisePast_noiseFuture {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) (a : ℝ) :
    Indep (noisePast P a) (MeasurableSpace.comap (noiseFutureRecord P a) inferInstance) P.law := by
  let Q := phaseModelTimeTranslate P 0 a
  let : IsProbabilityMeasure Q.law := ‹IsProbabilityMeasure P.law›
  have hQ := indepFun_past_future_zero (isBrownianNoise_phaseModelTimeTranslate hP 0 a)
  rw [IndepFun_iff_Indep, ← noisePast_eq_comap_record] at hQ
  have hEq : noiseFutureRecord Q 0 = noiseFutureRecord P a := by
    funext ω u
    simp only [noiseFutureRecord, zero_add, Q, noiseIncrement_phaseModelTimeTranslate]
    rw [add_comm (u : ℝ) a]
  rwa [noisePast_phaseModelTimeTranslate, zero_add, hEq] at hQ

/-- Any adapted phase value is independent of the entire future Brownian
record. This includes the initial value used to restart at time `−1`. -/
theorem indepFun_phase_noiseFutureRecord {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {β δ : ℝ} (hS : SolvesPhaseSDE P β δ) (spectral a : ℝ) :
    IndepFun (P.phase spectral a) (noiseFutureRecord P a) P.law := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_noisePast_noiseFuture hP a) ((hS spectral).1 a).comap_le

/-- A measurable continuous version of the future driver can be used to
restart at any deterministic time, with independence of the initial phase. -/
theorem exists_indepFun_phase_noiseFuturePath {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P) {β δ : ℝ} (hS : SolvesPhaseSDE P β δ) (spectral a : ℝ) :
    ∃ F : P.Sample → C(ℝ≥0, ℝ × ℝ), Measurable F ∧
      IndepFun (P.phase spectral a) F P.law ∧
      ∀ᵐ ω ∂P.law, ∀ u : ℝ≥0, F ω u = noiseIncrement P a (a + u) ω := by
  obtain ⟨B, hB, hBAe⟩ := exists_brownianPathObservation hP
  let F (ω : P.Sample) : C(ℝ≥0, ℝ × ℝ) :=
    ⟨fun u => B ω (a + u) - B ω a, by fun_prop⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.mpr fun u =>
    ((ContinuousMap.measurable_eval (a + (u : ℝ))).comp hB).sub ((ContinuousMap.measurable_eval a).comp hB)
  have hEq : ∀ᵐ ω ∂P.law, ∀ u : ℝ≥0, F ω u = noiseIncrement P a (a + u) ω := by
    filter_upwards [hBAe] with ω hω u
    change B ω (a + u) - B ω a = P.noise (a + u) ω - P.noise a ω
    rw [hω, hω]
  let obs (ω : P.Sample) (u : ℝ≥0) := F ω u
  have hInd : IndepFun (P.phase spectral a) obs P.law :=
    (indepFun_phase_noiseFutureRecord hP hS spectral a).congr EventuallyEq.rfl
      (hEq.mono fun _ h => (funext h).symm)
  let m := MeasurableSpace.comap obs inferInstance
  have hObs : @Measurable P.Sample (ℝ≥0 → ℝ × ℝ) m inferInstance obs := Measurable.of_comap_le le_rfl
  have hMeas : @Measurable P.Sample C(ℝ≥0, ℝ × ℝ) m inferInstance F :=
    ContinuousMap.measurable_iff_eval.mpr fun u => (measurable_pi_apply u).comp hObs
  refine ⟨F, hF, ?_, hEq⟩
  rw [IndepFun_iff_Indep] at hInd ⊢
  exact indep_of_indep_of_le_right hInd hMeas.comap_le

end SineBetaMom

end
