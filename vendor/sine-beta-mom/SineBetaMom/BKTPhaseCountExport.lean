module

public import SineBetaMom.JacobiIntervalCountLaw
public import SineBetaMom.PhaseIntervalAngleCount
import SineBetaMom.PhaseNormalization
import SineBetaMom.ZetaPositivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace SineBetaMom

/-- Two terminal spectral evaluations are jointly independent of the
terminal angle. The evaluations are measurable in the past at time zero. -/
theorem indepFun_terminalPhasePair_terminal {P : PhaseModel} {β δ : ℝ}
    (hP : IsPhaseModel P β δ) (u v : ℝ) :
    IndepFun (fun ω => (P.phase u 0 ω, P.phase v 0 ω)) P.terminal P.law := by
  obtain ⟨_, _, hSDE, _, _, hIndep, _, _⟩ := hP
  have hPair : @Measurable _ _ (noisePast P 0) _
      (fun ω => (P.phase u 0 ω, P.phase v 0 ω)) :=
    ((hSDE u).1 0).prodMk ((hSDE v).1 0)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left hIndep.symm
    (hPair.comap_le.trans (le_iSup (fun t => noisePast P t) 0))

/-- The BKT numerical Palm count input at `β = 2 a`, with retained-rank
dilation and the half-open convention for both the spatial and angle counts. -/
theorem tendsto_integral_bktAnchoredNumericalCount {a : ℝ} (ha : 0 < a) {P : PhaseModel}
    (hP : IsPhaseModel P (2*a) a) (u v : ℚ) (huv : u < v) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ θ, F (∑ i,
      (Ioc (u : ℝ) (v : ℝ)).indicator (fun _ => (1 : ℝ)) ((N : ℝ) * θ i)) ∂jacobiLaw (2*a) a N)
      atTop (𝓝 (∫ ω, F ((∑' j : ℤ,
        (Ioc (P.phase (u : ℝ) 0 ω) (P.phase (v : ℝ) 0 ω)).indicator (fun _ => (1 : ℝ≥0∞))
          (P.terminal ω + (j : ℝ)*(2*Real.pi))).toReal) ∂P.law)) := by
  have hβ : 0 < 2*a := mul_pos (by norm_num) ha
  have hCounts := ae_pointCount_Ioc_eq_terminalAngleCount hP hβ ha.le (Rat.cast_lt.mpr huv)
  have hEq := integral_congr_ae (hCounts.mono fun _ h => congrArg (fun x : ℝ≥0∞ => F x.toReal) h)
  rw [← hEq]
  exact tendsto_integral_jacobiNumericalIntervalCount hβ ha.le hP (u : ℝ) (v : ℝ) F

/-- The same numerical count limit with an independent terminal angle
on the product space used in the BKT Palm calculation. -/
theorem tendsto_integral_bktAnchoredNumericalCount_product {a : ℝ} (ha : 0 < a) {P : PhaseModel}
    (hP : IsPhaseModel P (2*a) a) (u v : ℚ) (huv : u < v) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ θ, F (∑ i,
      (Ioc (u : ℝ) (v : ℝ)).indicator (fun _ => (1 : ℝ)) ((N : ℝ) * θ i)) ∂jacobiLaw (2*a) a N)
      atTop (𝓝 (∫ ω, F ((∑' j : ℤ,
        (Ioc (P.phase (u : ℝ) 0 ω.1) (P.phase (v : ℝ) 0 ω.1)).indicator (fun _ => (1 : ℝ≥0∞))
          (ω.2 + (j : ℝ)*(2*Real.pi))).toReal) ∂(P.law.prod (terminalLaw a)))) := by
  let : IsProbabilityMeasure P.law := hP.1
  let : IsProbabilityMeasure (terminalLaw a) := terminalLaw_isProbabilityMeasure ha.le
  let f (ω : P.Sample) := (P.phase (u : ℝ) 0 ω, P.phase (v : ℝ) 0 ω)
  have hf : Measurable f := by
    have hEval (x : ℝ) : Measurable (P.phase x 0) :=
      ((hP.2.2.1 x).1 0).mono (noisePast_le_space hP.2.1 0) le_rfl
    exact (hEval _).prodMk (hEval _)
  have hTerminal : Measurable P.terminal := hP.2.2.2.1
  have hLaw := (indepFun_terminalPhasePair_terminal hP (u : ℝ) (v : ℝ)).map_prod_eq_prod_map_map
    hf.aemeasurable hTerminal.aemeasurable
  have hProd := Measure.map_prod_map P.law (terminalLaw a) hf
    (measurable_id : Measurable (id : ℝ → ℝ))
  rw [Measure.map_id] at hProd
  rw [hP.2.2.2.2.1, hProd] at hLaw
  let G (p : (ℝ × ℝ) × ℝ) := F ((∑' j : ℤ, (Ioc p.1.1 p.1.2).indicator
    (fun _ => (1 : ℝ≥0∞)) (p.2 + (j : ℝ)*(2*Real.pi))).toReal)
  have hG : Measurable G := by
    apply F.continuous.measurable.comp
    apply Measurable.ennreal_toReal
    apply Measurable.tsum
    intro j
    have ht : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2 + (j : ℝ)*(2*Real.pi)) :=
      measurable_snd.add_const _
    have hI : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 + (j : ℝ)*(2*Real.pi) ∈ Ioc p.1.1 p.1.2} :=
      (measurableSet_lt measurable_fst.fst ht).inter (measurableSet_le ht measurable_fst.snd)
    exact Measurable.ite hI measurable_const measurable_const
  have hEq : (∫ ω, G (f ω, P.terminal ω) ∂P.law) =
      (∫ p, G (Prod.map f id p) ∂(P.law.prod (terminalLaw a))) := by
    rw [← integral_map (hf.prodMk hTerminal).aemeasurable hG.aestronglyMeasurable,
      ← integral_map (hf.prodMap measurable_id).aemeasurable hG.aestronglyMeasurable, hLaw]
  change Tendsto _ atTop (𝓝 (∫ p, G (Prod.map f id p) ∂(P.law.prod (terminalLaw a))))
  rw [← hEq]
  exact tendsto_integral_bktAnchoredNumericalCount ha hP u v huv F

end SineBetaMom

end
