module

public import SineBetaTailTriviality.CoreLinearity
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Campbell measure retaining the marked particle and its full configuration. -/
noncomputable def markedCountingMeasure (P : PointProcess) : Measure (Configuration × ℝ) :=
  (P : Measure Configuration) ⊗ₘ countingKernel

/-- The core particle gradient has a square-integrable representative in the
marked counting measure. -/
theorem CoreFunction.memLp_markedGradient {P : PointProcess} (F : CoreFunction P) :
    MemLp (fun z : Configuration × ℝ => particleGradient F.toFun z.1 z.2)
      2 (markedCountingMeasure P) := by
  let g := fun z : Configuration × ℝ => particleGradient F.toFun z.1 z.2
  have hm : Measurable g := F.smoothLocal.measurable_particleGradient
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  change (∫⁻ z, ‖g z ^ 2‖ₑ ∂markedCountingMeasure P) < ⊤
  have hNorm (z : Configuration × ℝ) : ‖g z ^ 2‖ₑ = ENNReal.ofReal (g z ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg (g z))]
  simp_rw [hNorm]
  unfold markedCountingMeasure
  rw [Measure.lintegral_compProd (hm.pow_const 2).ennreal_ofReal]
  change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal ((particleGradient F.toFun γ x) ^ 2)
    ∂γ.measure ∂(P : Measure Configuration)) < ⊤
  have hEnergy := particleEnergy_integral_eq_two_preEnergy P F.toFun
  simp only [sq_abs] at hEnergy
  rw [hEnergy]
  exact ENNReal.mul_lt_top (by norm_num) F.finiteEnergy

/-- The gradient represented as an actual L² element. -/
noncomputable def CoreFunction.markedGradient {P : PointProcess} (F : CoreFunction P) :
    Lp ℝ 2 (markedCountingMeasure P) :=
  F.memLp_markedGradient.toLp (fun z => particleGradient F.toFun z.1 z.2)

theorem particleGradient_sub_of_smoothLocal {F G : Configuration → ℝ}
    (hF : SmoothLocal F) (hG : SmoothLocal G) (γ : Configuration) (x : ℝ) :
    particleGradient (fun ζ => F ζ - G ζ) γ x = particleGradient F γ x - particleGradient G γ x := by
  unfold particleGradient
  exact ((hF.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt.sub
    (hG.differentiableAt_add_singletonTuple (removeParticle γ x) x).hasDerivAt).deriv

/-- The form distance is the marked gradient distance, including the factor two. -/
theorem CoreFunction.edist_markedGradient_sq {P : PointProcess} (F G : CoreFunction P) :
    edist F.markedGradient G.markedGradient ^ 2 =
      2 * preEnergy P (fun γ => F.toFun γ - G.toFun γ) := by
  let f := fun z : Configuration × ℝ => particleGradient F.toFun z.1 z.2
  let g := fun z : Configuration × ℝ => particleGradient G.toFun z.1 z.2
  rw [← lintegral_sq_sub_eq_edist_sq]
  have hfg : (∫⁻ z, ENNReal.ofReal (|F.markedGradient z - G.markedGradient z| ^ 2)
      ∂markedCountingMeasure P) =
      ∫⁻ z, ENNReal.ofReal (|f z - g z| ^ 2) ∂markedCountingMeasure P := by
    apply lintegral_congr_ae
    filter_upwards [F.memLp_markedGradient.coeFn_toLp, G.memLp_markedGradient.coeFn_toLp] with z hF hG
    change F.markedGradient z = f z at hF
    change G.markedGradient z = g z at hG
    rw [hF, hG]
  rw [hfg, markedCountingMeasure, Measure.lintegral_compProd]
  · change (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient F.toFun γ x - particleGradient G.toFun γ x| ^ 2)
        ∂γ.measure ∂(P : Measure Configuration)) = _
    simp_rw [← particleGradient_sub_of_smoothLocal F.smoothLocal G.smoothLocal]
    exact particleEnergy_integral_eq_two_preEnergy P _
  · have hf : Measurable f := F.smoothLocal.measurable_particleGradient
    have hg : Measurable g := G.smoothLocal.measurable_particleGradient
    exact ((continuous_abs.measurable.comp (hf.sub hg)).pow_const 2).ennreal_ofReal

/-- A core sequence Cauchy for the form has a limit in marked gradient L². -/
theorem exists_markedGradient_tendsto_of_energy_cauchy {P : PointProcess}
    (F : ℕ → CoreFunction P)
    (hCauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ k : ℕ, ∀ m n : ℕ, k ≤ m → k ≤ n →
      preEnergy P ((F m).toFun - (F n).toFun) < ε) :
    ∃ v : Lp ℝ 2 (markedCountingMeasure P),
      Tendsto (fun n => (F n).markedGradient) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply EMetric.cauchySeq_iff.2
  intro ε hε
  have hε₂ : 0 < ε ^ 2 / 2 := ENNReal.div_pos (pow_ne_zero _ hε.ne') (by norm_num)
  obtain ⟨k, hk⟩ := hCauchy (ε ^ 2 / 2) hε₂
  refine ⟨k, fun m hm n hn => ?_⟩
  by_contra h
  have hPow := pow_le_pow_left' (le_of_not_gt h) 2
  rw [CoreFunction.edist_markedGradient_sq] at hPow
  have h := hk m n hm hn
  have hLT : 2 * preEnergy P ((F m).toFun - (F n).toFun) < ε ^ 2 := by
    calc
      _ < 2 * (ε ^ 2 / 2) := by
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left (a := 2) (by norm_num) (by norm_num) h
      _ = _ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  exact not_le.mpr hLT hPow

end SineBetaTailTriviality

end
