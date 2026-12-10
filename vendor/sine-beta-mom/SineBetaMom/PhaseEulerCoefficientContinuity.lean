module

public import SineBetaMom.PhaseEulerPathConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set

namespace SineBetaMom

/-- Squared Euclidean distance between two pairs of phase noise coefficients. -/
noncomputable def phaseCoefficientsSqDist (x y : ℝ) : ℝ :=
  (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2

@[simp] theorem phaseCoefficientsSqDist_self (x : ℝ) : phaseCoefficientsSqDist x x = 0 := by
  simp [phaseCoefficientsSqDist]

theorem phaseCoefficientsSqDist_nonneg (x y : ℝ) : 0 ≤ phaseCoefficientsSqDist x y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem phaseCoefficientsSqDist_le_eight (x y : ℝ) : phaseCoefficientsSqDist x y ≤ 8 := by
  have hCos : |Real.cos x - Real.cos y| ≤ 2 := (abs_sub _ _).trans (by
    linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
  have hSin : |Real.sin x - Real.sin y| ≤ 2 := (abs_sub _ _).trans (by
    linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y])
  have hc := sq_le_sq.mpr (hCos.trans (le_abs_self (2 : ℝ)))
  have hs := sq_le_sq.mpr (hSin.trans (le_abs_self (2 : ℝ)))
  unfold phaseCoefficientsSqDist
  linarith only [hc, hs]

theorem phaseCoefficientsSqDist_le_two_sq (x y : ℝ) :
    phaseCoefficientsSqDist x y ≤ 2 * (x-y)^2 := by
  have hC := sq_le_sq.mpr (Real.abs_cos_sub_cos_le x y)
  have hS := sq_le_sq.mpr (Real.abs_sin_sub_sin_le x y)
  unfold phaseCoefficientsSqDist
  linarith only [hC, hS]

theorem phaseCoefficientsSqDist_triangle (x y z : ℝ) :
    phaseCoefficientsSqDist x z ≤ 2 * (phaseCoefficientsSqDist x y + phaseCoefficientsSqDist y z) := by
  unfold phaseCoefficientsSqDist
  nlinarith only [sq_nonneg (Real.cos x - Real.cos y - (Real.cos y - Real.cos z)),
    sq_nonneg (Real.sin x - Real.sin y - (Real.sin y - Real.sin z))]

theorem integrable_phaseCoefficientsSqDist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) :
    Integrable (fun ω => phaseCoefficientsSqDist (U ω) (V ω)) μ := by
  have hC := (memLp_bounded_cos (μ := μ) hU).sub (memLp_bounded_cos hV)
  have hS := (memLp_bounded_sin (μ := μ) hU).sub (memLp_bounded_sin hV)
  exact hC.integrable_sq.add hS.integrable_sq

theorem integral_phaseCoefficientsSqDist_triangle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U V W : Ω → ℝ} (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    (∫ ω, phaseCoefficientsSqDist (U ω) (W ω) ∂μ) ≤ 2 *
      ((∫ ω, phaseCoefficientsSqDist (U ω) (V ω) ∂μ) +
        (∫ ω, phaseCoefficientsSqDist (V ω) (W ω) ∂μ)) := by
  have hUV := integrable_phaseCoefficientsSqDist (μ := μ) hU hV
  have hVW := integrable_phaseCoefficientsSqDist (μ := μ) hV hW
  calc
    _ ≤ ∫ ω, 2 * (phaseCoefficientsSqDist (U ω) (V ω) + phaseCoefficientsSqDist (V ω) (W ω)) ∂μ :=
      integral_mono (integrable_phaseCoefficientsSqDist hU hW) ((hUV.add hVW).const_mul 2)
        (fun ω => phaseCoefficientsSqDist_triangle (U ω) (V ω) (W ω))
    _ = _ := by
      rw [integral_const_mul, show (∫ ω, phaseCoefficientsSqDist (U ω) (V ω) +
        phaseCoefficientsSqDist (V ω) (W ω) ∂μ) = _ from integral_add hUV hVW]

/-- On the compact finite time interval, the phase noise coefficients
are uniformly continuous in mean square. -/
theorem phaseEulerUniformLimit_coefficients_uniform_mean {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {ε : ℝ} (hε : 0 < ε) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s-t| < κ →
      (∫ ω, phaseCoefficientsSqDist (X s ω) (X t ω) ∂P.law) ≤ ε := by
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  let c (t : ℝ) := max a (min t b)
  have hc (t : ℝ) : c t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hceq (t : ℝ) (ht : t ∈ Icc a b) : c t = t := by
    dsimp only [c]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hccont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  let M (v : ℝ × ℝ) (ω : P.Sample) := phaseCoefficientsSqDist (X (c v.1) ω) (X (c v.2) ω)
  have hX (t : ℝ) : Measurable (X (c t)) :=
    (measurable_phaseEulerUniformLimit_past hab.le hx₀ (hc t).1).mono (noisePast_le_space hNoise _) le_rfl
  have hM : Continuous (fun v => ∫ ω, M v ω ∂P.law) := by
    apply continuous_of_dominated (bound := fun _ => 8)
    · intro v
      exact (integrable_phaseCoefficientsSqDist (μ := P.law) (hX v.1) (hX v.2)).aestronglyMeasurable
    · intro v
      exact Eventually.of_forall fun ω => by
        change ‖M v ω‖ ≤ 8
        rw [Real.norm_eq_abs, abs_of_nonneg (phaseCoefficientsSqDist_nonneg _ _)]
        exact phaseCoefficientsSqDist_le_eight _ _
    · exact integrable_const _
    · filter_upwards [ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx₀] with ω hω
      have h := hω.comp (hccont.continuousOn (s := univ)) (fun t _ => hc t)
      have hC : Continuous ((fun t => X t ω) ∘ c) := continuousOn_univ.mp h
      have hLeft : Continuous (fun v : ℝ × ℝ => X (c v.1) ω) := hC.comp continuous_fst
      have hRight : Continuous (fun v : ℝ × ℝ => X (c v.2) ω) := hC.comp continuous_snd
      unfold M phaseCoefficientsSqDist
      exact (((Real.continuous_cos.comp hLeft).sub (Real.continuous_cos.comp hRight)).pow 2).add
        (((Real.continuous_sin.comp hLeft).sub (Real.continuous_sin.comp hRight)).pow 2)
  have hU : UniformContinuousOn (fun v => ∫ ω, M v ω ∂P.law) (Icc a b ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hM.continuousOn
  obtain ⟨κ,hκ,hMod⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨κ,hκ,fun s hs t ht hst => ?_⟩
  have hDst : dist (s,t) (s,s) < κ := by
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq, abs_sub_comm]
    exact hst
  have h := hMod (s,t) ⟨hs,ht⟩ (s,s) ⟨hs,hs⟩ hDst
  have h0 : (∫ ω, M (s,s) ω ∂P.law) = 0 := by simp [M]
  rw [Real.dist_eq, h0, sub_zero] at h
  have hEq : (∫ ω, M (s,t) ω ∂P.law) = ∫ ω, phaseCoefficientsSqDist (X s ω) (X t ω) ∂P.law := by
    simp only [M, hceq s hs, hceq t ht]
  exact hEq ▸ (le_abs_self _).trans h.le

end SineBetaMom

end
