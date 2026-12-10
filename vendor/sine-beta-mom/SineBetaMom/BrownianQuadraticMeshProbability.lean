module

public import SineBetaMom.BrownianQuadraticMesh
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

private theorem tendstoInMeasure_zero_of_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} (hI : ∀ n, Integrable (fun ω => (f n ω)^2) μ)
    (hL : Tendsto (fun n => ∫ ω, (f n ω)^2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  simp only [sub_zero, Real.norm_eq_abs]
  intro ε hε
  have hs : 0 < ε^2 := by positivity
  have hlim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, (f n ω)^2 ∂μ)/ε^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL.div_const (ε^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) ?_
  intro n
  have hM := meas_ge_le_lintegral_div (μ := μ)
    ((hI n).aemeasurable.ennreal_ofReal) (ε := ENNReal.ofReal (ε^2))
    (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_div_of_pos hs] at hM
  exact (measure_mono (t := {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((f n ω)^2)})
    (fun ω hω => ENNReal.ofReal_le_ofReal (by
      rw [← sq_abs (f n ω)]
      exact pow_le_pow_left₀ hε.le hω 2))).trans hM

/-- Centered quadratic variation terms with uniformly bounded raw-past
coefficients vanish in probability on the uniform phase grids. -/
theorem tendstoInMeasure_brownianQuadraticMesh_uniform {P : PhaseModel}
    (hP : IsBrownianNoise P) {a b : ℝ} (hab : a ≤ b)
    (F : ℕ → Fin 3 → ℕ → P.Sample → ℝ)
    (hF : ∀ n i j, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n j)) _
      (F n i j)) {M : ℝ} (hB : ∀ n i j, ∀ᵐ ω ∂P.law, ‖F n i j ω‖ ≤ M) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n, ∑ i : Fin 3,
      F n i j ω * brownianQuadraticFeature i ((b-a)/(n : ℝ))
        (noiseIncrement P (phaseEulerUniformGrid a b n j)
          (phaseEulerUniformGrid a b n (j+1)) ω)) atTop (fun _ => 0) := by
  let : IsProbabilityMeasure P.law :=
    (noiseIncrement_hasLaw hP (show (0 : ℝ) ≤ 0 by rfl)).isProbabilityMeasure
  apply tendstoInMeasure_zero_of_integral_sq _ (tendsto_integral_brownianQuadraticMesh_uniform_sq hP hab F hF hB)
  intro n
  let τ := phaseEulerUniformGrid a b n
  let X (i : Fin 3) (ω : P.Sample) := ∑ j ∈ Finset.range n, F n i j ω *
    brownianQuadraticFeature i (τ (j+1)-τ j) (noiseIncrement P (τ j) (τ (j+1)) ω)
  have hX (i : Fin 3) : MemLp (X i) 2 P.law :=
    (brownianQuadraticMesh_memLp_and_integral_sq hP τ (monotone_phaseEulerUniformGrid hab n)
      n i (F n i) (hF n i) (fun j => MemLp.of_bound
        (((hF n i j).mono (noisePast_le_space hP _) le_rfl).aestronglyMeasurable)
        M (hB n i j))).1
  have hL : MemLp (fun ω => ∑ i : Fin 3, X i ω) 2 P.law := memLp_finsetSum _ (fun i _ => hX i)
  have hEq (ω : P.Sample) : (∑ i : Fin 3, X i ω) =
      ∑ j ∈ Finset.range n, ∑ i : Fin 3, F n i j ω *
        brownianQuadraticFeature i ((b-a)/(n : ℝ)) (noiseIncrement P (τ j) (τ (j+1)) ω) := by
    unfold X
    rw [Finset.sum_comm]
    simp only [τ, phaseEulerUniformGrid_step]
  simpa only [hEq] using hL.integrable_sq

end SineBetaMom

end
