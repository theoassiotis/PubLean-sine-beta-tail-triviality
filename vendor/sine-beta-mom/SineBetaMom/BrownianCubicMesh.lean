module

public import SineBetaMom.BrownianQuadraticMesh
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace SineBetaMom

private theorem integrable_gaussianPlane_norm_cube :
    Integrable (fun z : ℝ × ℝ => ‖z‖^3) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hReal : Integrable (fun z : ℝ => ‖z‖^3) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_pow (p := 3) (by norm_num)
  have hSum := (hReal.comp_fst (gaussianReal 0 1)).add (hReal.comp_snd (gaussianReal 0 1))
  refine hSum.mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
  intro z
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^3), Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

/-- The absolute cubic increment has an integrable, exact Gaussian scaling. -/
theorem brownianNoise_cubicIncrement_integrable_and_mean {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) :
    let f (ω : P.Sample) := ‖noiseIncrement P a b ω‖^3
    Integrable f P.law ∧
      (∫ ω, f ω ∂P.law) = ((b-a) * Real.sqrt (b-a)) *
        (∫ z : ℝ × ℝ, ‖z‖^3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let v := Real.toNNReal (b-a)
  let G := gaussianReal 0 v
  let S := gaussianReal 0 1
  let r := Real.sqrt (b-a)
  let Q (z : ℝ × ℝ) := ‖z‖^3
  have hr : r^2 = b-a := Real.sq_sqrt (sub_nonneg.mpr hab)
  have hv : NNReal.mk (r^2) (sq_nonneg r) = v :=
    NNReal.eq (hr.trans (Real.coe_toNNReal _ (sub_nonneg.mpr hab)).symm)
  have hR : MeasurePreserving (fun z : ℝ => r*z) S G := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, hv]
  have hMap := hR.prod hR
  have hScale (z : ℝ × ℝ) : Q (r*z.1, r*z.2) = ((b-a)*r) * Q z := by
    change ‖r • z‖^3 = ((b-a)*r) * ‖z‖^3
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_succ r 2, hr]
  have hQm : Measurable Q := by dsimp [Q]; fun_prop
  have hQ : Integrable Q (G.prod G) := by
    rw [← hMap.map_eq, integrable_map_measure hQm.aestronglyMeasurable hMap.measurable.aemeasurable]
    change Integrable (fun z : ℝ × ℝ => Q (r*z.1,r*z.2)) (S.prod S)
    simp_rw [hScale]
    exact integrable_gaussianPlane_norm_cube.const_mul _
  have hInc := noiseIncrement_hasLaw hP hab
  refine ⟨(integrable_map_measure hQm.aestronglyMeasurable hInc.aemeasurable).mp
    (hInc.map_eq.symm ▸ hQ), ?_⟩
  calc
    (∫ ω, Q (noiseIncrement P a b ω) ∂P.law) = ∫ z, Q z ∂G.prod G :=
      hInc.integral_comp hQm.aestronglyMeasurable
    _ = ∫ z : ℝ × ℝ, Q (r*z.1,r*z.2) ∂S.prod S := by
      rw [← hMap.map_eq, integral_map hMap.measurable.aemeasurable hQm.aestronglyMeasurable]
      rfl
    _ = _ := by simp_rw [hScale, integral_const_mul, Q, S, r]

/-- Cubic Taylor remainders controlled by the absolute Brownian increments
vanish in mean on the uniform grids used for the path equations. -/
theorem tendsto_integral_brownianNoise_uniform_cube {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ ω, ∑ j ∈ Finset.range n,
      ‖noiseIncrement P (phaseEulerUniformGrid a b n j)
        (phaseEulerUniformGrid a b n (j+1)) ω‖^3 ∂P.law) atTop (𝓝 0) := by
  let K := ∫ z : ℝ × ℝ, ‖z‖^3 ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
  have hLimit : Tendsto (fun n : ℕ => Real.sqrt ((b-a)/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (b-a))
  have hScaled : Tendsto (fun n : ℕ => ((b-a)*K) * Real.sqrt ((b-a)/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul ((b-a)*K)
  apply hScaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let t := phaseEulerUniformGrid a b n
  have hMon := monotone_phaseEulerUniformGrid hab n
  have hMom (j : ℕ) := brownianNoise_cubicIncrement_integrable_and_mean hP (hMon (Nat.le_succ j))
  change ((b-a)*K) * Real.sqrt ((b-a)/(n : ℝ)) =
    ∫ ω, ∑ j ∈ Finset.range n, ‖noiseIncrement P (t j) (t (j+1)) ω‖^3 ∂P.law
  rw [integral_finsetSum _ (fun j _ => (hMom j).1)]
  have hCell (j : ℕ) : (∫ ω, ‖noiseIncrement P (t j) (t (j+1)) ω‖^3 ∂P.law) =
      ((b-a)/(n : ℝ)) * Real.sqrt ((b-a)/(n : ℝ)) * K := by
    simpa only [t, phaseEulerUniformGrid_step, K] using (hMom j).2
  rw [show (∑ j ∈ Finset.range n, ∫ ω, ‖noiseIncrement P (t j) (t (j+1)) ω‖^3 ∂P.law) =
      ∑ _j ∈ Finset.range n, ((b-a)/(n : ℝ)) * Real.sqrt ((b-a)/(n : ℝ)) * K from
    Finset.sum_congr rfl fun j _ => hCell j]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change (b-a)*K * Real.sqrt ((b-a)/(n : ℝ)) =
    (n : ℝ) * (((b-a)/(n : ℝ)) * Real.sqrt ((b-a)/(n : ℝ)) * K)
  field_simp

theorem tendstoInMeasure_brownianNoise_uniform_cube {P : PhaseModel} (hP : IsBrownianNoise P)
    {a b : ℝ} (hab : a ≤ b) :
    TendstoInMeasure P.law (fun n ω => ∑ j ∈ Finset.range n,
      ‖noiseIncrement P (phaseEulerUniformGrid a b n j)
        (phaseEulerUniformGrid a b n (j+1)) ω‖^3) atTop (fun _ => 0) := by
  let f (n : ℕ) (ω : P.Sample) := ∑ j ∈ Finset.range n,
    ‖noiseIncrement P (phaseEulerUniformGrid a b n j)
      (phaseEulerUniformGrid a b n (j+1)) ω‖^3
  have hfi (n : ℕ) : Integrable (f n) P.law :=
    integrable_finsetSum _ fun j _ => (brownianNoise_cubicIncrement_integrable_and_mean hP
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j))).1
  have hf0 (n : ℕ) (ω : P.Sample) : 0 ≤ f n ω :=
    Finset.sum_nonneg fun _ _ => by positivity
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num)
  change Tendsto (fun n => eLpNorm (f n - fun _ => 0) 1 P.law) atTop (𝓝 0)
  have hNorm (n : ℕ) : eLpNorm (f n - fun _ => 0) 1 P.law =
      ENNReal.ofReal (∫ ω, f n ω ∂P.law) := by
    rw [show (fun _ : P.Sample => (0 : ℝ)) = 0 from rfl, sub_zero,
      eLpNorm_one_eq_lintegral_enorm (hfi n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hfi n)]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => Real.norm_of_nonneg (hf0 n ω))
  simp_rw [hNorm]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_integral_brownianNoise_uniform_cube hP hab))

end SineBetaMom

end
