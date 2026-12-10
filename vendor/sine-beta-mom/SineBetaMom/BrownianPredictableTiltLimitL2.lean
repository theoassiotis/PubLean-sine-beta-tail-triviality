module

public import SineBetaMom.BrownianPredictableTiltLimit
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The square-root form of the real L² norm used to pass a finite
exponential-tilt second-moment estimate to the limit theorem. -/
theorem eLpNorm_two_eq_lintegral_real_sq_rpow
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ ω, ENNReal.ofReal ((f ω)^2) ∂μ) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hf, eLpNorm'_eq_lintegral_enorm]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro ω
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

/-- A uniform L² bound on the nonnegative densities, together with
convergence in the original probability, supplies the L¹ hypothesis of
the law limit under changing densities. -/
theorem hasLaw_withRealDensity_of_L2Bound_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Measure E} [IsFiniteMeasure κ]
    {d : ℕ → Ω → ℝ} {D : Ω → ℝ}
    (hd : ∀ n, Measurable (d n)) (hD : Measurable D)
    (hdPos : ∀ n, 0 ≤ᵐ[μ] d n) (hDPos : 0 ≤ᵐ[μ] D)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h2 : ∀ n, eLpNorm (d n) 2 μ ≤ C)
    (hDen : TendstoInMeasure μ d atTop D)
    {x : ℕ → Ω → E} {X : Ω → E} (hx : ∀ n, Measurable (x n))
    (hLaw : ∀ n, HasLaw (x n) κ (μ.withDensity (fun ω => ENNReal.ofReal (d n ω))))
    (hObs : TendstoInMeasure μ x atTop X) :
    HasLaw X κ (μ.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  have hdi (n : ℕ) : MemLp (d n) 2 μ :=
    memLp_iff.mpr ((h2 n).trans_lt (lt_top_iff_ne_top.mpr hC))
  have hDb : eLpNorm D 2 μ ≤ C := eLpNorm_le_of_tendstoInMeasure
    (Eventually.of_forall h2) hDen (fun n => (hd n).aestronglyMeasurable)
  have hDi : MemLp D 2 μ :=
    memLp_iff.mpr (hDb.trans_lt (lt_top_iff_ne_top.mpr hC))
  have hUI : UnifIntegrable d 1 μ := by
    unfold UnifIntegrable
    have hBounds (ε : ℝ≥0∞) :
        (⨆ (i : ℕ) (s : Set Ω) (_ : μ s ≤ ε), eLpNorm (d i) 1 (μ.restrict s)) ≤
        C * ε ^ (1/2 : ℝ) := by
      refine iSup_le (fun i => iSup_le (fun s => iSup_le fun hs => ?_))
      have hCmp : eLpNorm (d i) 1 (μ.restrict s) ≤
          eLpNorm (d i) 2 (μ.restrict s) * (μ s)^(1/2 : ℝ) := by
        convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := μ.restrict s)
          (f := d i) (p := 1) (q := 2) (by norm_num) (by norm_num) using 1
        norm_num [Measure.restrict_apply_univ]
      have hNorm : eLpNorm (d i) 2 (μ.restrict s) ≤ C :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h2 i)
      exact hCmp.trans ((mul_le_mul_left hNorm _).trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow hs (by norm_num)) _))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (by norm_num : (0:ℝ) < 1/2))
      (fun _ => bot_le) hBounds
  have hD1 : MemLp D 1 μ := hDi.mono_exponent (by norm_num)
  have hd1 (n : ℕ) : MemLp (d n) 1 μ := (hdi n).mono_exponent (by norm_num)
  have hL1 := tendsto_Lp_finite_of_tendstoInMeasure (p := 1) (by norm_num) (by simp)
    (fun n => (hd n).aestronglyMeasurable) hD1 hUI hDen
  have hReal : Tendsto (fun n => (eLpNorm (d n - D) 1 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
  have hEq (n : ℕ) : (eLpNorm (d n - D) 1 μ).toReal = ∫ ω, |d n ω - D ω| ∂μ := by
    have hm : AEStronglyMeasurable (d n - D) μ := ((hd n).sub hD).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hm, ← integral_norm_eq_lintegral_enorm hm]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  simp_rw [hEq] at hReal
  exact hasLaw_withRealDensity_of_L1_tendstoInMeasure hd hD
    (fun n => (memLp_one_iff_integrable.mp (hd1 n))) (memLp_one_iff_integrable.mp hD1)
    hdPos hDPos hReal hx hLaw hObs

end SineBetaMom

end
