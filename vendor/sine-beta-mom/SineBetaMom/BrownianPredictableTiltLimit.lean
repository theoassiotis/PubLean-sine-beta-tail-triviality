module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SineBetaMom

private theorem integral_withRealDensity {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {D : Ω → ℝ} (hD : Measurable D) (hPos : 0 ≤ᵐ[μ] D) (f : Ω → ℝ) :
    ∫ ω, f ω ∂μ.withDensity (fun ω => ENNReal.ofReal (D ω)) =
      ∫ ω, D ω * f ω ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  apply integral_congr_ae
  filter_upwards [hPos] with ω hω
  simp only [Pi.zero_apply] at hω
  rw [ENNReal.toReal_ofReal hω, smul_eq_mul]

/-- The same law under varying density changes passes to the original
probability limit of the observations when the nonnegative densities converge
in L¹. All observations are measured on the original sample space. -/
theorem hasLaw_withRealDensity_of_L1_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Measure E} [IsFiniteMeasure κ]
    {d : ℕ → Ω → ℝ} {D : Ω → ℝ}
    (hd : ∀ n, Measurable (d n)) (hD : Measurable D)
    (hdi : ∀ n, Integrable (d n) μ) (hDi : Integrable D μ)
    (hdPos : ∀ n, 0 ≤ᵐ[μ] d n) (hDPos : 0 ≤ᵐ[μ] D)
    (hL1 : Tendsto (fun n => ∫ ω, |d n ω - D ω| ∂μ) atTop (𝓝 0))
    {x : ℕ → Ω → E} {X : Ω → E} (hx : ∀ n, Measurable (x n))
    (hLaw : ∀ n, HasLaw (x n) κ (μ.withDensity (fun ω => ENNReal.ofReal (d n ω))))
    (hObs : TendstoInMeasure μ x atTop X) :
    HasLaw X κ (μ.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let tiltedLaw := μ.withDensity (fun ω => ENNReal.ofReal (D ω))
  let : IsFiniteMeasure tiltedLaw :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal hDPos).mp hDi.hasFiniteIntegral).ne
  have hX : AEMeasurable X tiltedLaw :=
    (hObs.aemeasurable (fun n => (hx n).aemeasurable)).mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨hX, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  obtain ⟨r, hr, hR⟩ := hObs.exists_seq_tendsto_ae
  let g (n : ℕ) (ω : Ω) := f (x (r n) ω)
  have hgM (n : ℕ) : Measurable (g n) := f.continuous.measurable.comp (hx (r n))
  have hgB (n : ℕ) : ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ ‖f‖ :=
    Eventually.of_forall fun ω => f.norm_coe_le_norm (x (r n) ω)
  have hIntD (n : ℕ) : Integrable (fun ω => D ω * g n ω) μ :=
    hDi.mul_bdd (hgM n).aestronglyMeasurable (hgB n)
  have hIntd (n : ℕ) : Integrable (fun ω => d (r n) ω * g n ω) μ :=
    (hdi (r n)).mul_bdd (hgM n).aestronglyMeasurable (hgB n)
  have hApprox : Tendsto (fun n => ∫ ω, D ω * g n ω ∂μ) atTop
      (𝓝 (∫ ω, D ω * f (X ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |D ω| * ‖f‖)
    · exact fun n => ((hD.mul (hgM n)).aestronglyMeasurable)
    · exact hDi.abs.mul_const _
    · intro n
      filter_upwards [hgB n] with ω hω
      rw [norm_mul, Real.norm_eq_abs (D ω)]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    · filter_upwards [hR] with ω hω
      exact (f.continuous.tendsto _ |>.comp hω).const_mul _
  have hError (n : ℕ) :
      |(∫ ω, d (r n) ω * g n ω ∂μ) - (∫ ω, D ω * g n ω ∂μ)| ≤
        (∫ ω, |d (r n) ω - D ω| ∂μ) * ‖f‖ := by
    rw [← integral_sub (hIntd n) (hIntD n), ← integral_mul_const]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono
      ((hIntd n).sub (hIntD n)).abs
      (((hdi (r n)).sub hDi).abs.mul_const _)
    intro ω
    change |d (r n) ω * g n ω - D ω * g n ω| ≤ |d (r n) ω - D ω| * ‖f‖
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)
  have hErrT : Tendsto (fun n => (∫ ω, d (r n) ω * g n ω ∂μ) -
      (∫ ω, D ω * g n ω ∂μ)) atTop (𝓝 0) := by
    have hBound := ((hL1.comp hr.tendsto_atTop).mul_const ‖f‖)
    rw [zero_mul] at hBound
    exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs, Function.comp_def] using hError n) hBound
  have hT : Tendsto (fun n => ∫ ω, d (r n) ω * g n ω ∂μ) atTop
      (𝓝 (∫ ω, D ω * f (X ω) ∂μ)) := by
    simpa only [sub_add_cancel, zero_add] using hErrT.add hApprox
  have hConst (n : ℕ) : (∫ ω, d (r n) ω * g n ω ∂μ) = ∫ z, f z ∂κ := by
    rw [← integral_withRealDensity (hd (r n)) (hdPos (r n))]
    rw [← (hLaw (r n)).map_eq,
      integral_map (hLaw (r n)).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hEquality : (∫ ω, D ω * f (X ω) ∂μ) = ∫ z, f z ∂κ := by
    exact tendsto_nhds_unique hT (by simpa only [hConst] using
      (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := ∫ z, f z ∂κ)))
  rw [integral_map hX f.continuous.measurable.aestronglyMeasurable,
    integral_withRealDensity hD hDPos]
  exact hEquality

end SineBetaMom

end
