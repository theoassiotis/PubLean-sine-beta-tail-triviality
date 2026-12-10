module

public import SineBetaMom.BrownianPredictableTiltLimitL2
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Pseudo.Pi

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

/-- Limits of observations under varying densities can be identified by a
second sequence with the same laws on the original probability space. -/
theorem hasLaw_withRealDensity_eq_limit_reference_of_L1
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ → Ω → ℝ} {D : Ω → ℝ}
    (hd : ∀ n, Measurable (d n)) (hD : Measurable D)
    (hdi : ∀ n, Integrable (d n) μ) (hDi : Integrable D μ)
    (hdPos : ∀ n, 0 ≤ᵐ[μ] d n) (hDPos : 0 ≤ᵐ[μ] D)
    (hL1 : Tendsto (fun n => ∫ ω, |d n ω - D ω| ∂μ) atTop (𝓝 0))
    {x y : ℕ → Ω → E} {X Y : Ω → E}
    (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (hLaw : ∀ n, HasLaw (x n) (μ.map (y n))
      (μ.withDensity (fun ω => ENNReal.ofReal (d n ω))))
    (hObs : ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 (X ω)))
    (hRef : ∀ᵐ ω ∂μ, Tendsto (fun n => y n ω) atTop (𝓝 (Y ω))) :
    HasLaw X (μ.map Y) (μ.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let tiltedLaw := μ.withDensity (fun ω => ENNReal.ofReal (D ω))
  let : IsFiniteMeasure tiltedLaw :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal hDPos).mp hDi.hasFiniteIntegral).ne
  have hX : AEMeasurable X tiltedLaw :=
    (aemeasurable_of_tendsto_metrizable_ae' (fun n => (hx n).aemeasurable) hObs).mono_ac (withDensity_absolutelyContinuous _ _)
  have hY : AEMeasurable Y μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hy n).aemeasurable) hRef
  refine ⟨hX, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  let g (n : ℕ) (ω : Ω) := f (x n ω)
  have hgM (n : ℕ) : Measurable (g n) := f.continuous.measurable.comp (hx n)
  have hgB (n : ℕ) : ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ ‖f‖ :=
    Eventually.of_forall fun ω => f.norm_coe_le_norm (x n ω)
  have hIntD (n : ℕ) : Integrable (fun ω => D ω * g n ω) μ :=
    hDi.mul_bdd (hgM n).aestronglyMeasurable (hgB n)
  have hIntd (n : ℕ) : Integrable (fun ω => d n ω * g n ω) μ :=
    (hdi n).mul_bdd (hgM n).aestronglyMeasurable (hgB n)
  have hApprox : Tendsto (fun n => ∫ ω, D ω * g n ω ∂μ) atTop
      (𝓝 (∫ ω, D ω * f (X ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => |D ω| * ‖f‖)
    · exact fun n => ((hD.mul (hgM n)).aestronglyMeasurable)
    · exact hDi.abs.mul_const _
    · intro n
      filter_upwards [hgB n] with ω hω
      rw [norm_mul, Real.norm_eq_abs (D ω)]
      exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    · filter_upwards [hObs] with ω hω
      exact (f.continuous.tendsto _ |>.comp hω).const_mul _
  have hError (n : ℕ) :
      |(∫ ω, d n ω * g n ω ∂μ) - (∫ ω, D ω * g n ω ∂μ)| ≤
        (∫ ω, |d n ω - D ω| ∂μ) * ‖f‖ := by
    rw [← integral_sub (hIntd n) (hIntD n), ← integral_mul_const]
    apply (abs_integral_le_integral_abs).trans
    apply integral_mono
      ((hIntd n).sub (hIntD n)).abs
      (((hdi n).sub hDi).abs.mul_const _)
    intro ω
    change |d n ω * g n ω - D ω * g n ω| ≤ |d n ω - D ω| * ‖f‖
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)
  have hErrT : Tendsto (fun n => (∫ ω, d n ω * g n ω ∂μ) -
      (∫ ω, D ω * g n ω ∂μ)) atTop (𝓝 0) := by
    have hBound := (hL1.mul_const ‖f‖)
    rw [zero_mul] at hBound
    exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs, Function.comp_def] using hError n) hBound
  have hT : Tendsto (fun n => ∫ ω, d n ω * g n ω ∂μ) atTop
      (𝓝 (∫ ω, D ω * f (X ω) ∂μ)) := by
    simpa only [sub_add_cancel, zero_add] using hErrT.add hApprox
  have hRefT : Tendsto (fun n => ∫ ω, f (y n ω) ∂μ) atTop (𝓝 (∫ ω, f (Y ω) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · exact fun n => (f.continuous.measurable.comp (hy n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm (y n ω)
    · filter_upwards [hRef] with ω hω
      exact (f.continuous.tendsto _).comp hω
  have hMatch (n : ℕ) : (∫ ω, d n ω * g n ω ∂μ) = ∫ ω, f (y n ω) ∂μ := by
    rw [← integral_withRealDensity (hd n) (hdPos n)]
    rw [← integral_map (hLaw n).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      (hLaw n).map_eq, integral_map (hy n).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rw [integral_map hX f.continuous.measurable.aestronglyMeasurable,
    integral_withRealDensity hD hDPos,
    integral_map hY f.continuous.measurable.aestronglyMeasurable]
  exact tendsto_nhds_unique hT (by simpa only [hMatch] using hRefT)

/-- A common L² bound on the density changes suffices for the varying-law
limit when the densities converge in the original probability. -/
theorem hasLaw_withRealDensity_eq_limit_reference_of_L2
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ → Ω → ℝ} {D : Ω → ℝ}
    (hd : ∀ n, Measurable (d n)) (hD : Measurable D)
    (hdPos : ∀ n, 0 ≤ᵐ[μ] d n) (hDPos : 0 ≤ᵐ[μ] D)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h2 : ∀ n, eLpNorm (d n) 2 μ ≤ C)
    (hDen : TendstoInMeasure μ d atTop D)
    {x y : ℕ → Ω → E} {X Y : Ω → E}
    (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (hLaw : ∀ n, HasLaw (x n) (μ.map (y n))
      (μ.withDensity (fun ω => ENNReal.ofReal (d n ω))))
    (hObs : ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 (X ω)))
    (hRef : ∀ᵐ ω ∂μ, Tendsto (fun n => y n ω) atTop (𝓝 (Y ω))) :
    HasLaw X (μ.map Y) (μ.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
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
  exact hasLaw_withRealDensity_eq_limit_reference_of_L1 hd hD
    (fun n => (memLp_one_iff_integrable.mp (hd1 n))) (memLp_one_iff_integrable.mp hD1)
    hdPos hDPos hReal hx hy hLaw hObs hRef

theorem hasLaw_withRealDensity_eq_limit_reference_of_L2_tendstoInMeasure
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ → Ω → ℝ} {D : Ω → ℝ}
    (hd : ∀ n, Measurable (d n)) (hD : Measurable D)
    (hdPos : ∀ n, 0 ≤ᵐ[μ] d n) (hDPos : 0 ≤ᵐ[μ] D)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h2 : ∀ n, eLpNorm (d n) 2 μ ≤ C)
    (hDen : TendstoInMeasure μ d atTop D)
    {x y : ℕ → Ω → E} {X Y : Ω → E}
    (hx : ∀ n, Measurable (x n)) (hy : ∀ n, Measurable (y n))
    (hLaw : ∀ n, HasLaw (x n) (μ.map (y n))
      (μ.withDensity (fun ω => ENNReal.ofReal (d n ω))))
    (hObs : TendstoInMeasure μ x atTop X)
    (hRef : ∀ᵐ ω ∂μ, Tendsto (fun n => y n ω) atTop (𝓝 (Y ω))) :
    HasLaw X (μ.map Y) (μ.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  obtain ⟨r, hr, hR⟩ := hObs.exists_seq_tendsto_ae
  have hDsub : TendstoInMeasure μ (fun n => d (r n)) atTop D :=
    fun ε hε => (hDen ε hε).comp hr.tendsto_atTop
  have hRsub : ∀ᵐ ω ∂μ, Tendsto (fun n => y (r n) ω) atTop (𝓝 (Y ω)) :=
    hRef.mono fun _ hω => hω.comp hr.tendsto_atTop
  exact hasLaw_withRealDensity_eq_limit_reference_of_L2
    (fun n => hd (r n)) hD (fun n => hdPos (r n)) hDPos hC (fun n => h2 (r n))
    hDsub (fun n => hx (r n)) (fun n => hy (r n)) (fun n => hLaw (r n)) hR hRsub

theorem tendstoInMeasure_pi_fintype {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {μ : Measure Ω} {E : J → Type*} [∀ j, PseudoMetricSpace (E j)]
    {f : ℕ → Ω → (j : J) → E j} {g : Ω → (j : J) → E j}
    (h : ∀ j, TendstoInMeasure μ (fun n ω => f n ω j) atTop (fun ω => g ω j)) :
    TendstoInMeasure μ f atTop g := by
  classical
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let S (n : ℕ) (j : J) : Set Ω := {ω | ε ≤ dist (f n ω j) (g ω j)}
  have hT : Tendsto (fun n => ∑ j, μ (S n j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun j _ => (tendstoInMeasure_iff_dist.mp (h j)) ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le) ?_
  intro n
  have hSet : {ω | ε ≤ dist (f n ω) (g ω)} = ⋃ j, S n j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    simp only [← not_lt, dist_pi_lt_iff hε, not_forall]
  change μ {ω | ε ≤ dist (f n ω) (g ω)} ≤ ∑ j, μ (S n j)
  rw [hSet]
  exact measure_iUnion_fintype_le μ (S n)

theorem tendstoInMeasure_prodMk {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {μ : Measure Ω}
    {f : ℕ → Ω → E} {g : Ω → E} {f' : ℕ → Ω → F} {g' : Ω → F}
    (h : TendstoInMeasure μ f atTop g) (h' : TendstoInMeasure μ f' atTop g') :
    TendstoInMeasure μ (fun n ω => (f n ω, f' n ω)) atTop (fun ω => (g ω, g' ω)) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  let S (n : ℕ) : Set Ω := {ω | ε ≤ dist (f n ω) (g ω)}
  let U (n : ℕ) : Set Ω := {ω | ε ≤ dist (f' n ω) (g' ω)}
  have hT : Tendsto (fun n => μ (S n) + μ (U n)) atTop (𝓝 0) := by
    simpa only [add_zero] using ((tendstoInMeasure_iff_dist.mp h) ε hε).add
      ((tendstoInMeasure_iff_dist.mp h') ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le) ?_
  intro n
  have hSet : {ω | ε ≤ dist (f n ω, f' n ω) (g ω, g' ω)} = S n ∪ U n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, S, U, Prod.dist_eq, le_max_iff]
  change μ {ω | ε ≤ dist (f n ω, f' n ω) (g ω, g' ω)} ≤ μ (S n) + μ (U n)
  rw [hSet]
  exact measure_union_le _ _

end SineBetaMom

end
