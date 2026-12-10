module

public import SineBetaMom.BrownianNoiseExistence
public import SineBetaMom.BrownianNoiseExistenceGrid
public import SineBetaMom.BrownianNoiseExistenceProjective
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

private noncomputable def gaussianFourthMoment : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (4 : ℕ)) ∂gaussianReal 0 1

private theorem gaussianFourthMoment_ne_top : gaussianFourthMoment ≠ ∞ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow' (p := 4)
  have h' : Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) (gaussianReal 0 1) := h
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x : ℝ => (pow_nonneg (abs_nonneg x) 4))).mp
    h'.hasFiniteIntegral |>.ne

private theorem gaussian_fourthMoment_scaled (v : ℝ≥0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (4 : ℕ)) ∂gaussianReal 0 v) =
      gaussianFourthMoment * (v : ℝ≥0∞)^2 := by
  let s := Real.sqrt (v : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hv : (⟨s^2, sq_nonneg s⟩ : ℝ≥0) = v := NNReal.eq hs2
  have hLaw : (gaussianReal 0 1).map (fun x => s * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul s, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) hv
  rw [← hLaw, lintegral_map (by fun_prop) (by fun_prop)]
  have hMul (x : ℝ) :
      ENNReal.ofReal (|s*x| ^ (4 : ℕ)) = (v : ℝ≥0∞)^2 * ENNReal.ofReal (|x| ^ (4 : ℕ)) := by
    have hEven : s ^ (4 : ℕ) = (v : ℝ)^2 := by rw [show s^4 = (s^2)^2 by ring, hs2]
    rw [abs_mul, abs_of_nonneg hs, mul_pow, hEven, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow v.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  simp_rw [hMul]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]
  rfl

private theorem preBrownian_increment_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hW : IsPreBrownianReal X μ) (s t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ dist (X t ω) (X s ω)} ≤
      gaussianFourthMoment * ((ENNReal.ofReal (dist t s))^2 / (ENNReal.ofReal ε)^4) := by
  let f (x : ℝ) := ENNReal.ofReal (|x| ^ (4 : ℕ))
  let Z (ω : Ω) := X t ω - X s ω
  have hf : Measurable f := by unfold f; fun_prop
  have hZ : Measurable Z := (hX t).sub (hX s)
  have hA : {ω | ε ≤ dist (X t ω) (X s ω)} =
      {ω | ENNReal.ofReal (ε ^ (4 : ℕ)) ≤ f (Z ω)} := by
    ext ω
    simp only [mem_ofPred_eq, Real.dist_eq, f, Z, ENNReal.ofReal_le_ofReal_iff
      (pow_nonneg (abs_nonneg _) _)]
    exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide : (4 : ℕ) ≠ 0)).symm
  have hD : ENNReal.ofReal (ε ^ (4 : ℕ)) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε _)).ne'
  rw [hA]
  refine (meas_ge_le_lintegral_div (hf.comp hZ).aemeasurable hD ENNReal.ofReal_ne_top).trans_eq ?_
  change (∫⁻ ω, f (Z ω) ∂μ) / _ = _
  rw [show (∫⁻ ω, f (Z ω) ∂μ) = ∫⁻ x, f x ∂μ.map Z from (lintegral_map hf hZ).symm]
  have hMap : μ.map Z = gaussianReal 0 (nndist (t : ℝ) (s : ℝ)) := (hW.hasLaw_sub t s).map_eq
  rw [hMap, show (∫⁻ x, f x ∂gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) = _ from
    gaussian_fourthMoment_scaled (nndist (t : ℝ) (s : ℝ)), ENNReal.ofReal_pow hε.le]
  have hv : ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (dist t s) := by
    have he : dist t s = ((nndist (t : ℝ) (s : ℝ) : ℝ≥0) : ℝ) := rfl
    rw [he, ENNReal.ofReal_coe_nnreal]
  rw [hv]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem grid_tail_ratio (n : ℕ) :
    (ENNReal.ofReal (((32 : ℝ)^n)⁻¹))^2 / (ENNReal.ofReal ((1 / 2 : ℝ)^n))^4 =
      (64⁻¹ : ℝ≥0∞)^n := by
  rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ ((32 : ℝ)^n)⁻¹),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / 2 : ℝ)^n),
    ← ENNReal.ofReal_div_of_pos (by positivity : 0 < ((1 / 2 : ℝ)^n)^4)]
  have h : ((((32 : ℝ)^n)⁻¹)^2 / ((1 / 2 : ℝ)^n)^4) = ((64 : ℝ)⁻¹)^n := by
    rw [← inv_pow (32 : ℝ) n, pow_right_comm ((32 : ℝ)⁻¹) n 2, pow_right_comm (1 / 2 : ℝ) n 4, ← div_pow]
    congr 1
    norm_num
  rw [h, ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (64 : ℝ))]
  norm_num

private theorem grid_size_tail (n : ℕ) :
    (32 : ℝ≥0∞)^n * (64⁻¹ : ℝ≥0∞)^n = (2⁻¹ : ℝ≥0∞)^n := by
  rw [← mul_pow]
  congr 1
  rw [show (64 : ℝ≥0∞) = 32 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem gaussian_grid_error_summable (C : ℝ≥0∞) (hC : C ≠ ∞) :
    (∑' n : ℕ, C * (2⁻¹ : ℝ≥0∞)^n) ≠ ∞ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top hC (by norm_num)

private theorem gaussian_grid_dist_step (n k : ℕ) :
    dist (brownianGridPoint n (k+1)) (brownianGridPoint n k) = ((32 : ℝ)^n)⁻¹ := by
  change dist (brownianGridPoint n (k+1) : ℝ) (brownianGridPoint n k : ℝ) = _
  rw [Real.dist_eq, brownianGridPoint_step, abs_of_nonneg (by positivity)]

private theorem ae_brownian_adjacent_grid_good {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hW : IsPreBrownianReal X μ) :
    ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < M * 32^n,
      dist (X (brownianGridPoint n (k+1)) ω) (X (brownianGridPoint n k) ω) ≤ (1 / 2 : ℝ)^n := by
  apply ae_all_iff.mpr
  intro M
  let E (n k : ℕ) := {ω | (1 / 2 : ℝ)^n ≤
    dist (X (brownianGridPoint n (k+1)) ω) (X (brownianGridPoint n k) ω)}
  let F (n : ℕ) := ⋃ k ∈ Finset.range (M * 32^n), E n k
  have hE (n k : ℕ) : μ (E n k) ≤ gaussianFourthMoment * (64⁻¹ : ℝ≥0∞)^n := by
    have h := preBrownian_increment_tail hX hW (brownianGridPoint n k) (brownianGridPoint n (k+1))
      (ε := (1 / 2 : ℝ)^n) (by positivity)
    rw [gaussian_grid_dist_step, grid_tail_ratio] at h
    exact h
  have hF (n : ℕ) : μ (F n) ≤ ((M : ℝ≥0∞) * gaussianFourthMoment) * (2⁻¹ : ℝ≥0∞)^n := by
    calc
      _ ≤ ∑ k ∈ Finset.range (M * 32^n), μ (E n k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (M * 32^n), gaussianFourthMoment * (64⁻¹ : ℝ≥0∞)^n :=
        Finset.sum_le_sum fun k _ => hE n k
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        calc
          _ = ((M : ℝ≥0∞) * gaussianFourthMoment) * ((32 : ℝ≥0∞)^n * (64⁻¹ : ℝ≥0∞)^n) := by ac_rfl
          _ = _ := by rw [grid_size_tail]
  have hT : (∑' n, μ (F n)) ≠ ∞ := ne_top_of_le_ne_top
    (gaussian_grid_error_summable _ (ENNReal.mul_ne_top (by norm_num) gaussianFourthMoment_ne_top))
    (ENNReal.tsum_le_tsum hF)
  filter_upwards [ae_eventually_notMem hT] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn k hk => le_of_not_ge fun hBad => hN n hn ?_⟩
  exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hBad⟩

private theorem ae_brownian_grid_eval_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hW : IsPreBrownianReal X μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X (brownianGridApprox n t) ω) atTop (𝓝 (X t ω)) := by
  let F (n : ℕ) := {ω | (1 / 2 : ℝ)^n ≤ dist (X (brownianGridApprox n t) ω) (X t ω)}
  have hD (n : ℕ) : dist (brownianGridApprox n t) t ≤ ((32 : ℝ)^n)⁻¹ := by
    rw [dist_comm]
    change dist (t : ℝ) (brownianGridApprox n t : ℝ) ≤ _
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (brownianGridApprox_le n t)))]
    exact (brownianGridApprox_sub_lt n t).le
  have hF (n : ℕ) : μ (F n) ≤ gaussianFourthMoment * (2⁻¹ : ℝ≥0∞)^n := by
    have h := preBrownian_increment_tail hX hW t (brownianGridApprox n t)
      (ε := (1 / 2 : ℝ)^n) (by positivity)
    refine h.trans ?_
    calc
      _ ≤ gaussianFourthMoment *
          ((ENNReal.ofReal (((32 : ℝ)^n)⁻¹))^2 / (ENNReal.ofReal ((1 / 2 : ℝ)^n))^4) := by
        exact mul_le_mul_right (ENNReal.div_le_div
          (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hD n)) 2) le_rfl) _
      _ = gaussianFourthMoment * (64⁻¹ : ℝ≥0∞)^n := by rw [grid_tail_ratio]
      _ ≤ _ :=
        mul_le_mul_right (pow_le_pow_left'
          (show (64⁻¹ : ℝ≥0∞) ≤ 2⁻¹ from ENNReal.inv_le_inv.mpr (by norm_num)) n) _
  have hT : (∑' n, μ (F n)) ≠ ∞ := ne_top_of_le_ne_top
    (gaussian_grid_error_summable _ gaussianFourthMoment_ne_top) (ENNReal.tsum_le_tsum hF)
  filter_upwards [ae_eventually_notMem hT] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hGeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [hω, hGeom.eventually_lt_const hε] with n hn he
  exact (lt_of_not_ge hn).trans he

/-- Recover a measurable one-sided continuous path from a process with
the Brownian finite-dimensional laws. At each time its evaluation is a
modification of the original coordinate. -/
theorem exists_oneSidedBrownianPath_version {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hW : IsPreBrownianReal X μ) :
    ∃ B : Ω → OneSidedRealPath, Measurable B ∧
      ∀ t, (fun ω => B ω t) =ᵐ[μ] X t := by
  let Y (t : ℝ≥0) (ω : Ω) := brownianGridLimit (fun s => X s ω) t
  have hYM (t : ℝ≥0) : Measurable (Y t) :=
    (StronglyMeasurable.limUnder (l := atTop) fun n =>
      (hX (brownianGridApprox n t)).stronglyMeasurable).measurable
  have hGrid := ae_brownian_adjacent_grid_good hX hW
  have hC : ∀ᵐ ω ∂μ, Continuous (fun t => Y t ω) :=
    hGrid.mono fun _ h => (tendsto_brownianGridLimit_and_continuous h).2
  obtain ⟨A, hA, hAm, hAC⟩ := hC.exists_measurable_mem
  classical
  let B (ω : Ω) : OneSidedRealPath :=
    if hω : ω ∈ A then ⟨fun t => Y t ω, hAC ω hω⟩ else 0
  refine ⟨B, ContinuousMap.measurable_iff_eval.mpr fun t => ?_, fun t => ?_⟩
  · have hEq : (fun ω => B ω t) = A.piecewise (Y t) (fun _ => 0) := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [B, hω]
    rw [hEq]
    exact (hYM t).piecewise hAm measurable_const
  · filter_upwards [hA, hGrid, ae_brownian_grid_eval_tendsto hX hW t] with ω hω hG hT
    rw [show B ω t = Y t ω by simp [B, hω]]
    exact tendsto_nhds_unique ((tendsto_brownianGridLimit_and_continuous hG).1 t) hT

/-- The law of a real Brownian path on the nonnegative time axis exists. -/
theorem exists_oneSidedBrownianPathLaw :
    ∃ μ : Measure OneSidedRealPath, IsProbabilityMeasure μ ∧
      IsPreBrownianReal (fun t (p : OneSidedRealPath) => p t) μ := by
  obtain ⟨μ, hμ, hW⟩ := exists_preBrownianReal
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨B, hB, hBX⟩ := exists_oneSidedBrownianPath_version
    (fun t => measurable_pi_apply t) hW
  refine ⟨μ.map B, (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 hμ, ⟨fun I => ?_⟩⟩
  have hF : Measurable (fun p : OneSidedRealPath => I.restrict (fun t => p t)) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t.val
  refine ⟨hF.aemeasurable, ?_⟩
  rw [Measure.map_map hF hB]
  have hEq : ((fun p : OneSidedRealPath => I.restrict (fun t => p t)) ∘ B) =ᵐ[μ] I.restrict := by
    filter_upwards [ae_all_iff.mpr (fun t : I => hBX t.val)] with ω hω
    exact funext hω
  rw [Measure.map_congr hEq]
  exact (hW.hasLaw I).map_eq

/-- A concrete probability law on continuous two-sided planar paths
satisfying the anchored raw-past Brownian contract. -/
theorem exists_brownianDriverPathLaw :
    ∃ μ : Measure BrownianDriverPath, IsProbabilityMeasure μ ∧
      ∀ (φ : ℝ → ℝ → BrownianDriverPath → ℝ) (η : BrownianDriverPath → ℝ),
        IsBrownianNoise (phaseModelWithDriverPath μ id φ η) := by
  obtain ⟨μ, hμ, hW⟩ := exists_oneSidedBrownianPathLaw
  let : IsProbabilityMeasure μ := hμ
  exact ⟨twoSidedBrownianPathLaw μ, inferInstance, isBrownianNoise_twoSidedBrownianPathLaw hW⟩

end SineBetaMom

end
