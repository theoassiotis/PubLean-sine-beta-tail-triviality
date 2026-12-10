module

public import SineBetaMom.PhaseEulerUniform
public import SineBetaMom.BrownianPredictableTiltBound
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Predictable left-end values used in the tilt on the uniform mesh.
Setting unused values to zero keeps the sampling rule adapted on all indices. -/
noncomputable def brownianUniformPredictableTiltCoeff (P : PhaseModel) (T : ℝ)
    (θ : ℝ → P.Sample → ℝ × ℝ) (n i : ℕ) : P.Sample → ℝ × ℝ :=
  if i < n then θ (phaseEulerUniformGrid 0 T n i) else 0

/-- Real likelihood of the predictable Gaussian tilt over the uniform mesh. -/
noncomputable def brownianUniformPredictableTiltRealDensity (P : PhaseModel) (T : ℝ)
    (θ : ℝ → P.Sample → ℝ × ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  (brownianPredictableTiltDensity P (phaseEulerUniformGrid 0 T n)
    (brownianUniformPredictableTiltCoeff P T θ n) n ω).toReal

/-- Number of full uniform mesh cells ending at or before the observation time. -/
noncomputable def brownianUniformTiltPrefix (T s : ℝ) (n : ℕ) : ℕ :=
  min n ⌊(s / T) * (n : ℝ)⌋₊

theorem brownianUniformTiltPrefix_le (T s : ℝ) (n : ℕ) :
    brownianUniformTiltPrefix T s n ≤ n := min_le_left _ _

@[simp] theorem brownianUniformTiltPrefix_zero (T : ℝ) (n : ℕ) :
    brownianUniformTiltPrefix T 0 n = 0 := by
  simp [brownianUniformTiltPrefix]

theorem brownianUniformTiltPrefix_last {T : ℝ} (hT : T ≠ 0) (n : ℕ) :
    brownianUniformTiltPrefix T T n = n := by
  simp [brownianUniformTiltPrefix, div_self hT]

theorem tendsto_brownianUniformTiltPrefix_atTop {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    Tendsto (brownianUniformTiltPrefix T s) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (div_pos hs hT)
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop j, h.eventually_ge_atTop (j : ℝ)] with n hnj hnr
  exact le_min hnj (Nat.le_floor hnr)

theorem phaseEulerUniformGrid_mem_Icc_zero {T : ℝ} (hT : 0 ≤ T) {n i : ℕ} (hi : i ≤ n) :
    phaseEulerUniformGrid 0 T n i ∈ Icc 0 T := by
  by_cases hn : n = 0
  · simp [phaseEulerUniformGrid, hn, hT]
  · have hMono := monotone_phaseEulerUniformGrid hT n
    have hLo := hMono (Nat.zero_le i)
    rw [phaseEulerUniformGrid_zero] at hLo
    have hHi := hMono hi
    rw [phaseEulerUniformGrid_last 0 T (Nat.pos_of_ne_zero hn)] at hHi
    exact ⟨hLo, hHi⟩

theorem brownianUniformTiltPrefix_grid_le {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) (n : ℕ) :
    phaseEulerUniformGrid 0 T n (brownianUniformTiltPrefix T s n) ≤ s := by
  rcases hT.eq_or_lt with hT | hT
  · simpa [← hT, phaseEulerUniformGrid] using hs.1
  by_cases hn : n = 0
  · simpa [hn, phaseEulerUniformGrid] using hs.1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hFloor := Nat.floor_le (mul_nonneg (div_nonneg hs.1 hT.le) (Nat.cast_nonneg n))
  have hCast : (brownianUniformTiltPrefix T s n : ℝ) ≤ (s / T) * (n : ℝ) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans hFloor
  simp only [phaseEulerUniformGrid, sub_zero, zero_add]
  calc
    _ ≤ ((s/T) * (n : ℝ)) * (T/(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hCast (div_nonneg hT.le hn'.le)
    _ = s := by field_simp

theorem brownianUniformTiltPrefix_grid_error {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T)
    {n : ℕ} (hn : 0 < n) :
    s - phaseEulerUniformGrid 0 T n (brownianUniformTiltPrefix T s n) ≤ T / (n : ℝ) := by
  rcases hT.eq_or_lt with hT | hT
  · have hs₀ : s = 0 := le_antisymm (hs.2.trans hT.ge) hs.1
    simp [← hT, hs₀, phaseEulerUniformGrid]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hRatLe : (s / T) * (n : ℝ) ≤ n := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((div_le_one hT).mpr hs.2) hn'.le
  have hFloorLe : ⌊(s/T) * (n : ℝ)⌋₊ ≤ n := by
    simpa using Nat.floor_mono hRatLe
  have hFloor := Nat.lt_floor_add_one ((s/T) * (n : ℝ))
  have hMul := mul_lt_mul_of_pos_right hFloor (div_pos hT hn')
  have hCancel : (s/T * (n : ℝ)) * (T/(n : ℝ)) = s := by field_simp
  rw [hCancel, add_mul, one_mul] at hMul
  simp only [brownianUniformTiltPrefix, min_eq_right hFloorLe, phaseEulerUniformGrid, sub_zero,
    zero_add]
  linarith

theorem tendsto_brownianUniformTilt_width (T : ℝ) :
    Tendsto (fun n : ℕ => T / (n : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul T
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using h

theorem tendsto_brownianUniformTiltPrefix_grid {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) :
    Tendsto (fun n => phaseEulerUniformGrid 0 T n (brownianUniformTiltPrefix T s n))
      atTop (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_brownianUniformTilt_width T).eventually_lt_const hε] with n hn hWidth
  rw [dist_comm, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (brownianUniformTiltPrefix_grid_le hT hs n))]
  exact (brownianUniformTiltPrefix_grid_error hT hs hn).trans_lt hWidth

theorem continuousOn_intervalPrimitive_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun s => ∫ u in 0..s, f u) (Icc 0 T) := by
  rw [← uIcc_of_le hT] at hf ⊢
  exact intervalIntegral.continuousOn_primitive_interval' hf.intervalIntegrable left_mem_uIcc

/-- Uniform left-end prefix sums of a continuous Banach-valued function
converge to the interval integral at each prescribed observation time. -/
theorem tendsto_brownianUniformTiltPrefix_riemann
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun n =>
      ∑ i ∈ Finset.range (brownianUniformTiltPrefix T s n),
        (phaseEulerUniformGrid 0 T n (i+1) - phaseEulerUniformGrid 0 T n i) •
          f (phaseEulerUniformGrid 0 T n i)) atTop (𝓝 (∫ t in 0..s, f t)) := by
  let τ (n : ℕ) := phaseEulerUniformGrid 0 T n
  let k (n : ℕ) := brownianUniformTiltPrefix T s n
  let S (n : ℕ) := ∑ i ∈ Finset.range (k n), (τ n (i+1) - τ n i) • f (τ n i)
  let I (n : ℕ) := ∫ t in 0..τ n (k n), f t
  change Tendsto S atTop _
  have hI : Tendsto I atTop (𝓝 (∫ t in 0..s, f t)) :=
    (continuousOn_intervalPrimitive_zero hT hf s hs).tendsto.comp
      (tendsto_inf.mpr ⟨tendsto_brownianUniformTiltPrefix_grid hT hs, tendsto_principal.mpr
        (Eventually.of_forall fun n => phaseEulerUniformGrid_mem_Icc_zero hT
          (brownianUniformTiltPrefix_le T s n))⟩)
  suffices hError : Tendsto (fun n => S n - I n) atTop (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using hError.add hI
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (T+1)
  have he : 0 < e := div_pos hε (by linarith)
  have hU := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨d, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp hU e he
  filter_upwards [(tendsto_brownianUniformTilt_width T).eventually_lt_const hd] with n hMesh
  have hτ : Monotone (τ n) := monotone_phaseEulerUniformGrid hT n
  have h0 : τ n 0 = 0 := phaseEulerUniformGrid_zero 0 T n
  have hk : k n ≤ n := brownianUniformTiltPrefix_le T s n
  have hMem (i : ℕ) (hi : i ≤ k n) : τ n i ∈ Icc 0 T :=
    phaseEulerUniformGrid_mem_Icc_zero hT (hi.trans hk)
  have hCell (i : ℕ) (hi : i < k n) :
      Icc (τ n i) (τ n (i+1)) ⊆ Icc 0 T :=
    Icc_subset_Icc (hMem i hi.le).1 (hMem (i+1) (Nat.succ_le_of_lt hi)).2
  have hInt (i : ℕ) (hi : i < k n) : IntervalIntegrable f volume (τ n i) (τ n (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hτ (Nat.le_succ i))]
    exact hf.mono (hCell i hi)
  have hSum : I n = ∑ i ∈ Finset.range (k n), ∫ t in τ n i..τ n (i+1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hInt, h0]
  rw [dist_zero_right, hSum]
  dsimp only [S]
  rw [← Finset.sum_sub_distrib]
  have hEach (i : ℕ) (hi : i < k n) :
      ‖(τ n (i+1)-τ n i) • f (τ n i) - ∫ t in τ n i..τ n (i+1), f t‖ ≤
        e * (τ n (i+1)-τ n i) := by
    have hConst : (∫ _t in τ n i..τ n (i+1), f (τ n i)) =
        (τ n (i+1)-τ n i) • f (τ n i) := intervalIntegral.integral_const _
    rw [← hConst, ← intervalIntegral.integral_sub intervalIntegrable_const (hInt i hi)]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := τ n i) (b := τ n (i+1)) (C := e) ?_).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr (hτ (Nat.le_succ i)))]
    · intro t ht
      have ht' : t ∈ Icc (τ n i) (τ n (i+1)) := by
        have h := uIoc_subset_uIcc ht
        rwa [uIcc_of_le (hτ (Nat.le_succ i))] at h
      have hDist : dist (τ n i) t < d := by
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
        have hBound := sub_le_sub_right ht'.2 (τ n i)
        have hStep : τ n (i+1)-τ n i = T/(n : ℝ) := by
          simpa only [sub_zero] using phaseEulerUniformGrid_step 0 T n i
        exact (hBound.trans_eq hStep).trans_lt hMesh
      simpa only [dist_eq_norm] using (hδ (τ n i) (hMem i hi.le) t (hCell i hi ht') hDist).le
  calc
    _ ≤ ∑ i ∈ Finset.range (k n),
        ‖(τ n (i+1)-τ n i) • f (τ n i) - ∫ t in τ n i..τ n (i+1), f t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k n), e * (τ n (i+1)-τ n i) :=
      Finset.sum_le_sum fun i hi => hEach i (Finset.mem_range.mp hi)
    _ = e * τ n (k n) := by rw [← Finset.mul_sum, Finset.sum_range_sub, h0, sub_zero]
    _ ≤ e * T := mul_le_mul_of_nonneg_left (hMem (k n) le_rfl).2 he.le
    _ < ε := by
      dsimp only [e]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < T+1)]
      nlinarith

end SineBetaMom

end
