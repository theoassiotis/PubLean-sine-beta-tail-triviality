module

public import SineBetaMom.PhaseEulerRefinement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory

namespace SineBetaMom

theorem memLp_bounded_sin {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → ℝ} (hx : Measurable x) :
    MemLp (fun ω => Real.sin (x ω)) 2 μ :=
  MemLp.of_bound (Real.continuous_sin.measurable.comp hx).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => Real.abs_sin_le_one (x ω))

theorem memLp_bounded_cos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → ℝ} (hx : Measurable x) :
    MemLp (fun ω => Real.cos (x ω)) 2 μ :=
  MemLp.of_bound (Real.continuous_cos.measurable.comp hx).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => Real.abs_cos_le_one (x ω))

theorem phaseEulerStep_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {a b β δ spectral : ℝ} (hab : a ≤ b)
    {x : P.Sample → ℝ} (hx : @Measurable P.Sample ℝ (noisePast P a) _ x) :
    MemLp (fun ω => phaseEulerStep P β δ spectral a b (x ω) ω) 2 P.law := by
  let F (ω : P.Sample) := Real.cos (x ω) - 1
  let H (ω : P.Sample) := Real.sin (x ω)
  have hm := hx.mono (noisePast_le_space hNoise a) le_rfl
  have hFloor : MemLp F 2 P.law :=
    (memLp_bounded_cos (μ := P.law) hm).sub (memLp_const 1)
  have hS : MemLp H 2 P.law := memLp_bounded_sin hm
  have hF := (Real.continuous_cos.measurable.comp hx).sub_const 1
  have hH := Real.continuous_sin.measurable.comp hx
  have hNoise' := (adapted_noiseIncrement_sq hNoise hab hF hH hFloor hS).1
  let c := phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a
  have hTerm : MemLp (fun ω => δ * Real.sin (x ω) * (b-a)) 2 P.law :=
    (hS.const_mul δ).mul_const (b-a)
  exact ((memLp_const c).sub hTerm).add hNoise'

/-- The Euler increment from its starting phase is square integrable,
even when the starting phase has no second moment. -/
theorem phaseEulerGrid_sub_initial_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀) (n : ℕ) :
    MemLp (fun ω => phaseEulerGrid P β δ spectral τ x₀ n ω - x₀ ω) 2 P.law := by
  have hEq : (fun ω => phaseEulerGrid P β δ spectral τ x₀ n ω - x₀ ω) = fun ω =>
      ∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ i) (τ (i+1))
        (phaseEulerGrid P β δ spectral τ x₀ i ω) ω := by
    funext ω
    rw [phaseEulerGrid_eq_sum, add_sub_cancel_left]
  rw [hEq]
  exact memLp_finsetSum _ fun i _ =>
    phaseEulerStep_memLp hNoise (hτ (Nat.le_succ i)) (measurable_phaseEulerGrid_past hτ hx₀ i)

theorem phaseEulerInterpolated_sub_initial_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀)
    (n : ℕ) (t : ℝ) :
    MemLp (fun ω => phaseEulerInterpolated P β δ spectral τ n x₀ t ω - x₀ ω) 2 P.law := by
  have hEq : (fun ω => phaseEulerInterpolated P β δ spectral τ n x₀ t ω - x₀ ω) = fun ω =>
      ∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ i) (phaseEulerClampedTime τ i t)
        (phaseEulerGrid P β δ spectral τ x₀ i ω) ω := by
    funext ω
    rw [phaseEulerInterpolated, add_sub_cancel_left]
  rw [hEq]
  exact memLp_finsetSum _ fun i _ =>
    phaseEulerStep_memLp hNoise (le_max_left _ _) (measurable_phaseEulerGrid_past hτ hx₀ i)

/-- On a compact interval the deterministic spectral term has a finite
Lipschitz bound. -/
theorem exists_phaseEulerSpectral_bound {β spectral a b : ℝ} (hab : a ≤ b) :
    ∃ K ≥ 0, ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, s ≤ t →
      |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s) := by
  let f (x : ℝ) := spectral * (β / 4) * Real.exp (β * x / 4)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hC0 := (norm_nonneg (f a)).trans (hC a ⟨le_rfl, hab⟩)
  refine ⟨C, hC0, fun s hs t ht hst => ?_⟩
  have hD (x : ℝ) (_ : x ∈ Set.Icc a b) : DifferentiableAt ℝ (phaseEulerSpectral β spectral) x :=
    (hasDerivAt_phaseEulerSpectral β spectral x).differentiableAt
  have hB (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖deriv (phaseEulerSpectral β spectral) x‖ ≤ C := by
    rw [(hasDerivAt_phaseEulerSpectral β spectral x).deriv]
    exact hC x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
    (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hD hB hs ht

theorem integral_sq_add_le_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F H : Ω → ℝ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    (∫ ω, (F ω + H ω)^2 ∂μ) ≤ 2 * ((∫ ω, F ω^2 ∂μ) + (∫ ω, H ω^2 ∂μ)) := by
  calc
    _ ≤ ∫ ω, 2 * (F ω^2 + H ω^2) ∂μ := by
      apply integral_mono (hF.add hH).integrable_sq
        ((hF.integrable_sq.add hH.integrable_sq).const_mul 2)
      intro ω
      change (F ω + H ω)^2 ≤ 2 * (F ω^2 + H ω^2)
      nlinarith only [sq_nonneg (F ω - H ω)]
    _ = _ := by
      rw [integral_const_mul, show (∫ ω, F ω^2 + H ω^2 ∂μ) = _ from
        integral_add hF.integrable_sq hH.integrable_sq]

/-- A one-cell increment has an O(elapsed time) second moment and a
quadratic contribution from the bounded drift. -/
theorem integral_phaseEulerStep_sq_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {a b β δ spectral K : ℝ} (hab : a ≤ b)
    (hSlope : |phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a| ≤ K * (b-a))
    {x : P.Sample → ℝ} (hx : @Measurable P.Sample ℝ (noisePast P a) _ x) :
    (∫ ω, (phaseEulerStep P β δ spectral a b (x ω) ω)^2 ∂P.law) ≤
      2 * ((K + |δ|)^2 * (b-a)^2 + 4*(b-a)) := by
  let F (ω : P.Sample) := Real.cos (x ω) - 1
  let H (ω : P.Sample) := Real.sin (x ω)
  let c := phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a
  let d := b-a
  let U (ω : P.Sample) := c - δ * H ω * d
  let V (ω : P.Sample) := F ω * (noiseIncrement P a b ω).1 + H ω * (noiseIncrement P a b ω).2
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have hm := hx.mono (noisePast_le_space hNoise a) le_rfl
  have hF2 : MemLp F 2 P.law := (memLp_bounded_cos (μ := P.law) hm).sub (memLp_const 1)
  have hH2 : MemLp H 2 P.law := memLp_bounded_sin hm
  have hF := (Real.continuous_cos.measurable.comp hx).sub_const 1
  have hH := Real.continuous_sin.measurable.comp hx
  obtain ⟨hV, hVEq⟩ := adapted_noiseIncrement_sq hNoise hab hF hH hF2 hH2
  change MemLp V 2 P.law at hV
  change (∫ ω, V ω^2 ∂P.law) = d * ∫ ω, F ω^2 + H ω^2 ∂P.law at hVEq
  have hU : MemLp U 2 P.law := (memLp_const c).sub ((hH2.const_mul δ).mul_const d)
  have hUω (ω : P.Sample) : |U ω| ≤ (K + |δ|) * d := by
    calc
      _ ≤ |c| + |δ * H ω * d| := abs_sub _ _
      _ = |c| + |δ| * |H ω| * d := by rw [abs_mul, abs_mul, abs_of_nonneg hd]
      _ ≤ K * d + |δ| * 1 * d := add_le_add hSlope
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)) hd)
      _ = _ := by ring
  have hUE : (∫ ω, U ω^2 ∂P.law) ≤ (K + |δ|)^2 * d^2 := by
    calc
      _ ≤ ∫ _ω : P.Sample, ((K + |δ|)*d)^2 ∂P.law := by
        apply integral_mono hU.integrable_sq (integrable_const _)
        intro ω
        exact sq_le_sq.mpr ((hUω ω).trans (le_abs_self _))
      _ = _ := by simp [mul_pow]
  have hVar : (∫ ω, F ω^2 + H ω^2 ∂P.law) ≤ 4 := by
    calc
      _ ≤ ∫ _ω : P.Sample, (4 : ℝ) ∂P.law := by
        apply integral_mono (hF2.integrable_sq.add hH2.integrable_sq) (integrable_const _)
        intro ω
        have h := Real.sin_sq_add_cos_sq (x ω)
        have hCos := Real.neg_one_le_cos (x ω)
        change (Real.cos (x ω) - 1)^2 + (Real.sin (x ω))^2 ≤ 4
        nlinarith
      _ = _ := by simp
  have hVBound : (∫ ω, V ω^2 ∂P.law) ≤ 4*d := by
    rw [hVEq, mul_comm 4 d]
    exact mul_le_mul_of_nonneg_left hVar hd
  change (∫ ω, (U ω + V ω)^2 ∂P.law) ≤ _
  exact (integral_sq_add_le_of_memLp hU hV).trans
    (mul_le_mul_of_nonneg_left (add_le_add hUE hVBound) (by norm_num))

theorem sq_weighted_grid_sum_le (n : ℕ) {h : ℕ → ℝ}
    (hh : ∀ i, 0 ≤ h i) (x : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, h i * x i)^2 ≤
      (∑ i ∈ Finset.range n, h i) * (∑ i ∈ Finset.range n, h i * x i ^ 2) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hh i)
    (fun i _ => mul_nonneg (hh i) (sq_nonneg _)) (fun i _ => by
      rw [mul_pow]
      exact le_of_eq (by ring))

/-- Difference estimate for two frozen-phase sums on the same deterministic
partition. The Lipschitz bounds act on the adapted frozen values, and the
stochastic contribution is estimated by the exact two-coordinate isometry. -/
theorem integral_phaseEulerFrozen_difference_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) (n : ℕ)
    {U V : ℕ → P.Sample → ℝ}
    (hU : ∀ i, @Measurable P.Sample ℝ (noisePast P (τ i)) _ (U i))
    (hV : ∀ i, @Measurable P.Sample ℝ (noisePast P (τ i)) _ (V i))
    (hUV : ∀ i, MemLp (fun ω => U i ω - V i ω) 2 P.law) :
    (∫ ω, (∑ i ∈ Finset.range n,
      (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (U i ω) ω -
       phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (V i ω) ω))^2 ∂P.law) ≤
      2 * (δ ^ 2 * (τ n - τ 0) + 2) *
        ∑ i ∈ Finset.range n, (τ (i+1) - τ i) * (∫ ω, (U i ω - V i ω)^2 ∂P.law) := by
  let h (i : ℕ) := τ (i+1) - τ i
  let F (i : ℕ) (ω : P.Sample) := Real.cos (U i ω) - Real.cos (V i ω)
  let H (i : ℕ) (ω : P.Sample) := Real.sin (U i ω) - Real.sin (V i ω)
  let I (i : ℕ) := noiseIncrement P (τ i) (τ (i+1))
  let N (ω : P.Sample) := ∑ i ∈ Finset.range n, (F i ω * (I i ω).1 + H i ω * (I i ω).2)
  let D (ω : P.Sample) := -δ * ∑ i ∈ Finset.range n, h i * H i ω
  let Q (i : ℕ) := ∫ ω, (U i ω - V i ω)^2 ∂P.law
  let Qsum := ∑ i ∈ Finset.range n, h i * Q i
  have hh (i : ℕ) : 0 ≤ h i := sub_nonneg.mpr (hτ (Nat.le_succ i))
  have hL : 0 ≤ τ n - τ 0 := sub_nonneg.mpr (hτ (Nat.zero_le _))
  have hSum : (∑ i ∈ Finset.range n, h i) = τ n - τ 0 := Finset.sum_range_sub τ n
  have hmU (i : ℕ) : Measurable (U i) := (hU i).mono (noisePast_le_space hNoise _) le_rfl
  have hmV (i : ℕ) : Measurable (V i) := (hV i).mono (noisePast_le_space hNoise _) le_rfl
  have hFm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (F i) :=
    (Real.continuous_cos.measurable.comp (hU i)).sub (Real.continuous_cos.measurable.comp (hV i))
  have hHm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (H i) :=
    (Real.continuous_sin.measurable.comp (hU i)).sub (Real.continuous_sin.measurable.comp (hV i))
  have hF2 (i : ℕ) : MemLp (F i) 2 P.law :=
    (memLp_bounded_cos (μ := P.law) (hmU i)).sub (memLp_bounded_cos (hmV i))
  have hH2 (i : ℕ) : MemLp (H i) 2 P.law :=
    (memLp_bounded_sin (μ := P.law) (hmU i)).sub (memLp_bounded_sin (hmV i))
  have hFLip (i : ℕ) (ω : P.Sample) : F i ω ^ 2 ≤ (U i ω - V i ω)^2 :=
    sq_le_sq.mpr (Real.abs_cos_sub_cos_le _ _)
  have hHLip (i : ℕ) (ω : P.Sample) : H i ω ^ 2 ≤ (U i ω - V i ω)^2 :=
    sq_le_sq.mpr (Real.abs_sin_sub_sin_le _ _)
  have hDriftLp : MemLp D 2 P.law :=
    (memLp_finsetSum (Finset.range n) (fun i _ => (hH2 i).const_mul (h i))).const_mul (-δ)
  have hNoiseLp : MemLp N 2 P.law :=
    memLp_finsetSum _ (fun i _ =>
      (adapted_noiseIncrement_sq hNoise (hτ (Nat.le_succ i)) (hFm i) (hHm i) (hF2 i) (hH2 i)).1)
  have hIntegralH (i : ℕ) : (∫ ω, H i ω ^ 2 ∂P.law) ≤ Q i :=
    integral_mono (hH2 i).integrable_sq (hUV i).integrable_sq (hHLip i)
  have hIntegralFH (i : ℕ) : (∫ ω, F i ω ^ 2 + H i ω ^ 2 ∂P.law) ≤ 2 * Q i := by
    rw [show (∫ ω, F i ω^2 + H i ω^2 ∂P.law) =
      (∫ ω, F i ω^2 ∂P.law) + (∫ ω, H i ω^2 ∂P.law) from
        integral_add (hF2 i).integrable_sq (hH2 i).integrable_sq]
    have hCF := integral_mono (hF2 i).integrable_sq (hUV i).integrable_sq (hFLip i)
    linarith [hIntegralH i, show (∫ ω, (U i ω - V i ω)^2 ∂P.law) = Q i from rfl]
  have hNoiseBound : (∫ ω, N ω^2 ∂P.law) ≤ 2 * Qsum := by
    have hIsom := integral_adaptedNoiseSum_sq hNoise τ hτ n F H hFm hHm hF2 hH2
    calc
      _ = ∑ i ∈ Finset.range n, h i * (∫ ω, F i ω ^ 2 + H i ω ^ 2 ∂P.law) := hIsom
      _ ≤ ∑ i ∈ Finset.range n, h i * (2 * Q i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hIntegralFH i) (hh i)
      _ = _ := by simp only [Qsum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hDriftBound : (∫ ω, D ω^2 ∂P.law) ≤ δ ^ 2 * (τ n - τ 0) * Qsum := by
    have hEach (i : ℕ) : Integrable (fun ω => h i * H i ω ^ 2) P.law :=
      (hH2 i).integrable_sq.const_mul (h i)
    calc
      _ ≤ ∫ ω, (δ ^ 2 * (τ n - τ 0)) * ∑ i ∈ Finset.range n, h i * H i ω ^ 2 ∂P.law := by
        apply integral_mono hDriftLp.integrable_sq
          ((integrable_finsetSum _ (fun i _ => hEach i)).const_mul _)
        intro ω
        have hW := sq_weighted_grid_sum_le n hh (fun i => H i ω)
        rw [hSum] at hW
        change (-δ * ∑ i ∈ Finset.range n, h i * H i ω)^2 ≤
          δ ^ 2 * (τ n - τ 0) * ∑ i ∈ Finset.range n, h i * H i ω ^ 2
        rw [mul_pow, neg_sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hW (sq_nonneg δ)
      _ = (δ ^ 2 * (τ n - τ 0)) * ∑ i ∈ Finset.range n, h i * (∫ ω, H i ω ^ 2 ∂P.law) := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hEach i)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hIntegralH i) (hh i)) (mul_nonneg (sq_nonneg _) hL)
  have hEq (ω : P.Sample) : (∑ i ∈ Finset.range n,
      (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (U i ω) ω -
       phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (V i ω) ω)) = D ω + N ω := by
    simp only [D, N, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phaseEulerStep, h, F, H, I]
    ring
  simp_rw [hEq]
  calc
    _ ≤ 2 * ((∫ ω, D ω^2 ∂P.law) + (∫ ω, N ω^2 ∂P.law)) :=
      integral_sq_add_le_of_memLp hDriftLp hNoiseLp
    _ ≤ 2 * (δ ^ 2 * (τ n - τ 0) * Qsum + 2 * Qsum) :=
      mul_le_mul_of_nonneg_left (add_le_add hDriftBound hNoiseBound) (by norm_num)
    _ = _ := by change _ = 2 * (δ ^ 2 * (τ n - τ 0) + 2) * Qsum; ring

theorem phaseEuler_refined_frozen_adapted_and_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ)
    (r : ℕ) {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀) :
    let X := phaseEulerGrid P β δ spectral τ x₀
    let Y := phaseEulerGrid P β δ spectral (fun j => τ (j*r)) x₀
    (∀ i, @Measurable P.Sample ℝ (noisePast P (τ i)) _ (Y (i/r))) ∧
      (∀ i, MemLp (fun ω => X i ω - Y (i/r) ω) 2 P.law) := by
  let σ (j : ℕ) := τ (j*r)
  have hσ : Monotone σ := fun _ _ h => hτ (Nat.mul_le_mul_right r h)
  have hxσ : @Measurable P.Sample ℝ (noisePast P (σ 0)) _ x₀ := by
    unfold σ
    rw [Nat.zero_mul]
    exact hx₀
  let X := phaseEulerGrid P β δ spectral τ x₀
  let Y := phaseEulerGrid P β δ spectral σ x₀
  refine ⟨fun i => (measurable_phaseEulerGrid_past hσ hxσ (i/r)).mono
    (monotone_noisePast P (hτ (Nat.div_mul_le_self _ _))) le_rfl, fun i => ?_⟩
  have hX := phaseEulerGrid_sub_initial_memLp hNoise hτ hx₀ i (β := β) (δ := δ) (spectral := spectral)
  have hY := phaseEulerGrid_sub_initial_memLp hNoise hσ hxσ (i/r) (β := β) (δ := δ) (spectral := spectral)
  change MemLp (fun ω => X i ω - Y (i/r) ω) 2 P.law
  have hEq : (fun ω => X i ω - Y (i/r) ω) =
      (fun ω => X i ω - x₀ ω) - (fun ω => Y (i/r) ω - x₀ ω) := by
    funext ω
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  rw [hEq]
  exact hX.sub hY

/-- Coarse and fine Euler endpoints admit the same-grid difference bound
after exact subdivision of each frozen coarse step. -/
theorem integral_phaseEulerGrid_refinement_difference_sq_le
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) (n : ℕ)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀) :
    let X := phaseEulerGrid P β δ spectral τ x₀
    let Y := phaseEulerGrid P β δ spectral (fun j => τ (j*r)) x₀
    (∫ ω, (X (n*r) ω - Y n ω)^2 ∂P.law) ≤
      2 * (δ ^ 2 * (τ (n*r) - τ 0) + 2) *
        ∑ i ∈ Finset.range (n*r), (τ (i+1) - τ i) * (∫ ω, (X i ω - Y (i/r) ω)^2 ∂P.law) := by
  let X := phaseEulerGrid P β δ spectral τ x₀
  let Y := phaseEulerGrid P β δ spectral (fun j => τ (j*r)) x₀
  obtain ⟨hMeas, hLp⟩ := phaseEuler_refined_frozen_adapted_and_memLp hNoise hτ r hx₀
    (β := β) (δ := δ) (spectral := spectral)
  have hBound := integral_phaseEulerFrozen_difference_sq_le hNoise hτ (n*r)
    (measurable_phaseEulerGrid_past hτ hx₀) hMeas hLp
    (β := β) (δ := δ) (spectral := spectral)
  have hEq (ω : P.Sample) :
      X (n*r) ω - Y n ω = ∑ i ∈ Finset.range (n*r),
        (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X i ω) ω -
          phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (Y (i/r) ω) ω) := by
    conv_lhs => rw [show X (n*r) ω = _ from phaseEulerGrid_eq_sum P β δ spectral τ x₀ (n*r) ω,
      show Y n ω = _ from phaseEulerGrid_eq_refined_sum hτ hr n x₀ ω]
    rw [Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
  change (∫ ω, (X (n*r) ω - Y n ω)^2 ∂P.law) ≤ _
  simp_rw [hEq]
  exact hBound

end SineBetaMom

end
