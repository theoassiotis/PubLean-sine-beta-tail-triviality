module

public import SineBetaMom.PhaseEulerConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Uniform time partition with n cells. -/
noncomputable def phaseEulerUniformGrid (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b-a) / (n : ℝ))

@[simp] theorem phaseEulerUniformGrid_zero (a b : ℝ) (n : ℕ) :
    phaseEulerUniformGrid a b n 0 = a := by simp [phaseEulerUniformGrid]

theorem phaseEulerUniformGrid_last (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    phaseEulerUniformGrid a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold phaseEulerUniformGrid
  field_simp
  ring

theorem monotone_phaseEulerUniformGrid {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (phaseEulerUniformGrid a b n) := by
  intro i j hij
  exact add_le_add le_rfl <| mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _))

theorem phaseEulerUniformGrid_step (a b : ℝ) (n i : ℕ) :
    phaseEulerUniformGrid a b n (i+1) - phaseEulerUniformGrid a b n i = (b-a)/(n : ℝ) := by
  simp only [phaseEulerUniformGrid, Nat.cast_succ]
  ring

/-- Any uniform grid subdivides exactly into a product-ranked grid. -/
theorem phaseEulerUniformGrid_refine (a b : ℝ) {n r : ℕ} (hr : 0 < r) (i : ℕ) :
    phaseEulerUniformGrid a b (n*r) (i*r) = phaseEulerUniformGrid a b n i := by
  by_cases hn : n = 0
  · simp [phaseEulerUniformGrid, hn]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    unfold phaseEulerUniformGrid
    push_cast
    field_simp

noncomputable def phaseEulerUniform (P : PhaseModel) (β δ spectral a b : ℝ) (n : ℕ)
    (x₀ : P.Sample → ℝ) (t : ℝ) (ω : P.Sample) : ℝ :=
  phaseEulerInterpolated P β δ spectral (phaseEulerUniformGrid a b n) n x₀ t ω

@[simp] theorem phaseEulerUniform_start {P : PhaseModel} {β δ spectral a b : ℝ}
    (hab : a ≤ b) (n : ℕ) (x₀ : P.Sample → ℝ) (ω : P.Sample) :
    phaseEulerUniform P β δ spectral a b n x₀ a ω = x₀ ω := by
  have h := phaseEulerInterpolated_at_grid (monotone_phaseEulerUniformGrid hab n)
    x₀ (Nat.zero_le n) ω (β := β) (δ := δ) (spectral := spectral)
  unfold phaseEulerUniform
  simpa only [phaseEulerUniformGrid_zero, phaseEulerGrid] using h

theorem measurable_phaseEulerUniform_past {P : PhaseModel} {β δ spectral a b : ℝ}
    (hab : a ≤ b) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) (n : ℕ) {t : ℝ} (ht : a ≤ t) :
    @Measurable P.Sample ℝ (noisePast P t) _ (phaseEulerUniform P β δ spectral a b n x₀ t) := by
  have h0 : phaseEulerUniformGrid a b n 0 = a := phaseEulerUniformGrid_zero a b n
  rw [← h0] at hx₀ ht
  exact measurable_phaseEulerInterpolated_past (monotone_phaseEulerUniformGrid hab n) hx₀ n ht

theorem phaseEulerUniform_sub_initial_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) (n : ℕ) (t : ℝ) :
    MemLp (fun ω => phaseEulerUniform P β δ spectral a b n x₀ t ω - x₀ ω) 2 P.law := by
  have h0 : phaseEulerUniformGrid a b n 0 = a := phaseEulerUniformGrid_zero a b n
  rw [← h0] at hx₀
  exact phaseEulerInterpolated_sub_initial_memLp hNoise (monotone_phaseEulerUniformGrid hab n) hx₀ n t

/-- Uniform partitions of arbitrary positive sizes are compared on the
product-ranked partition. This controls the whole sequence of approximants
instead of only a subsequence of nested partitions. -/
theorem exists_integral_phaseEulerUniform_difference_sq_bound {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∃ C ≥ 0, ∀ {n m : ℕ}, 0 < n → 0 < m → ∀ {t : ℝ}, t ∈ Icc a b →
      (∫ ω, (phaseEulerUniform P β δ spectral a b n x₀ t ω -
        phaseEulerUniform P β δ spectral a b m x₀ t ω)^2 ∂P.law) ≤
        C * (((n : ℝ)⁻¹) + ((m : ℝ)⁻¹)) := by
  obtain ⟨K, _, hSlope⟩ := exists_phaseEulerSpectral_bound hab (β := β) (spectral := spectral)
  let L := b-a
  let A := 4 * (δ^2 * L + 2)
  let B := A * L * (2 * ((K + |δ|)^2 * L + 4) * L) * Real.exp (A*L)
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hB : 0 ≤ B := by dsimp only [B, A]; positivity
  let V (n : ℕ) := phaseEulerUniform P β δ spectral a b n x₀
  have hSub (n r : ℕ) (hn : 0 < n) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc a b) :
      (∫ ω, (V (n*r) t ω - V n t ω)^2 ∂P.law) ≤ B * (n : ℝ)⁻¹ := by
    let τ := phaseEulerUniformGrid a b (n*r)
    have hτ := monotone_phaseEulerUniformGrid hab (n*r)
    have h0 : τ 0 = a := phaseEulerUniformGrid_zero a b _
    have h1 : τ (n*r) = b := phaseEulerUniformGrid_last a b (Nat.mul_pos hn hr)
    have hx : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀ := by rw [h0]; exact hx₀
    have ht' : t ∈ Icc (τ 0) (τ (n*r)) := by rw [h0,h1]; exact ht
    have hs : ∀ s ∈ Icc (τ 0) (τ (n*r)), ∀ t ∈ Icc (τ 0) (τ (n*r)), s ≤ t →
        |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s) := by
      rw [h0,h1]
      exact hSlope
    have hm (i : ℕ) (_ : i < n) : τ ((i+1)*r) - τ (i*r) ≤ L/(n : ℝ) := by
      unfold τ
      rw [phaseEulerUniformGrid_refine a b hr, phaseEulerUniformGrid_refine a b hr,
        phaseEulerUniformGrid_step]
    have h := integral_phaseEulerInterpolated_refinement_error_sq_le hNoise hτ hr n hx
      (η := L/(n : ℝ)) (div_nonneg hL (Nat.cast_nonneg _)) hs hm ht' (δ := δ)
    have hRef : (fun i => τ (i*r)) = phaseEulerUniformGrid a b n :=
      funext (phaseEulerUniformGrid_refine a b hr)
    change (∫ ω, (phaseEulerInterpolated P β δ spectral τ (n*r) x₀ t ω -
      phaseEulerInterpolated P β δ spectral (fun i => τ (i*r)) n x₀ t ω)^2 ∂P.law) ≤
        _ at h
    rw [hRef] at h
    have h0' := phaseEulerUniformGrid_zero a b (n*r)
    have h1' := phaseEulerUniformGrid_last a b (Nat.mul_pos hn hr)
    simp only [h0', h1'] at h
    calc
      _ ≤ A * L * (2 * ((K + |δ|)^2 * L + 4) * (L/(n : ℝ))) * Real.exp (A*L) := h
      _ = _ := by simp only [B, div_eq_mul_inv]; ring
  refine ⟨2*B, mul_nonneg (by norm_num) hB, fun {n m} hn hm {t} ht => ?_⟩
  have hN := hSub n m hn hm ht
  have hM := hSub m n hm hn ht
  rw [Nat.mul_comm m n] at hM
  have hN' : (∫ ω, (V n t ω - V (n*m) t ω)^2 ∂P.law) ≤ B * (n : ℝ)⁻¹ := by
    convert hN using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change (V n t ω - V (n*m) t ω)^2 = (V (n*m) t ω - V n t ω)^2
      ring
  have hML (j : ℕ) : MemLp (fun ω => V j t ω - x₀ ω) 2 P.law :=
    phaseEulerUniform_sub_initial_memLp hNoise hab hx₀ j t
  have hLn : MemLp (fun ω => V n t ω - V (n*m) t ω) 2 P.law := by
    convert (hML n).sub (hML (n*m)) using 1
    funext ω
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  have hLm : MemLp (fun ω => V (n*m) t ω - V m t ω) 2 P.law := by
    convert (hML (n*m)).sub (hML m) using 1
    funext ω
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  calc
    _ = ∫ ω, ((V n t ω - V (n*m) t ω) + (V (n*m) t ω - V m t ω))^2 ∂P.law := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by simp only [V, sub_add_sub_cancel]
    _ ≤ 2 * ((∫ ω, (V n t ω - V (n*m) t ω)^2 ∂P.law) +
        (∫ ω, (V (n*m) t ω - V m t ω)^2 ∂P.law)) := integral_sq_add_le_of_memLp hLn hLm
    _ ≤ 2 * (B*(n : ℝ)⁻¹ + B*(m : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hN' hM) (by norm_num)
    _ = _ := by ring

theorem sq_norm_toLp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ ω, f ω^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω]

/-- At a fixed time the full sequence of uniform Euler approximants has a
raw-past measurable L² limit after removing the common starting value. -/
theorem exists_phaseEulerUniform_L2_limit_at {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ x : P.Sample → ℝ, @Measurable P.Sample ℝ (noisePast P t) _ x ∧
      MemLp (fun ω => x ω - x₀ ω) 2 P.law ∧
      Tendsto (fun n : ℕ => eLpNorm
        (fun ω => phaseEulerUniform P β δ spectral a b n x₀ t ω - x ω) 2 P.law) atTop (𝓝 0) := by
  let V (n : ℕ) (ω : P.Sample) := phaseEulerUniform P β δ spectral a b n x₀ t ω - x₀ ω
  have hV (n : ℕ) := phaseEulerUniform_sub_initial_memLp hNoise hab hx₀ n t
    (β := β) (δ := δ) (spectral := spectral)
  let W (n : ℕ) := (hV n).toLp (V n)
  obtain ⟨C, hC, hBound⟩ := exists_integral_phaseEulerUniform_difference_sq_bound
    hNoise β δ spectral hab hx₀
  have hDiff (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
      dist (W n) (W m)^2 ≤ C * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    rw [dist_eq_norm, show W n - W m = ((hV n).sub (hV m)).toLp (V n - V m) from
      ((hV n).toLp_sub (hV m)).symm, sq_norm_toLp_real]
    have hEq (ω : P.Sample) : (V n - V m) ω =
        phaseEulerUniform P β δ spectral a b n x₀ t ω -
          phaseEulerUniform P β δ spectral a b m x₀ t ω := by
      simp only [Pi.sub_apply, V, sub_sub_sub_cancel_right]
    simp_rw [hEq]
    exact hBound hn hm ht
  have hCauchy : CauchySeq W := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hC' : Tendsto (fun n : ℕ => C * ((n : ℝ)⁻¹ + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (hInv.add hInv)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hC'.eventually_lt_const (sq_pos_of_pos hε))
    let q := max 1 N
    have hq : 0 < q := Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    refine ⟨q, fun n hn m hm => ?_⟩
    have hInv_le (k : ℕ) (hk : q ≤ k) : (k : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hq) (Nat.cast_le.mpr hk)
    have hSq := ((hDiff n m (hq.trans_le hn) (hq.trans_le hm)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hInv_le n hn) (hInv_le m hm)) hC)).trans_lt
        (hN q (le_max_right _ _))
    exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq
  let L : Lp ℝ 2 P.law := limUnder atTop W
  have hW : Tendsto W atTop (𝓝 L) := hCauchy.tendsto_limUnder
  have hLLp : MemLp (L : P.Sample → ℝ) 2 P.law := Lp.memLp L
  have hNorm : Tendsto (fun n => eLpNorm (V n - (L : P.Sample → ℝ)) 2 P.law) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V hV L hLLp).mp (by simpa only [Lp.toLp_coeFn] using hW)
  have hProb : TendstoInMeasure P.law V atTop L :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hNorm
  obtain ⟨κ, _, hκ⟩ := hProb.exists_seq_tendsto_ae'
  let U (ω : P.Sample) := limUnder atTop fun n => V (κ n) ω
  have hUL : U =ᵐ[P.law] fun ω => L ω := hκ.mono fun ω hω => hω.limUnder_eq
  let x (ω : P.Sample) := x₀ ω + U ω
  have hxM : @Measurable P.Sample ℝ (noisePast P t) _ x := by
    let : MeasurableSpace P.Sample := noisePast P t
    have hx₀' := hx₀.mono (monotone_noisePast P ht.1) le_rfl
    have hM (n : ℕ) : Measurable (V (κ n)) :=
      (measurable_phaseEulerUniform_past hab hx₀ (κ n) ht.1).sub hx₀'
    exact hx₀'.add (StronglyMeasurable.limUnder (l := atTop) fun n => (hM n).stronglyMeasurable).measurable
  have hSub : (fun ω => x ω - x₀ ω) = U := by funext ω; simp [x]
  have hNormEq (n : ℕ) :
      eLpNorm (fun ω => phaseEulerUniform P β δ spectral a b n x₀ t ω - x ω) 2 P.law =
        eLpNorm (V n - (L : P.Sample → ℝ)) 2 P.law := by
    apply eLpNorm_congr_ae
    filter_upwards [hUL] with ω hω
    change U ω = L ω at hω
    simp only [x, Pi.sub_apply, V, hω]
    ring
  refine ⟨x, hxM, ?_, hNorm.congr (fun n => (hNormEq n).symm)⟩
  rw [hSub]
  exact MemLp.ae_eq hUL.symm hLLp

end SineBetaMom

end
