module

public import SineBetaMom.BrownianTiltPathGrid
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- Integrating a continuous drift on each mesh cell and freezing a second
continuous coefficient at the left point gives the integral of their product. -/
theorem tendsto_brownianUniformTiltPrefix_integral_mul
    {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T)) :
    let τ := phaseEulerUniformGrid 0 T
    Tendsto (fun n => ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
      F (τ n j) * ∫ t in (τ n j)..(τ n (j+1)), G t)
      atTop (𝓝 (∫ t in 0..s, F t*G t)) := by
  intro τ
  let k := brownianUniformTiltPrefix T s
  let I (n : ℕ) := ∫ t in 0..τ n (k n), F t*G t
  let S (n : ℕ) := ∑ j ∈ Finset.range (k n),
    F (τ n j) * ∫ t in (τ n j)..(τ n (j+1)), G t
  have hI : Tendsto I atTop (𝓝 (∫ t in 0..s, F t*G t)) :=
    (continuousOn_intervalPrimitive_zero hT (hF.mul hG) s hs).tendsto.comp
      (tendsto_inf.mpr ⟨tendsto_brownianUniformTiltPrefix_grid hT hs, tendsto_principal.mpr
        (Eventually.of_forall fun n => phaseEulerUniformGrid_mem_Icc_zero hT
          (brownianUniformTiltPrefix_le T s n))⟩)
  change Tendsto S atTop _
  suffices h : Tendsto (fun n => S n - I n) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using h.add hI
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hG).bddAbove
  obtain ⟨m,hm⟩ := (isCompact_Icc.image_of_continuousOn hG).bddBelow
  let K := max |M| |m| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hGB (t : ℝ) (ht : t ∈ Icc 0 T) : |G t| ≤ K := by
    have hUpper : G t ≤ M := hM ⟨t,ht,rfl⟩
    have hLower : m ≤ G t := hm ⟨t,ht,rfl⟩
    apply abs_le.mpr
    constructor
    · have hBound : -K ≤ m := by
        dsimp [K]
        linarith [le_max_right |M| |m|, neg_abs_le m]
      exact hBound.trans hLower
    · have hBound : M ≤ K := by
        dsimp [K]
        linarith [le_max_left |M| |m|, le_abs_self M]
      exact hUpper.trans hBound
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/(K*(T+1))
  have he : 0 < e := div_pos hε (mul_pos hK (by linarith))
  obtain ⟨d,hd,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) e he
  filter_upwards [(tendsto_brownianUniformTilt_width T).eventually_lt_const hd] with n hn
  have hτ := monotone_phaseEulerUniformGrid hT n
  have hk : k n ≤ n := brownianUniformTiltPrefix_le T s n
  have hMem (j : ℕ) (hj : j ≤ k n) : τ n j ∈ Icc 0 T :=
    phaseEulerUniformGrid_mem_Icc_zero hT (hj.trans hk)
  have hCell (j : ℕ) (hj : j < k n) : uIcc (τ n j) (τ n (j+1)) ⊆ Icc 0 T := by
    rw [uIcc_of_le (hτ (Nat.le_succ j))]
    exact Icc_subset_Icc (hMem j hj.le).1 (hMem (j+1) (Nat.succ_le_of_lt hj)).2
  have hInt (j : ℕ) (hj : j < k n) : IntervalIntegrable (fun t => F t*G t)
      volume (τ n j) (τ n (j+1)) := ((hF.mul hG).mono (hCell j hj)).intervalIntegrable
  have h0 : τ n 0 = 0 := phaseEulerUniformGrid_zero 0 T n
  have hSum : I n = ∑ j ∈ Finset.range (k n), ∫ t in (τ n j)..(τ n (j+1)), F t*G t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hInt,h0]
  rw [dist_zero_right,hSum]
  dsimp only [S]
  rw [← Finset.sum_sub_distrib]
  have hOne (j : ℕ) (hj : j < k n) :
      ‖F (τ n j) * (∫ t in τ n j..τ n (j+1), G t) -
        ∫ t in τ n j..τ n (j+1), F t*G t‖ ≤ e*K*(τ n (j+1)-τ n j) := by
    have hGint : IntervalIntegrable G volume (τ n j) (τ n (j+1)) :=
      (hG.mono (hCell j hj)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hGint.const_mul _) (hInt j hj)]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := τ n j) (b := τ n (j+1)) (C := e*K) ?_).trans_eq
    · rw [abs_of_nonneg (sub_nonneg.mpr (hτ (Nat.le_succ j)))]
    · intro t ht
      have ht' := uIoc_subset_uIcc ht
      have hDist : dist (τ n j) t < d := by
        rw [uIcc_of_le (hτ (Nat.le_succ j))] at ht'
        rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht'.1)]
        have hBound := sub_le_sub_right ht'.2 (τ n j)
        have hStep : τ n (j+1)-τ n j = T/(n:ℝ) := by
          simpa only [τ,sub_zero] using phaseEulerUniformGrid_step 0 T n j
        exact (hBound.trans_eq hStep).trans_lt hn
      have hFdiff := (hU (τ n j) (hMem j hj.le) t (hCell j hj (uIoc_subset_uIcc ht)) hDist).le
      rw [show F (τ n j)*G t-F t*G t = (F (τ n j)-F t)*G t by ring,
        Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (by simpa only [Real.dist_eq] using hFdiff)
        (hGB t (hCell j hj (uIoc_subset_uIcc ht))) (abs_nonneg _) he.le
  calc
    _ ≤ ∑ j ∈ Finset.range (k n), ‖F (τ n j) * (∫ t in τ n j..τ n (j+1),G t) -
        ∫ t in τ n j..τ n (j+1), F t*G t‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k n), e*K*(τ n (j+1)-τ n j) :=
      Finset.sum_le_sum fun j hj => hOne j (Finset.mem_range.mp hj)
    _ = e*K*τ n (k n) := by
      rw [← Finset.mul_sum,Finset.sum_range_sub,h0,sub_zero]
    _ ≤ e*K*T := mul_le_mul_of_nonneg_left (hMem (k n) le_rfl).2 (mul_nonneg he.le hK.le)
    _ < ε := by
      dsimp only [e]
      have hD : 0 < K*(T+1) := mul_pos hK (by linarith)
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hD]
      nlinarith only [mul_pos hε hK]

theorem brownianUniformTiltPrefix_self {T : ℝ} (hT : 0 < T) (n : ℕ) :
    brownianUniformTiltPrefix T T n = n := by
  simp [brownianUniformTiltPrefix,hT.ne']

theorem tendstoInMeasure_brownianUniformTiltPrefix_riemann_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) {F : ℝ → Ω → ℝ}
    (hM : ∀ t ∈ Icc 0 T, AEMeasurable (F t) μ)
    (hCont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => F t ω) (Icc 0 T)) :
    let τ := phaseEulerUniformGrid 0 T
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (brownianUniformTiltPrefix T s n),
      (τ n (j+1)-τ n j)*F (τ n j) ω) atTop (fun ω => ∫ t in 0..s, F t ω) := by
  intro τ
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply AEMeasurable.aestronglyMeasurable
    exact
      (Finset.aemeasurable_fun_sum (f := fun j ω => (τ n (j+1)-τ n j)*F (τ n j) ω)
        (Finset.range (brownianUniformTiltPrefix T s n)) fun j hj => aemeasurable_const.mul
          (hM _ (phaseEulerUniformGrid_mem_Icc_zero hT
            ((Finset.mem_range.mp hj).le.trans (brownianUniformTiltPrefix_le T s n)))))
  · filter_upwards [hCont] with ω hω
    simpa only [smul_eq_mul] using tendsto_brownianUniformTiltPrefix_riemann hT hs hω

theorem aemeasurable_intervalPrimitive_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) {F : ℝ → Ω → ℝ}
    (hM : ∀ t ∈ Icc 0 T, AEMeasurable (F t) μ)
    (hCont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => F t ω) (Icc 0 T)) :
    AEMeasurable (fun ω => ∫ t in 0..s, F t ω) μ := by
  apply (tendstoInMeasure_brownianUniformTiltPrefix_riemann_real hT hs hM hCont).aemeasurable
  intro n
  let τ := phaseEulerUniformGrid 0 T
  exact
    (Finset.aemeasurable_fun_sum (f := fun j ω => (τ n (j+1)-τ n j)*F (τ n j) ω)
      (Finset.range (brownianUniformTiltPrefix T s n)) fun j hj => aemeasurable_const.mul
        (hM _ (phaseEulerUniformGrid_mem_Icc_zero hT
          ((Finset.mem_range.mp hj).le.trans (brownianUniformTiltPrefix_le T s n)))))

/-- Multiplying increments of the primitive of a continuous drift by a
left-endpoint coefficient converges in probability to the product drift. -/
theorem tendstoInMeasure_uniform_primitive_mul
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) {F G : ℝ → Ω → ℝ}
    (hFM : ∀ t ∈ Icc 0 s, AEMeasurable (F t) μ)
    (hGM : ∀ t ∈ Icc 0 s, AEMeasurable (G t) μ)
    (hFC : ∀ᵐ ω ∂μ, ContinuousOn (fun t => F t ω) (Icc 0 s))
    (hGC : ∀ᵐ ω ∂μ, ContinuousOn (fun t => G t ω) (Icc 0 s)) :
    let τ := phaseEulerUniformGrid 0 s
    let J (r : ℝ) (ω : Ω) := ∫ t in 0..r, G t ω
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range n,
      F (τ n j) ω * (J (τ n (j+1)) ω - J (τ n j) ω))
      atTop (fun ω => ∫ t in 0..s, F t ω*G t ω) := by
  intro τ J
  have hJM (t : ℝ) (ht : t ∈ Icc 0 s) : AEMeasurable (J t) μ :=
    aemeasurable_intervalPrimitive_of_continuousOn hs ht hGM hGC
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply AEMeasurable.aestronglyMeasurable
    have h (j : ℕ) (hj : j ∈ Finset.range n) :
        AEMeasurable (fun ω => F (τ n j) ω * (J (τ n (j+1)) ω - J (τ n j) ω)) μ := by
      have hl := phaseEulerUniformGrid_mem_Icc_zero hs (Finset.mem_range.mp hj).le
      have hr := phaseEulerUniformGrid_mem_Icc_zero hs (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
      exact (hFM _ hl).mul ((hJM _ hr).sub (hJM _ hl))
    exact Finset.aemeasurable_fun_sum _ h
  · filter_upwards [hFC,hGC] with ω hFω hGω
    rcases hs.eq_or_lt with hZero | hPos
    · subst s
      simp [τ,phaseEulerUniformGrid,J]
    have h := tendsto_brownianUniformTiltPrefix_integral_mul hs ⟨hs,le_rfl⟩ hFω hGω
    simp only [brownianUniformTiltPrefix_self hPos] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    apply Finset.sum_congr rfl
    intro j hj
    have hτj := phaseEulerUniformGrid_mem_Icc_zero hs (Finset.mem_range.mp hj).le
    have hτj' := phaseEulerUniformGrid_mem_Icc_zero hs (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hij := monotone_phaseEulerUniformGrid hs n (Nat.le_succ j)
    have hG1 : IntervalIntegrable (fun t => G t ω) volume 0 (τ n j) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hτj.1]
      exact hGω.mono (Icc_subset_Icc le_rfl hτj.2)
    have hG2 : IntervalIntegrable (fun t => G t ω) volume (τ n j) (τ n (j+1)) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hij]
      exact hGω.mono (Icc_subset_Icc hτj.1 hτj'.2)
    have hJ : J (τ n j) ω + (∫ t in τ n j..τ n (j+1), G t ω) = J (τ n (j+1)) ω :=
      intervalIntegral.integral_add_adjacent_intervals hG1 hG2
    rw [← hJ,add_sub_cancel_left]

end SineBetaMom

end
