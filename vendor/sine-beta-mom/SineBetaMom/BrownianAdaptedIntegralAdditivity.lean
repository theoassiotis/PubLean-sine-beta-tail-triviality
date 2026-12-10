module

public import SineBetaMom.BrownianAdaptedIntegralMesh

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedAppendGrid (a b c : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then phaseEulerUniformGrid a b n i else phaseEulerUniformGrid b c n (i-n)

private theorem adapted_uniform_grid_last_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    phaseEulerUniformGrid a b n n ≤ b := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [phaseEulerUniformGrid] using hab
  · rw [phaseEulerUniformGrid_last a b hn]

theorem monotone_brownianAdaptedAppendGrid {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    Monotone (brownianAdaptedAppendGrid a b c n) := by
  intro i j hij
  by_cases hi : i ≤ n
  · by_cases hj : j ≤ n
    · simp only [brownianAdaptedAppendGrid, if_pos hi, if_pos hj]
      exact monotone_phaseEulerUniformGrid hab n hij
    · simp only [brownianAdaptedAppendGrid, if_pos hi, if_neg hj]
      exact ((monotone_phaseEulerUniformGrid hab n hi).trans (adapted_uniform_grid_last_le hab n)).trans
        (by simpa only [phaseEulerUniformGrid_zero] using
          monotone_phaseEulerUniformGrid hbc n (Nat.zero_le (j-n)))
  · have hj : ¬j ≤ n := by omega
    simp only [brownianAdaptedAppendGrid, if_neg hi, if_neg hj]
    exact monotone_phaseEulerUniformGrid hbc n (Nat.sub_le_sub_right hij n)

theorem brownianAdaptedAppendGrid_right (a b c : ℝ) {n i : ℕ} (hn : 0 < n) (hi : n ≤ i) :
    brownianAdaptedAppendGrid a b c n i = phaseEulerUniformGrid b c n (i-n) := by
  rcases hi.eq_or_lt with rfl | hi
  · simp [brownianAdaptedAppendGrid, phaseEulerUniformGrid_last a b hn]
  · simp [brownianAdaptedAppendGrid, not_le.mpr hi]

theorem brownianAdaptedPartitionSum_append (P : PhaseModel)
    (F : ℝ → P.Sample → ℝ × ℝ) (a b c : ℝ) {n : ℕ} (hn : 0 < n) :
    brownianAdaptedPartitionSum P F (brownianAdaptedAppendGrid a b c n) (n+n) =
      brownianAdaptedUniformSum P F a b n + brownianAdaptedUniformSum P F b c n := by
  funext ω
  unfold brownianAdaptedPartitionSum
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [brownianAdaptedAppendGrid, if_pos hi'.le, if_pos (Nat.succ_le_of_lt hi')]
  · apply Finset.sum_congr rfl
    intro i _
    rw [brownianAdaptedAppendGrid_right a b c hn (Nat.le_add_right n i),
      brownianAdaptedAppendGrid_right a b c hn (by omega : n ≤ n+i+1)]
    simp only [Nat.add_sub_cancel_left, show n+i+1-n=i+1 by omega]

theorem tendsto_brownianAdaptedPartitionSum_append_integral {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a c)) :
    Tendsto (fun n ↦ eLpNorm (brownianAdaptedPartitionSum P F (brownianAdaptedAppendGrid a b c n) (n+n) -
      brownianAdaptedUniformIntegral hNoise hF hBound (hab.trans hbc) hCont) 2 P.law) atTop (𝓝 0) := by
  apply tendsto_brownianAdaptedPartitionSum_integral hNoise hF hBound (hab.trans hbc) hCont
    (brownianAdaptedAppendGrid a b c) (fun n ↦ n+n) (monotone_brownianAdaptedAppendGrid hab hbc)
  · intro n _
    simp [brownianAdaptedAppendGrid]
  · intro n hn
    rw [brownianAdaptedAppendGrid_right a b c hn (Nat.le_add_right n n),
      Nat.add_sub_cancel_left, phaseEulerUniformGrid_last b c hn]
  · intro d hd
    have hStep (p q : ℝ) : Tendsto (fun n : ℕ ↦ (q-p)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [(hStep a b).eventually_lt_const hd, (hStep b c).eventually_lt_const hd,
      eventually_gt_atTop (0:ℕ)] with n hnab hnbc hn
    intro i _
    by_cases hi : i < n
    · simpa only [brownianAdaptedAppendGrid, if_pos hi.le, if_pos (Nat.succ_le_of_lt hi),
        phaseEulerUniformGrid_step] using hnab
    · rw [brownianAdaptedAppendGrid_right a b c hn (Nat.le_of_not_gt hi),
        brownianAdaptedAppendGrid_right a b c hn (by omega : n ≤ i+1),
        show i+1-n=(i-n)+1 by omega, phaseEulerUniformGrid_step]
      exact hnbc

/-- Exact deterministic-interval additivity of the constructed adapted
integral, as almost-everywhere equality of raw-past representatives. -/
theorem ae_brownianAdaptedUniformIntegral_append {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a c)) :
    let hAB := hCont.mono (fun ω hω ↦ hω.mono (Icc_subset_Icc le_rfl hbc))
    let hBC := hCont.mono (fun ω hω ↦ hω.mono (Icc_subset_Icc hab le_rfl))
    brownianAdaptedUniformIntegral hNoise hF hBound (hab.trans hbc) hCont =ᵐ[P.law]
      brownianAdaptedUniformIntegral hNoise hF hBound hab hAB +
        brownianAdaptedUniformIntegral hNoise hF hBound hbc hBC := by
  dsimp only
  let hAB := hCont.mono (fun ω hω ↦ hω.mono (Icc_subset_Icc le_rfl hbc))
  let hBC := hCont.mono (fun ω hω ↦ hω.mono (Icc_subset_Icc hab le_rfl))
  let X := brownianAdaptedUniformIntegral hNoise hF hBound (hab.trans hbc) hCont
  let Y := brownianAdaptedUniformIntegral hNoise hF hBound hab hAB
  let Z := brownianAdaptedUniformIntegral hNoise hF hBound hbc hBC
  have hX := (brownianAdaptedUniformIntegral_spec hNoise hF hBound (hab.trans hbc) hCont).2.1
  have hY := (brownianAdaptedUniformIntegral_spec hNoise hF hBound hab hAB).2.1
  have hZ := (brownianAdaptedUniformIntegral_spec hNoise hF hBound hbc hBC).2.1
  let U (n : ℕ) := brownianAdaptedUniformSum P F a b n + brownianAdaptedUniformSum P F b c n
  have hU (n : ℕ) : MemLp (U n) 2 P.law :=
    (brownianAdaptedUniformSum_memLp hNoise hF hBound hab n).add
      (brownianAdaptedUniformSum_memLp hNoise hF hBound hbc n)
  have hUX : Tendsto (fun n ↦ (hU n).toLp (U n)) atTop (𝓝 (hX.toLp X)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU X hX).mpr
    apply (tendsto_brownianAdaptedPartitionSum_append_integral hNoise hF hBound hab hbc hCont).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [brownianAdaptedPartitionSum_append P F a b c hn]
  have hUY : Tendsto (fun n ↦ (hU n).toLp (U n)) atTop (𝓝 ((hY.add hZ).toLp (Y+Z))) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
      (brownianAdaptedUniformSum_memLp hNoise hF hBound hab) Y hY).mpr
      (brownianAdaptedUniformIntegral_spec hNoise hF hBound hab hAB).2.2
    have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
      (brownianAdaptedUniformSum_memLp hNoise hF hBound hbc) Z hZ).mpr
      (brownianAdaptedUniformIntegral_spec hNoise hF hBound hbc hBC).2.2
    convert h1.add h2 using 1
    · funext n
      exact (brownianAdaptedUniformSum_memLp hNoise hF hBound hab n).toLp_add
        (brownianAdaptedUniformSum_memLp hNoise hF hBound hbc n)
    · rw [hY.toLp_add hZ]
  exact (MemLp.toLp_eq_toLp_iff hX (hY.add hZ)).mp (tendsto_nhds_unique hUX hUY)

end SineBetaMom

end
