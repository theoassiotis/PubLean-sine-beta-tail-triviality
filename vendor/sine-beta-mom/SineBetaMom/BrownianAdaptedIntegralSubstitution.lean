module

public import SineBetaMom.BrownianAdaptedIntegralWeightedRowError

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedUniformWeightedIntegralRow {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M) (H : ℝ → P.Sample → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b)) (n : ℕ) : P.Sample → ℝ :=
  if hn : 0 < n then brownianAdaptedWeightedIntegralRow hNoise hF hFB H
    (phaseEulerUniformGrid a b n) (monotone_phaseEulerUniformGrid hab n) n
    (by simpa only [phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn] using hCont)
  else 0

theorem tendsto_eLpNorm_brownianAdaptedUniformWeightedIntegralRow {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M)
    {H : ℝ → P.Sample → ℝ} (hH : ∀ t, @Measurable _ _ (noisePast P t) _ (H t))
    {K : ℝ} (hHB : ∀ t ω, |H t ω| ≤ K) {a b : ℝ} (hab : a ≤ b)
    (hFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b))
    (hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ H t ω) (Icc a b))
    {J : P.Sample → ℝ} (hJ : MemLp J 2 P.law)
    (hJT : Tendsto (fun n ↦ eLpNorm
      (brownianAdaptedUniformSum P (brownianAdaptedMultiplyCoefficient H F) a b n-J) 2 P.law)
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformWeightedIntegralRow hNoise hF hFB H hab hFC n-J)
      2 P.law) atTop (𝓝 0) := by
  let R := brownianAdaptedUniformWeightedIntegralRow hNoise hF hFB H hab hFC
  have hR (n : ℕ) : MemLp (R n) 2 P.law := by
    by_cases hn : 0 < n
    · simpa only [R,brownianAdaptedUniformWeightedIntegralRow,dif_pos hn] using
        (tendsto_brownianAdaptedWeightedFineSum_row hNoise hF hFB hH hHB
        (phaseEulerUniformGrid a b n) (monotone_phaseEulerUniformGrid hab n) n
        (by simpa only [phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn] using hFC)).1
    · simpa only [R, brownianAdaptedUniformWeightedIntegralRow, dif_neg hn] using
        (MemLp.zero : MemLp (0 : P.Sample → ℝ) 2 P.law)
  let RL (n : ℕ) : Lp ℝ 2 P.law := (hR n).toLp (R n)
  have hHF (t : ℝ) : @Measurable _ _ (noisePast P t) _ (brownianAdaptedMultiplyCoefficient H F t) :=
    (hH t).smul (hF t)
  have hHFB := brownianAdaptedMultiplyCoefficient_bound hHB hFB
  have hHFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ brownianAdaptedMultiplyCoefficient H F t ω) (Icc a b) := by
    filter_upwards [hFC,hHC] with ω hFω hHω
    exact hHω.smul hFω
  let J₀ := brownianAdaptedUniformIntegral hNoise hHF hHFB hab hHFC
  have hJ₀ := (brownianAdaptedUniformIntegral_spec hNoise hHF hHFB hab hHFC).2.1
  have hJJ₀ : J =ᵐ[P.law] J₀ := ae_eq_of_brownianAdaptedUniformSum_limits hNoise hHF hHFB hab hJ hJ₀
    hJT (brownianAdaptedUniformIntegral_spec hNoise hHF hHFB hab hHFC).2.2
  have hRL : Tendsto RL atTop (𝓝 (hJ.toLp J)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε^2/(1+2*M^2*(b-a))
    have hη : 0 < η := div_pos (sq_pos_of_pos hε) (by positivity)
    have hηsmall : 2*M^2*η*(b-a) < ε^2 := by
      calc
        _ = ε^2*(2*M^2*(b-a))/(1+2*M^2*(b-a)) := by dsimp [η]; ring
        _ < ε^2 := (div_lt_iff₀ (by positivity : 0 < 1+2*M^2*(b-a))).mpr (by nlinarith [sq_pos_of_pos hε])
    have hHm (t : ℝ) : Measurable (fun ω ↦ (H t ω, (0:ℝ))) :=
      ((hH t).mono (noisePast_le_space hNoise t) le_rfl).prodMk measurable_const
    have hHb (t : ℝ) (ω : P.Sample) : ‖(H t ω, (0:ℝ))‖ ≤ K := by
      rw [Prod.norm_def, Real.norm_eq_abs, norm_zero]
      exact max_le (hHB t ω) ((abs_nonneg _).trans (hHB t ω))
    have hHc : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ (H t ω, (0:ℝ))) (Icc a b) :=
      hHC.mono fun ω hω ↦ hω.prodMk continuousOn_const
    obtain ⟨d,hd,hD⟩ := exists_brownianAdaptedCoefficient_L2_modulus hHm hHb hHc η hη
    have hStep : Tendsto (fun n : ℕ ↦ (b-a)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hStep.eventually_lt_const hd, eventually_gt_atTop (0:ℕ)] with n hnD hn
    let σ := phaseEulerUniformGrid a b n
    have hσ := monotone_phaseEulerUniformGrid hab n
    have hFCn : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ 0) (σ n)) := by
      simpa only [σ, phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn] using hFC
    have hHFCn : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ brownianAdaptedMultiplyCoefficient H F t ω)
        (Icc (σ 0) (σ n)) := by
      simpa only [σ, phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn] using hHFC
    have hJfine : Tendsto (fun r ↦ eLpNorm
        (brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F)
          (brownianAdaptedSubdivision σ r) (n*r)-J) 2 P.law) atTop (𝓝 0) := by
      let Jn := brownianAdaptedUniformIntegral hNoise hHF hHFB (hσ (Nat.zero_le n)) hHFCn
      have hJn := (brownianAdaptedUniformIntegral_spec hNoise hHF hHFB (hσ (Nat.zero_le n)) hHFCn).2.1
      have hJnT : Tendsto (fun r ↦ eLpNorm
          (brownianAdaptedUniformSum P (brownianAdaptedMultiplyCoefficient H F) a b r-Jn) 2 P.law)
          atTop (𝓝 0) := by
        have h := (brownianAdaptedUniformIntegral_spec hNoise hHF hHFB (hσ (Nat.zero_le n)) hHFCn).2.2
        change Tendsto (fun r ↦ eLpNorm
          (brownianAdaptedUniformSum P (brownianAdaptedMultiplyCoefficient H F) (σ 0) (σ n) r-Jn) 2 P.law)
          atTop (𝓝 0) at h
        simpa only [σ,phaseEulerUniformGrid_zero,phaseEulerUniformGrid_last a b hn] using h
      have hJnJ := ae_eq_of_brownianAdaptedUniformSum_limits hNoise hHF hHFB hab hJn hJ hJnT hJT
      have hfine := tendsto_brownianAdaptedSubdivision_integral hNoise hHF hHFB σ hσ n hHFCn
      change Tendsto (fun r ↦ eLpNorm
        (brownianAdaptedPartitionSum P (brownianAdaptedMultiplyCoefficient H F)
          (brownianAdaptedSubdivision σ r) (n*r)-Jn) 2 P.law) atTop (𝓝 0) at hfine
      apply hfine.congr
      intro r
      apply eLpNorm_congr_ae
      filter_upwards [hJnJ] with ω hω
      change Jn ω = J ω at hω
      simp only [Pi.sub_apply,hω]
    have hVar := integral_brownianAdaptedWeightedIntegralRow_error_sq_le hNoise hF hFB hH hHB
      σ hσ n hFCn hJ hJfine (fun i _ ↦ by simpa only [σ,phaseEulerUniformGrid_step] using hnD)
      (fun s hs t ht hst ↦ by
        rw [show σ 0=a from phaseEulerUniformGrid_zero a b n,
          show σ n=b from phaseEulerUniformGrid_last a b hn] at hs ht
        simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero] using (hD s hs t ht hst).le)
    have hSq : dist (RL n) (hJ.toLp J)^2 < ε^2 := by
      rw [dist_eq_norm, ← MemLp.toLp_sub, sq_norm_toLp_real]
      change (∫ ω, (R n ω-J ω)^2 ∂P.law) < ε^2
      dsimp only [R, brownianAdaptedUniformWeightedIntegralRow]
      rw [dif_pos hn]
      have hVar' : (∫ ω, (brownianAdaptedWeightedIntegralRow hNoise hF hFB H σ hσ n hFCn ω-J ω)^2 ∂P.law) ≤
          2*M^2*η*(b-a) := by
        simpa only [σ,phaseEulerUniformGrid_zero,phaseEulerUniformGrid_last a b hn] using hVar
      exact hVar'.trans_lt hηsmall
    exact lt_of_not_ge fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' R hR J hJ).mp hRL

def brownianAdaptedPrimitiveWeightedSum (P : PhaseModel) (H : ℝ → P.Sample → ℝ)
    (I : ℝ → P.Sample → ℝ) (a b : ℝ) (n : ℕ) (ω : P.Sample) : ℝ :=
  ∑ i ∈ Finset.range n, H (phaseEulerUniformGrid a b n i) ω *
    (I (phaseEulerUniformGrid a b n (i+1)) ω-I (phaseEulerUniformGrid a b n i) ω)

theorem ae_brownianAdaptedIntegral_increment_of_primitive_limits {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M) {a b : ℝ}
    (hFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b))
    (I : ℝ → P.Sample → ℝ)
    (hI : ∀ t ∈ Icc a b, MemLp (I t) 2 P.law ∧
      Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a t n-I t) 2 P.law) atTop (𝓝 0))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y)
    (hCXY : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc x y)) :
    (I y-I x) =ᵐ[P.law] brownianAdaptedUniformIntegral hNoise hF hFB hxy hCXY := by
  let hCX := hFC.mono fun ω hω ↦ hω.mono (Icc_subset_Icc le_rfl hx.2)
  let hCY := hFC.mono fun ω hω ↦ hω.mono (Icc_subset_Icc le_rfl hy.2)
  let IX := brownianAdaptedUniformIntegral hNoise hF hFB hx.1 hCX
  let IY := brownianAdaptedUniformIntegral hNoise hF hFB hy.1 hCY
  let IXY := brownianAdaptedUniformIntegral hNoise hF hFB hxy hCXY
  have hIX := (brownianAdaptedUniformIntegral_spec hNoise hF hFB hx.1 hCX).2
  have hIY := (brownianAdaptedUniformIntegral_spec hNoise hF hFB hy.1 hCY).2
  have hX : I x =ᵐ[P.law] IX := ae_eq_of_brownianAdaptedUniformSum_limits hNoise hF hFB hx.1
    (hI x hx).1 hIX.1 (hI x hx).2 hIX.2
  have hY : I y =ᵐ[P.law] IY := ae_eq_of_brownianAdaptedUniformSum_limits hNoise hF hFB hy.1
    (hI y hy).1 hIY.1 (hI y hy).2 hIY.2
  have hAdd : IY =ᵐ[P.law] IX+IXY := ae_brownianAdaptedUniformIntegral_append hNoise hF hFB hx.1 hxy hCY
  filter_upwards [hX,hY,hAdd] with ω hxω hyω hAddω
  change I y ω-I x ω=IXY ω
  change IY ω=IX ω+IXY ω at hAddω
  rw [hxω,hyω,hAddω]
  ring

theorem ae_brownianAdaptedUniformWeightedIntegralRow_eq_primitive {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M) (H : ℝ → P.Sample → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b))
    (I : ℝ → P.Sample → ℝ)
    (hI : ∀ t ∈ Icc a b, MemLp (I t) 2 P.law ∧
      Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a t n-I t) 2 P.law) atTop (𝓝 0))
    (n : ℕ) :
    brownianAdaptedUniformWeightedIntegralRow hNoise hF hFB H hab hFC n =ᵐ[P.law]
      brownianAdaptedPrimitiveWeightedSum P H I a b n := by
  by_cases hn : 0 < n
  · let σ := phaseEulerUniformGrid a b n
    have hσ := monotone_phaseEulerUniformGrid hab n
    have hc (i : Fin n) : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc (σ i.val) (σ (i.val+1))) :=
      hFC.mono fun ω hω ↦ hω.mono (Icc_subset_Icc
        (phaseEulerUniformGrid_mem_Icc hab hn i.isLt.le).1
        (phaseEulerUniformGrid_mem_Icc hab hn i.isLt).2)
    have hInc : ∀ᵐ ω ∂P.law, ∀ i : Fin n,
        I (σ (i.val+1)) ω-I (σ i.val) ω =
          brownianAdaptedUniformIntegral hNoise hF hFB (hσ (Nat.le_succ i.val)) (hc i) ω := by
      apply ae_all_iff.mpr
      intro i
      exact ae_brownianAdaptedIntegral_increment_of_primitive_limits hNoise hF hFB hFC I hI
        (phaseEulerUniformGrid_mem_Icc hab hn i.isLt.le)
        (phaseEulerUniformGrid_mem_Icc hab hn i.isLt) (hσ (Nat.le_succ _)) (hc i)
    filter_upwards [hInc] with ω hω
    simp only [brownianAdaptedUniformWeightedIntegralRow,dif_pos hn,brownianAdaptedWeightedIntegralRow]
    have hFin := Fin.sum_univ_eq_sum_range (fun i ↦ H (σ i) ω*(I (σ (i+1)) ω-I (σ i) ω)) n
    change _ = ∑ i ∈ Finset.range n, H (σ i) ω*(I (σ (i+1)) ω-I (σ i) ω)
    rw [← hFin]
    apply Finset.sum_congr rfl
    intro i _
    rw [hω i]
  · have hn0 : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact Eventually.of_forall fun ω ↦ by simp [brownianAdaptedUniformWeightedIntegralRow,
      brownianAdaptedPrimitiveWeightedSum]

/-- Bounded predictable continuous stochastic substitution, for any
compatible primitive family. Both primitive and target may be representatives
already chosen by an application. -/
theorem tendsto_eLpNorm_brownianAdaptedIntegral_substitution {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M)
    {H : ℝ → P.Sample → ℝ} (hH : ∀ t, @Measurable _ _ (noisePast P t) _ (H t))
    {K : ℝ} (hHB : ∀ t ω, |H t ω| ≤ K) {a b : ℝ} (hab : a ≤ b)
    (hFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b))
    (hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ H t ω) (Icc a b))
    (I : ℝ → P.Sample → ℝ)
    (hI : ∀ t ∈ Icc a b, MemLp (I t) 2 P.law ∧
      Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a t n-I t) 2 P.law) atTop (𝓝 0))
    {J : P.Sample → ℝ} (hJ : MemLp J 2 P.law)
    (hJT : Tendsto (fun n ↦ eLpNorm
      (brownianAdaptedUniformSum P (brownianAdaptedMultiplyCoefficient H F) a b n-J) 2 P.law)
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (brownianAdaptedPrimitiveWeightedSum P H I a b n-J) 2 P.law)
      atTop (𝓝 0) := by
  apply (tendsto_eLpNorm_brownianAdaptedUniformWeightedIntegralRow hNoise hF hFB hH hHB hab hFC hHC hJ hJT).congr
  intro n
  apply eLpNorm_congr_ae
  exact (ae_brownianAdaptedUniformWeightedIntegralRow_eq_primitive hNoise hF hFB H hab hFC I hI n).sub ae_eq_rfl

theorem tendstoInMeasure_brownianAdaptedIntegral_substitution {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hFB : ∀ t ω, ‖F t ω‖ ≤ M)
    {H : ℝ → P.Sample → ℝ} (hH : ∀ t, @Measurable _ _ (noisePast P t) _ (H t))
    {K : ℝ} (hHB : ∀ t ω, |H t ω| ≤ K) {a b : ℝ} (hab : a ≤ b)
    (hFC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ F t ω) (Icc a b))
    (hHC : ∀ᵐ ω ∂P.law, ContinuousOn (fun t ↦ H t ω) (Icc a b))
    (I : ℝ → P.Sample → ℝ)
    (hI : ∀ t ∈ Icc a b, MemLp (I t) 2 P.law ∧
      Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformSum P F a t n-I t) 2 P.law) atTop (𝓝 0))
    {J : P.Sample → ℝ} (hJ : MemLp J 2 P.law)
    (hJT : Tendsto (fun n ↦ eLpNorm
      (brownianAdaptedUniformSum P (brownianAdaptedMultiplyCoefficient H F) a b n-J) 2 P.law)
        atTop (𝓝 0)) :
    TendstoInMeasure P.law (brownianAdaptedPrimitiveWeightedSum P H I a b) atTop J :=
  tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (tendsto_eLpNorm_brownianAdaptedIntegral_substitution hNoise hF hFB hH hHB hab hFC hHC I hI hJ hJT)

end SineBetaMom

end
