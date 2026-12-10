module

public import SineBetaMom.PhaseEntranceMonotoneStability
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Monotonically converging bounded initial phases yield almost-sure uniform
convergence of the corresponding same-driver solutions on the compact interval. -/
theorem ae_phaseEulerUniformLimit_tendstoUniformlyOn_of_monotone_initial {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b B : ℝ} (hβ : 0 ≤ β) (hab : a < b)
    {x : ℕ → P.Sample → ℝ} {y : P.Sample → ℝ}
    (hx : ∀ n, @Measurable P.Sample ℝ (noisePast P a) _ (x n))
    (hy : @Measurable P.Sample ℝ (noisePast P a) _ y)
    (hBoxX : ∀ n ω, x n ω ∈ Icc 0 B) (hBoxY : ∀ ω, y ω ∈ Icc 0 B)
    (hMono : ∀ᵐ ω ∂P.law, Monotone (fun n => x n ω))
    (hT : ∀ᵐ ω ∂P.law, Tendsto (fun n => x n ω) atTop (𝓝 (y ω))) :
    ∀ᵐ ω ∂P.law, TendstoUniformlyOn
      (fun n t => phaseEulerUniformLimit P β δ spectral a b (x n) t ω)
      (fun t => phaseEulerUniformLimit P β δ spectral a b y t ω) atTop (Icc a b) := by
  let U (n : ℕ) := phaseEulerUniformLimit P β δ spectral a b (x n)
  let V := phaseEulerUniformLimit P β δ spectral a b y
  let Q (n : ℕ) := ∫ ω, (x n ω-y ω)^2 ∂P.law
  let L := b-a
  let C := 2 * (δ^2*L+2) * L * Real.exp (4*(δ^2*L+2)*L)
  have hDiffBound (n : ℕ) (ω : P.Sample) : |x n ω-y ω| ≤ B := by
    rcases hBoxX n ω with ⟨hx0,hx1⟩
    rcases hBoxY ω with ⟨hy0,hy1⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hMem (n : ℕ) : MemLp (fun ω => x n ω-y ω) 2 P.law :=
    MemLp.of_bound ((((hx n).sub hy).mono (noisePast_le_space hNoise a) le_rfl).aestronglyMeasurable)
      B (Eventually.of_forall (hDiffBound n))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hAE : ∀ᵐ ω ∂P.law, Tendsto (fun n => (x n ω-y ω)^2) atTop (𝓝 0) := by
      filter_upwards [hT] with ω hω
      simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (hω.sub_const (y ω)).pow 2
    have h := tendsto_integral_of_dominated_convergence
      (fun _ : P.Sample => B^2) (fun n => (hMem n).integrable_sq.aestronglyMeasurable)
      (integrable_const _) ?_ hAE
    · simpa only [Q, integral_zero] using h
    · intro n
      apply Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hDiffBound n ω).trans (le_abs_self _))
  have hUpper : ∀ᵐ ω ∂P.law, ∀ n : ℕ, ∀ t ∈ Icc a b, U n t ω ≤ V t ω := by
    apply ae_all_iff.mpr
    intro n
    have hn : ∀ᵐ ω ∂P.law, x n ω ≤ y ω := by
      filter_upwards [hMono,hT] with ω hm ht
      exact ge_of_tendsto ht ((eventually_ge_atTop n).mono fun m h => hm h)
    exact ae_phaseEulerUniformLimit_le_of_le hNoise hβ le_rfl hab.le (hx n) hy hn
      (δ := δ) (spectral₁ := spectral)
  have hUp : ∀ᵐ ω ∂P.law, ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc a b, U n t ω ≤ U m t ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm : n ≤ m
    · exact (ae_phaseEulerUniformLimit_le_of_le hNoise hβ le_rfl hab.le (hx n) (hx m)
        (hMono.mono fun _ hm => hm hnm) (δ := δ) (spectral₁ := spectral)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hnm h).elim
  have hGood (e : ℝ) (he : 0 < e) : ∀ᵐ ω ∂P.law, ∃ n : ℕ,
      ∀ t ∈ Icc a b, |U n t ω-V t ω| ≤ e := by
    let E (n : ℕ) := {ω | ∃ t ∈ Icc a b, e < |U n t ω-V t ω|}
    let d₁ := (e/4)^2
    let d₂ := (e/8)^2
    let J (n : ℕ) := ENNReal.ofReal (Q n)/ENNReal.ofReal d₁ +
      ENNReal.ofReal (C*Q n)/ENNReal.ofReal d₂
    have hJ (n : ℕ) : P.law (E n) ≤ J n :=
      measure_phaseEulerUniformLimit_initial_maximal_le hNoise hab (hx n) hy (hMem n) he
        (β := β) (δ := δ) (spectral := spectral)
    have hLim (c d : ℝ) (hd : 0 < d) :
        Tendsto (fun n => ENNReal.ofReal (c*Q n)/ENNReal.ofReal d) atTop (𝓝 0) := by
      have hC := (ENNReal.continuous_ofReal.tendsto (c*0)).comp (hQ.const_mul c)
      have hD := (ENNReal.continuous_div_const (ENNReal.ofReal d) (ENNReal.ofReal_pos.mpr hd).ne').tendsto
        (ENNReal.ofReal (c*0))
      simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero,div_eq_mul_inv,zero_mul] using hD.comp hC
    have hJT : Tendsto J atTop (𝓝 0) := by
      simpa only [J,one_mul,add_zero] using (hLim 1 d₁ (by dsimp only [d₁]; positivity)).add
        (hLim C d₂ (by dsimp only [d₂]; positivity))
    have hZ : P.law (⋂ n, E n) = 0 := le_antisymm
      (ge_of_tendsto hJT (Eventually.of_forall fun n =>
        (measure_mono (iInter_subset E n)).trans (hJ n))) (zero_le)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hZ] with ω hω
    rw [mem_iInter,not_forall] at hω
    obtain ⟨n,hn⟩ := hω
    exact ⟨n,fun t ht => le_of_not_gt fun he' => hn ⟨t,ht,he'⟩⟩
  have hCount : ∀ᵐ ω ∂P.law, ∀ j : ℕ, ∃ n : ℕ,
      ∀ t ∈ Icc a b, |U n t ω-V t ω| ≤ 1/((j : ℝ)+1) :=
    ae_all_iff.mpr fun j => hGood _ (by positivity)
  filter_upwards [hUpper,hUp,hCount] with ω hV hU hω
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨n,hn⟩ := hω j
  filter_upwards [eventually_ge_atTop n] with m hm t ht
  change dist (V t ω) (U m t ω) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hV m t ht))]
  have hle : |U n t ω-V t ω| = V t ω-U n t ω := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hV n t ht)),neg_sub]
  exact ((sub_le_sub_left (hU n m hm t ht) _).trans
    (hle ▸ hn t ht)).trans_lt hj

end SineBetaMom

end
