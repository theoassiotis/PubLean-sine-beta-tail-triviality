module

public import SineBetaMom.ReversedCanonicalStochasticHeight
public import SineBetaMom.PhaseEulerRiemann

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace SineBetaMom

/-- Continuous frozen-left/frozen-right integrands recover their diagonal
Lebesgue integral. This is the deterministic finite-variation adapter for
the right-atom canonical frame; no stochastic integrability is assumed. -/
theorem tendsto_reversedCanonicalStochastic_diagonal_integral
    {a b : ℝ} (hab : a ≤ b) {F : ℝ × (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F ((Icc a b) ×ˢ ((Icc a b) ×ˢ (Icc a b)))) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      ∫ u in phaseEulerUniformGrid a b n j..phaseEulerUniformGrid a b n (j+1),
        F (phaseEulerUniformGrid a b n j,phaseEulerUniformGrid a b n (j+1),u)) atTop
      (𝓝 (∫ u in Icc a b, F (u,u,u))) := by
  let K := Icc a b
  have hK : IsCompact K := isCompact_Icc
  have hDiag : ContinuousOn (fun u => F (u,u,u)) K :=
    hF.comp (continuous_id.prodMk (continuous_id.prodMk continuous_id)).continuousOn
      (fun _ hu => ⟨hu,hu,hu⟩)
  have hUC := (hK.prod (hK.prod hK)).uniformContinuousOn_of_continuous hF
  have hStep : Tendsto (fun n : ℕ => (b-a)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε/(1+(b-a))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨d,hd,hD⟩ := Metric.uniformContinuousOn_iff.mp hUC e he
  filter_upwards [eventually_gt_atTop (0:ℕ),hStep.eventually_lt_const hd] with n hn hN
  let τ := phaseEulerUniformGrid a b n
  have hMon := monotone_phaseEulerUniformGrid hab n
  have hMem (j : ℕ) (hj : j ≤ n) : τ j ∈ K := phaseEulerUniformGrid_mem_Icc hab hn hj
  have hSub (j : ℕ) (hj : j < n) : Icc (τ j) (τ (j+1)) ⊆ K :=
    Icc_subset_Icc (hMem j hj.le).1 (hMem (j+1) (Nat.succ_le_of_lt hj)).2
  have hInt (j : ℕ) (hj : j < n) : IntervalIntegrable (fun u => F (u,u,u)) volume (τ j) (τ (j+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hMon (Nat.le_succ j))]
    exact hDiag.mono (hSub j hj)
  have hFrozen (j : ℕ) (hj : j < n) :
      IntervalIntegrable (fun u => F (τ j,τ (j+1),u)) volume (τ j) (τ (j+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hMon (Nat.le_succ j))]
    exact hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun u hu => ⟨hMem j hj.le,hMem (j+1) (Nat.succ_le_of_lt hj),hSub j hj hu⟩)
  have hTotal : (∫ u in Icc a b, F (u,u,u)) =
      ∑ j ∈ Finset.range n, ∫ u in τ j..τ (j+1), F (u,u,u) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hInt,
      show τ 0=a from phaseEulerUniformGrid_zero a b n,
      show τ n=b from phaseEulerUniformGrid_last a b hn,
      intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  have hCell (j : ℕ) (hj : j < n) :
      |(∫ u in τ j..τ (j+1), F (τ j,τ (j+1),u))-
        (∫ u in τ j..τ (j+1), F (u,u,u))| ≤ e*((b-a)/(n : ℝ)) := by
    rw [← intervalIntegral.integral_sub (hFrozen j hj) (hInt j hj),← Real.norm_eq_abs]
    have hBound (u : ℝ) (hu : u ∈ uIoc (τ j) (τ (j+1))) :
        ‖F (τ j,τ (j+1),u)-F (u,u,u)‖ ≤ e := by
      have hu' : u ∈ Icc (τ j) (τ (j+1)) := by
        have hU := uIoc_subset_uIcc hu
        rw [Set.uIcc_of_le (hMon (Nat.le_succ j))] at hU
        exact hU
      have hL := dist_phaseEulerUniformGrid_le_step hu'
      have hR : dist (τ (j+1)) u ≤ (b-a)/(n : ℝ) := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu'.2)]
        exact (sub_le_sub_left hu'.1 _).trans_eq (phaseEulerUniformGrid_step a b n j)
      have hDist : dist (τ j,τ (j+1),u) (u,u,u) < d := by
        simp only [Prod.dist_eq,dist_self]
        exact (max_le hL (max_le hR (by positivity))).trans_lt hN
      have h := hD _ ⟨hMem j hj.le,hMem (j+1) (Nat.succ_le_of_lt hj),hSub j hj hu'⟩
        _ ⟨hSub j hj hu',hSub j hj hu',hSub j hj hu'⟩ hDist
      simpa only [Real.dist_eq,Real.norm_eq_abs] using h.le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hBound
    rw [abs_of_nonneg (sub_nonneg.mpr (hMon (Nat.le_succ j))),phaseEulerUniformGrid_step] at h
    exact h
  rw [Real.dist_eq,hTotal,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |(∫ u in τ j..τ (j+1), F (τ j,τ (j+1),u))-
        (∫ u in τ j..τ (j+1), F (u,u,u))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n, e*((b-a)/(n : ℝ)) :=
      Finset.sum_le_sum fun j hj => hCell j (Finset.mem_range.mp hj)
    _ = e*(b-a) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp
    _ < ε := by
      dsimp [e]
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < 1+(b-a))]
      nlinarith

end SineBetaMom

end
