module

public import SineBetaMom.DiracResolventConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace SineBetaMom

variable {ι : Type*} {l : Filter ι}

private theorem tendsto_diracEndpoint_filter {P : ι → DiracPath} {Q : DiracPath}
    {rank : ι → ℕ} (hRank : Tendsto rank l atTop)
    {c₁ c₂ c₃ κ : ℝ} (hc₃ : 0 < c₃)
    (hP : ∀ᶠ n in l, DiracPathBounds (P n) (rank n) c₁ c₂ c₃ κ)
    (hQ : DiracPathBounds Q 0 c₁ c₂ c₃ κ)
    (hX : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).x t) l (𝓝 (Q.x t))) :
    Tendsto (fun n => (P n).endpoint) l (𝓝 Q.endpoint) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hInv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hPow := (hInv.rpow_const_nhds_zero hc₃).const_mul κ
  rw [mul_zero] at hPow
  have hε₂ : 0 < ε/4 := by linarith
  obtain ⟨N, hN, hNear⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hPow (gt_mem_nhds hε₂))).exists
  let t := 1 - 1 / (N : ℝ)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ hNpos).mpr (by simpa using hN')), ?_⟩
    exact sub_lt_self _ (by positivity)
  have htNear : κ * (1-t)^c₃ < ε/4 := by
    unfold t
    rw [sub_sub_cancel]
    exact hNear
  have hQNear : |Q.endpoint - Q.x t| < ε/4 :=
    (hQ.right t ht).trans_lt (by simpa [diracStepRadius] using htNear)
  have hStep := ((tendsto_diracStepRadius ht).comp hRank).rpow_const
    (p := c₃) (Or.inr hc₃.le)
  have h₂ : κ * (1-t)^c₃ < ε/3 := by linarith
  filter_upwards [hP, (hStep.const_mul κ) (gt_mem_nhds h₂),
    (hX t ht) (Metric.ball_mem_nhds _ (show (0 : ℝ) < ε/3 by positivity))] with n hn hpn hxn
  have hPnear : |(P n).endpoint - (P n).x t| < ε/3 :=
    (hn.right t ht).trans_lt hpn
  have hxNear : dist ((P n).x t) (Q.x t) < ε/3 := hxn
  rw [← Real.dist_eq] at hPnear hQNear
  have hDist₁ := dist_triangle (P n).endpoint ((P n).x t) Q.endpoint
  have hDist₂ := dist_triangle ((P n).x t) (Q.x t) Q.endpoint
  rw [dist_comm (Q.x t) Q.endpoint] at hDist₂
  linarith

private theorem tendsto_diracKernelBefore_filter {P : ι → DiracPath} {Q : DiracPath} {s t : ℝ}
    (hX : Tendsto (fun n => (P n).x t) l (𝓝 (Q.x t)))
    (hYₛ : Tendsto (fun n => (P n).y s) l (𝓝 (Q.y s)))
    (hYₜ : Tendsto (fun n => (P n).y t) l (𝓝 (Q.y t)))
    (hE : Tendsto (fun n => (P n).endpoint) l (𝓝 Q.endpoint))
    (hs : 0 < Q.y s) (ht : 0 < Q.y t) :
    Tendsto (fun n => diracKernelBefore (P n) s t) l (𝓝 (diracKernelBefore Q s t)) := by
  have hDen := ((Real.continuous_sqrt.tendsto _).comp (hYₛ.mul hYₜ)).const_mul (2 : ℝ)
  have hD : 2 * √(Q.y s * Q.y t) ≠ 0 := (show 0 < 2 * √(Q.y s * Q.y t) by positivity).ne'
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact (hX.sub hE).div hDen hD
  · exact hYₜ.neg.div hDen hD
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

private theorem tendsto_diracResolventKernel_pointwise_filter {P : ι → DiracPath} {Q : DiracPath}
    (hX : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).x t) l (𝓝 (Q.x t)))
    (hY : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).y t) l (𝓝 (Q.y t)))
    (hE : Tendsto (fun n => (P n).endpoint) l (𝓝 Q.endpoint))
    (hPos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < Q.y t)
    {p : ℝ × ℝ} (hs : p.1 ∈ Ico (0 : ℝ) 1) (ht : p.2 ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n => diracResolventKernel (P n) p) l (𝓝 (diracResolventKernel Q p)) := by
  by_cases h : p.1 < p.2
  · simpa only [diracResolventKernel, ite_eq_left h] using
      tendsto_diracKernelBefore_filter (hX _ ht) (hY _ hs) (hY _ ht) hE (hPos _ hs) (hPos _ ht)
  · have hK := tendsto_diracKernelBefore_filter (hX _ hs) (hY _ ht) (hY _ hs) hE (hPos _ ht) (hPos _ hs)
    have hT : Continuous (Matrix.transpose : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
      continuous_id.matrix_transpose
    simpa only [Function.comp_def, diracResolventKernel, ite_eq_right h] using (hT.tendsto _).comp hK

/-- Li–Valkó’s kernel and trace convergence with arbitrary mesh ranks
and an eventual common envelope. -/
theorem diracResolventKernel_integralTrace_convergence_filter [l.IsCountablyGenerated]
    {P : ι → DiracPath} {Q : DiracPath} {rank : ι → ℕ} (hRank : Tendsto rank l atTop)
    {c₁ c₂ c₃ κ : ℝ} (hκ : 0 < κ) (hc₁ : -1 < c₁) (hc₃ : 0 < c₃)
    (h13 : c₁ > c₂ - 2) (h23 : c₃ > c₂ - 1)
    (hP : ∀ᶠ n in l, DiracPathBounds (P n) (rank n) c₁ c₂ c₃ κ)
    (hQ : DiracPathBounds Q 0 c₁ c₂ c₃ κ)
    (hXP : ∀ n, Measurable (P n).x) (hYP : ∀ n, Measurable (P n).y)
    (hXQ : Measurable Q.x) (hYQ : Measurable Q.y)
    (hX : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).x t) l (𝓝 (Q.x t)))
    (hY : ∀ t ∈ Ico (0 : ℝ) 1, Tendsto (fun n => (P n).y t) l (𝓝 (Q.y t))) :
    Tendsto (fun n => ∫ p, ‖diracResolventKernel (P n) p - diracResolventKernel Q p‖^2
      ∂diracTimeVolume.prod diracTimeVolume) l (𝓝 0) ∧
    Tendsto (fun n => ∫ t, diracTraceIntegrand (P n) t ∂diracTimeVolume) l
      (𝓝 (∫ t, diracTraceIntegrand Q t ∂diracTimeVolume)) := by
  have hE := tendsto_diracEndpoint_filter hRank hc₃ hP hQ hX
  have hPos (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) := hQ.height_pos hκ ht
  have hKP (n : ι) := measurable_diracResolventKernel (P n) (hXP n) (hYP n)
  have hKQ := measurable_diracResolventKernel Q hXQ hYQ
  constructor
  · have hD := integrable_diracResolventKernelSquareBound (κ := κ) hc₁ hc₃ h13 h23
    have hD₄ := hD.const_mul 4
    have hDc := tendsto_integral_filter_of_dominated_convergence
      (l := l) (μ := diracTimeVolume.prod diracTimeVolume)
      (F := fun n p => ‖diracResolventKernel (P n) p - diracResolventKernel Q p‖^2)
      (f := fun _ => (0 : ℝ)) _ ?_ ?_ hD₄ ?_
    · simpa only [integral_zero] using hDc
    · refine Filter.Eventually.of_forall fun n => ?_
      apply Measurable.aestronglyMeasurable
      simp_rw [diracMatrix_frobenius_norm_sq, Matrix.sub_apply]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (((hKP n).eval_matrix (i := i) (j := j)).sub hKQ.eval_matrix).pow_const (2 : ℕ)
    · filter_upwards [hP] with n hn
      filter_upwards [ae_diracTimeSquare_mem] with p hp
      have hpn := norm_diracResolventKernel_sq_le hn hκ hp.1 hp.2
      have hqn := norm_diracResolventKernel_sq_le hQ hκ hp.1 hp.2
      let A := diracResolventKernel (P n) p
      let B := diracResolventKernel Q p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hTri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2
      nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
    · filter_upwards [ae_diracTimeSquare_mem] with p hp
      have h := tendsto_diracResolventKernel_pointwise_filter hX hY hE hPos hp.1 hp.2
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ (0 : ℕ))] using
        ((h.sub (tendsto_const_nhds (x := diracResolventKernel Q p))).norm.pow 2)
  · apply tendsto_integral_filter_of_dominated_convergence (diracTraceAbsBound c₂ c₃ κ)
    · exact Filter.Eventually.of_forall fun n =>
        (measurable_diracTraceIntegrand (P n) (hXP n) (hYP n)).aestronglyMeasurable
    · filter_upwards [hP] with n hn
      exact ae_diracTimeVolume_mem.mono fun t ht => by
        rw [Real.norm_eq_abs]
        exact abs_diracTraceIntegrand_le hn hκ ht
    · exact integrable_diracTraceAbsBound h23
    · exact ae_diracTimeVolume_mem.mono fun t ht =>
        ((hX t ht).sub hE).div ((hY t ht).const_mul (2 : ℝ)) (by positivity [hPos t ht])

/-- Enlarging a positive common path-envelope mark preserves its bounds. -/
theorem DiracPathBounds.mono_mark {P : DiracPath} {rank : ℕ} {c₁ c₂ c₃ κ R : ℝ}
    (h : DiracPathBounds P rank c₁ c₂ c₃ κ) (hκ : 0 < κ) (hR : κ ≤ R) :
    DiracPathBounds P rank c₁ c₂ c₃ R := by
  have hRank {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ diracStepRadius rank t :=
    (diracStepRadius_bounds rank ht).1.le.trans (diracStepRadius_bounds rank ht).2.1
  refine ⟨fun t ht => le_trans ?_ (h.lower t ht),
    fun t ht => (h.upper t ht).trans ?_, fun t ht => (h.right t ht).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (inv_le_inv₀ (hκ.trans_le hR) hκ |>.mpr hR)
      (Real.rpow_nonneg (hRank ht) _)
  · exact mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg (hRank ht) _)
  · exact mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg (hRank ht) _)

end SineBetaMom

end
