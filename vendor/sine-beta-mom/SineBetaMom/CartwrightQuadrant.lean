module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Bornology Complex Filter Metric Set
open scoped Topology

namespace SineBetaMom

private theorem norm_le_of_continuous_norm_boundary {F : ℂ → ℂ} {U : Set ℂ}
    (hOpen : IsOpen U) (hPre : IsPreconnected U) (hBd : IsBounded U)
    (hDiff : DifferentiableOn ℂ F U) (hCont : ContinuousOn (norm ∘ F) (closure U))
    {C : ℝ} (hEdge : ∀ z ∈ frontier U, ‖F z‖ ≤ C) {z : ℂ} (hz : z ∈ U) : ‖F z‖ ≤ C := by
  have hComp := hBd.isCompact_closure
  obtain ⟨w, hw, hW⟩ := hComp.exists_isMaxOn (show U.Nonempty from ⟨z, hz⟩).closure hCont
  have hzMax : ‖F z‖ ≤ ‖F w‖ := (hW (subset_closure hz)).out
  apply hzMax.trans
  by_cases hwU : w ∈ U
  · obtain ⟨s, hs⟩ := nonempty_frontier_iff.mpr ⟨⟨z, hz⟩,
      ne_top_of_le_ne_top hComp.ne_univ subset_closure⟩
    have hEq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hPre hOpen hDiff hwU
      (hW.of_subset subset_closure)
    have hEqC := hEq.of_subset_closure hCont continuousOn_const subset_closure Subset.rfl
    exact (hEqC (frontier_subset_closure hs)).symm.le.trans (hEdge s hs)
  · exact hEdge w (by rw [frontier, hOpen.interior_eq]; exact ⟨hw, hwU⟩)

/-- The open upper-right quadrant. -/
def upperRightQuadrant : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < z.im}

/-- The closed upper-right quadrant. -/
def closedUpperRightQuadrant : Set ℂ := {z | 0 ≤ z.re} ∩ {z | 0 ≤ z.im}

private noncomputable def quadrantBarrier (z : ℂ) : ℂ :=
  Complex.exp ((-(3 * Real.pi / 8) : ℝ) * I) * z ^ (((3 / 2 : ℝ) : ℂ))

private theorem differentiableOn_quadrantBarrier : DifferentiableOn ℂ quadrantBarrier upperRightQuadrant := by
  intro z hz
  have hzA : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz.1)
  have hD : DifferentiableAt ℂ (fun z : ℂ => z ^ (((3 / 2 : ℝ) : ℂ))) z :=
    differentiableAt_id.cpow (differentiableAt_const _) hzA
  exact ((differentiableAt_const _).mul hD).differentiableWithinAt

private theorem continuousOn_quadrantBarrier : ContinuousOn quadrantBarrier closedUpperRightQuadrant := by
  intro z hz
  have hC : ContinuousAt (fun z : ℂ => z ^ (((3 / 2 : ℝ) : ℂ))) z :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hz.1) (by rw [Complex.ofReal_re]; norm_num)
  exact (continuousAt_const.mul hC).continuousWithinAt

private theorem quadrantBarrier_re_ge {z : ℂ} (hz : z ∈ closedUpperRightQuadrant) :
    Real.cos (3 * Real.pi / 8) * ‖z‖ ^ (3 / 2 : ℝ) ≤ (quadrantBarrier z).re := by
  by_cases h0 : z = 0
  · subst z
    simp [quadrantBarrier, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have harg₀ : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz.2
  have harg₁ : z.arg ≤ Real.pi / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hz.1)
  have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos ((3 / 2 : ℝ) * z.arg - 3 * Real.pi / 8) := by
    rw [← Real.cos_abs ((3 / 2 : ℝ) * z.arg - 3 * Real.pi / 8)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hE : (quadrantBarrier z).re = ‖z‖ ^ (3 / 2 : ℝ) *
      Real.cos ((3 / 2 : ℝ) * z.arg - 3 * Real.pi / 8) := by
    rw [quadrantBarrier, Complex.cpow_def_of_ne_zero h0, ← Complex.exp_add, Complex.exp_re]
    have hRe : (((-(3 * Real.pi / 8) : ℝ) : ℂ) * I + Complex.log z * ((3 / 2 : ℝ) : ℂ)).re =
        Real.log ‖z‖ * (3 / 2 : ℝ) := by
      simp [Complex.add_re, Complex.mul_re, Complex.log_re]
    have hIm : (((-(3 * Real.pi / 8) : ℝ) : ℂ) * I + Complex.log z * ((3 / 2 : ℝ) : ℂ)).im =
        (3 / 2 : ℝ) * z.arg - 3 * Real.pi / 8 := by
      simp [Complex.add_im, Complex.mul_im, Complex.log_im]
      ring
    rw [hRe, hIm, Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
  rw [hE, mul_comm (Real.cos _)]
  exact mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg (norm_nonneg _) _)

private theorem quadrantBarrier_cos_pos : 0 < Real.cos (3 * Real.pi / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem re_quadrantBarrier_nonneg {z : ℂ} (hz : z ∈ closedUpperRightQuadrant) :
    0 ≤ (quadrantBarrier z).re :=
  (mul_nonneg quadrantBarrier_cos_pos.le (Real.rpow_nonneg (norm_nonneg _) _)).trans
    (quadrantBarrier_re_ge hz)

private theorem eventually_quadrant_barrier_dominates (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, B * R ≤ ε * Real.cos (3 * Real.pi / 8) * R ^ (3 / 2 : ℝ) := by
  let k := ε * Real.cos (3 * Real.pi / 8)
  have hk : 0 < k := mul_pos hε quadrantBarrier_cos_pos
  have hT : Tendsto (fun R : ℝ => R ^ (1 / 2 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT.eventually_ge_atTop (B / k)] with R hR hB
  have h := (div_le_iff₀ hk).mp hB
  have hPow : R ^ (3 / 2 : ℝ) = R * R ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR, Real.rpow_one]
  rw [hPow]
  change B * R ≤ k * (R * R ^ (1 / 2 : ℝ))
  nlinarith [mul_le_mul_of_nonneg_right h hR.le]

private theorem complex_eq_of_im_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hz)

private theorem complex_eq_of_re_zero {z : ℂ} (hz : z.re = 0) : z = (z.im : ℂ) * I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]

/-- Phragmén–Lindelöf in the quadrant, with continuity of the norm on
the boundary. The barrier of order three-halves dominates linear
exponential growth on the outer arcs. -/
theorem norm_le_of_quadrant_boundary_and_exponential_growth {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperRightQuadrant) (hC : ContinuousOn (norm ∘ f) closedUpperRightQuadrant)
    {A B : ℝ} (hA : 0 ≤ A)
    (hG : ∀ z ∈ closedUpperRightQuadrant, ‖f z‖ ≤ A * Real.exp (B * ‖z‖))
    (hReal : ∀ t : ℝ, 0 ≤ t → ‖f (t : ℂ)‖ ≤ A)
    (hImag : ∀ t : ℝ, 0 ≤ t → ‖f ((t : ℂ) * I)‖ ≤ A) :
    ∀ z ∈ closedUpperRightQuadrant, ‖f z‖ ≤ A := by
  intro z hz
  by_cases hzRe : z.re = 0
  · exact (complex_eq_of_re_zero hzRe).symm ▸ hImag z.im hz.2
  by_cases hzIm : z.im = 0
  · exact (complex_eq_of_im_zero hzIm).symm ▸ hReal z.re hz.1
  have hzQ : z ∈ upperRightQuadrant :=
    ⟨lt_of_le_of_ne hz.1 (Ne.symm hzRe), lt_of_le_of_ne hz.2 (Ne.symm hzIm)⟩
  let fε (ε : ℝ) (w : ℂ) := f w * Complex.exp (-(ε : ℂ) * quadrantBarrier w)
  have hεBound (ε : ℝ) (hε : 0 < ε) : ‖fε ε z‖ ≤ A := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_quadrant_barrier_dominates B hε)
    obtain ⟨R, hR⟩ := exists_gt (max M ‖z‖)
    have hRz : ‖z‖ < R := (le_max_right ..).trans_lt hR
    have hRM : M ≤ R := (le_max_left ..).trans hR.le
    let U := upperRightQuadrant ∩ ball (0 : ℂ) R
    have hU : IsOpen U := ((Complex.isOpen_re_gt 0).inter (Complex.isOpen_im_gt 0)).inter isOpen_ball
    have hPre : IsPreconnected U := (((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_im_gt 0)).inter (convex_ball (0 : ℂ) R)).isPreconnected
    have hBd : IsBounded U := Metric.isBounded_ball.subset inter_subset_right
    have hClosed : IsClosed (closedUpperRightQuadrant ∩ closedBall (0 : ℂ) R) :=
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_const Complex.continuous_im)).inter isClosed_closedBall
    have hIncl : closure U ⊆ closedUpperRightQuadrant ∩ closedBall (0 : ℂ) R := by
      apply closure_minimal _ hClosed
      intro w hw
      change w ∈ upperRightQuadrant ∩ ball (0 : ℂ) R at hw
      have hRe : 0 < w.re := hw.1.1
      have hIm : 0 < w.im := hw.1.2
      exact ⟨⟨hRe.le, hIm.le⟩, ball_subset_closedBall hw.2⟩
    have hF : DifferentiableOn ℂ (fε ε) U :=
      (hf.mono inter_subset_left).mul (((differentiableOn_quadrantBarrier.const_mul (-(ε : ℂ))).cexp).mono inter_subset_left)
    have hCN : ContinuousOn (norm ∘ fε ε) (closure U) := by
      have hB := (continuousOn_quadrantBarrier.const_mul (-(ε : ℂ))).cexp.norm
      have h := (hC.mul hB).mono (hIncl.trans inter_subset_left)
      exact h.congr fun w _ => norm_mul _ _
    have hN (w : ℂ) : ‖fε ε w‖ = ‖f w‖ * Real.exp (-ε * (quadrantBarrier w).re) := by
      dsimp [fε]
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    have hExp (w : ℂ) (hw : w ∈ closedUpperRightQuadrant) : Real.exp (-ε * (quadrantBarrier w).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (re_quadrantBarrier_nonneg hw))
    have hEdge (w : ℂ) (hw : w ∈ frontier U) : ‖fε ε w‖ ≤ A := by
      have hwC := hIncl (frontier_subset_closure hw)
      have hwNot : w ∉ U := by
        intro h
        apply hw.2
        rwa [hU.interior_eq]
      rw [hN]
      by_cases hwRe : w.re = 0
      · have h := (complex_eq_of_re_zero hwRe).symm ▸ hImag w.im hwC.1.2
        exact (mul_le_mul_of_nonneg_left (hExp w hwC.1) (norm_nonneg _)).trans (by simpa only [mul_one] using h)
      by_cases hwIm : w.im = 0
      · have h := (complex_eq_of_im_zero hwIm).symm ▸ hReal w.re hwC.1.1
        exact (mul_le_mul_of_nonneg_left (hExp w hwC.1) (norm_nonneg _)).trans (by simpa only [mul_one] using h)
      have hwQ : w ∈ upperRightQuadrant :=
        ⟨lt_of_le_of_ne hwC.1.1 (Ne.symm hwRe), lt_of_le_of_ne hwC.1.2 (Ne.symm hwIm)⟩
      have hwR : ‖w‖ = R := by
        have h₁ : ‖w‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hwC.2
        exact h₁.antisymm (not_lt.mp fun h => hwNot ⟨hwQ, by rwa [mem_ball, dist_zero_right]⟩)
      have hLog : B * R + -ε * (quadrantBarrier w).re ≤ 0 := by
        have hbar := quadrantBarrier_re_ge hwC.1
        rw [hwR] at hbar
        have hStep := mul_le_mul_of_nonneg_left hbar hε.le
        linarith [hM R hRM, hStep]
      calc
        _ ≤ (A * Real.exp (B * ‖w‖)) * Real.exp (-ε * (quadrantBarrier w).re) :=
          mul_le_mul_of_nonneg_right (hG w hwC.1) (Real.exp_pos _).le
        _ = A * Real.exp (B * R + -ε * (quadrantBarrier w).re) := by rw [hwR, Real.exp_add, mul_assoc]
        _ ≤ A := (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hLog) hA).trans_eq (mul_one A)
    exact norm_le_of_continuous_norm_boundary hU hPre hBd hF hCN hEdge
      ⟨hzQ, by rwa [mem_ball, dist_zero_right]⟩
  have hV : Continuous (fun ε : ℝ => ‖fε ε z‖) := by
    unfold fε
    fun_prop
  have hV₀ : ‖fε 0 z‖ = ‖f z‖ := by simp [fε]
  have hT : Tendsto (fun ε : ℝ => ‖fε ε z‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖f z‖) := by
    rw [← hV₀]
    exact (hV.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hT (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => hεBound ε hε)

end SineBetaMom

end
